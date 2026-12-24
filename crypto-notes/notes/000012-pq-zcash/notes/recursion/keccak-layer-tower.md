# Shrinking a hash-based proof with a tower of hidden Keccak layers

[Tachyon](../../01-tachyon.md) merges the proofs of many transactions into one aggregate, then uses a discrete-logarithm argument to compress the result to [17.7 kB](../../code/shared/tachyon-sizes). How far can hashes shrink such a proof? Our starting point is the *inner proof*, a 67 kB hash-based proof of an aggregate. It is usually compressed by wrapping it in another recursive proof tuned for size, and this *ordinary wrap* brings it down to 52 kB.

Here we reach about 15 kB, with no setup, by stacking two or three proofs in a *tower*. Every layer but the last sends little more than digests, and the layer above proves knowledge of what is behind them. We prove the last layer sound in the random-oracle model. The others rest, as recursion usually does, on the random-oracle heuristic: we analyze an ideal hash, and then let a circuit compute a real one. The price of the short proof is time. Verifying takes 0.20 to 0.36 s in [our prototypes](../../code/recursion/keccak-layer-tower), against 0.06 s for the ordinary wrap.

## The idea

Each layer builds on [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md), our variant of the argument of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover encodes its witness as a table, commits to the columns with a Merkle tree, answers some challenges, and opens a handful of columns. The variant gets short proofs from very long challenges, comparable in length to the witness. That rules out ordinary recursion, since a circuit that derived those challenges would be far larger than the one we began with.

So we leave the challenges outside the circuit. Nearly all of a layer's bytes are its *opening*: the columns, their Merkle paths and the longer messages. Fiat–Shamir needs none of those bytes, only their digests. A *hidden layer* therefore sends the digests, with a few short messages, and keeps the opening back. The verifier derives every challenge itself.

What the verifier is left unable to check turns out to be very simple. The opening must hash to the digests, and it must satisfy a system of linear equations over bits, which the verifier can write down. With SHAKE128 as the hash, the whole statement reads: "I know inputs to these Keccak calls such that the inputs and outputs satisfy these linear equations." That is what the next layer proves.

This statement has a small witness, because Keccak is a permutation with shallow rounds. Of the states in a call's 24 rounds, the prover commits to just two. Running each of them 4 rounds backward and 8 forward recovers all the rest, through only eight levels of AND gates. So a call that absorbs 1,344 bits costs 3,200 committed bits, and the gates are checked without being committed.

Here is a test case from Section I, with a smaller statement, slightly lower security and shorter digests in its last layer than the towers below. A hidden layer with a witness of 8.4 million bits sends 385 bytes and keeps back 35 kB. Hashing that opening takes 217 Keccak calls, so the next witness has 694,400 bits, a twelfth as many. A proof for the smaller witness takes about 13 kB: some 9 kB for the commitment, and 450 bytes for each level of gates. We can send that proof in full, as the *last layer*, or hide it in turn. The layer at the bottom is the *base layer*. To compress an aggregate, we give it a circuit that checks the inner proof.

The architecture is the self-recursion of [the Linea prover](https://eprint.iacr.org/2022/1633), in which an interactive argument proves its own verifier repeatedly and Fiat–Shamir is applied only once, at the end. [Chen](https://eprint.iacr.org/2025/1905) also designs recursion that spares the circuit the hashing of Fiat–Shamir, and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) spare it the longest such hash, the one over the statement that yields the first challenge.

## What it gives

The table compares [prototypes](../../code/recursion/keccak-layer-tower/summary.out) that compress the same inner proof, an aggregate of transactions of [our registry design](../systems/registry-specification.md), a hash-based ledger with a fixed table of circuits. We call these towers the *aggregate prototypes*. Their base layer uses [the deep pin](../short-proofs/deep-pin.md), a shorter test of the committed table in which an early answer singles out one candidate from a list. In the last two rows the upper layers use it too.

| Proof | Hidden layers | Mean size, kB | Prover, core-seconds | Verifier, seconds |
| --- | --- | --- | --- | --- |
| Ordinary wrap | | 52.2 | 2.3 | 0.06 |
| Tower | 1 | 15.7 | 19 | 0.20 |
| Tower | 2 | 14.8 | 13 | 0.34 |
| Tower with the deep pin throughout | 1 | 14.7 | 12 | 0.20 |
| Tower with the deep pin throughout | 2 | 13.8 | 15 | 0.36 |

The prover *grinds*: it searches for a nonce that makes a round's hash small, so that every attempt at a challenge is costly. These towers are sized for *132-bit rounds*, meaning that each round errs with probability at most $2^{-132}$ once its grinding is counted. Section I has the measurements.

The tower saves storage rather than time. It takes 37 to 38 kB off each block and adds 0.14 to 0.30 s of verification, so on links faster than 1 to 2 Mbit per second the ordinary wrap is quicker to download and check. The verifier's work is linear in the size of the circuits, which also makes the proof *final*: it is too costly to verify inside another proof. If a block's inner proof is withheld, no later proof can cover that block, and its 15 kB can never be pruned. A hidden layer is hidden only to save bytes, and the proof is not zero-knowledge.

## What is proved

Let every round err with probability at most $\varepsilon$ after grinding, let the hash that derives challenges be a random oracle, and let the attacker and the verifier make $t$ queries. The base layer's circuit, and the map that turns a statement into equations for that circuit, must obey the *generation rule* of Section E: roughly, they are fixed by the protocol and cannot compute the tower's own challenges. Proposition 1 attacks our tower when the map can compute them.

**The last layer** needs no assumption about Keccak. From an accepted proof and the log of queries, an extractor recovers an accepted opening of the layer below, except with probability $`t\varepsilon+1.5\,t^2/2^{256}`$ (Theorem 2). The prototypes also compress that layer's nonces into a chain, which adds $t2^{-141}$ for the lengths given in Theorem 7.

**A hidden layer** has error $`t\varepsilon+2.01\,t^2/2^{256}`$ in a game where it is opened and its hash uses an ideal permutation (Theorem 3), and the errors of the layers add (Theorem 4). That game is not the real system, in which the next circuit computes the hash, and Proposition 2 shows why such a hash cannot be an oracle. This is where the heuristic enters.

**The top hidden layer**, the one just under the last, can do without the heuristic if we accept a much looser bound, by collision resistance and rewinding (Theorem 5). For our layers of Section C with 132-bit rounds, this guarantees 55 to 70 bits, depending mainly on which of two illustrative collision bounds is assumed. In the table, those figures cover the middle layer of the 14.8 kB proof. They do not cover the base layer, which is the only hidden layer of the 15.7 kB proof.

Section K carries these theorems over to the deep pin and to the base layer of the aggregate prototypes. Applying them to those prototypes also takes Assumption 1, stated there: that the base circuit is correct, and that the programs for the base layer and the other layers with the deep pin follow Section K. Section J says which steps are proved in Lean, and how the prototypes' encodings differ from the text.

All of these proofs are for classical attackers. Corollary 1 covers up to about $2^{62}$ quantum queries at 128-bit rounds, for the last layer alone, in another transcript format and without the nonce chain. Digests and sponge capacity have at most 256 bits, so the tower is not sized for [our stronger profile, P2](../../conventions.md#security-bounds), which has 384-bit digests.

## A. Relations and games

All fields have characteristic 2, so we drop signs. We write $\mathrm{Fr}(y)=y^2$ for the Frobenius map, which is additive, and $\langle A,x\rangle=\sum_cA_cx_c$. Symbols introduced inside a proof are local to it.

Each layer of the tower proves a *layered relation*: a circuit of XOR and AND gates, arranged by AND depth, with linear equations on its outputs. Only the inputs will be committed. We say *depth* for the levels of a circuit, and keep *layer* for the tower.

Precisely, the input is a vector $`w\in\mathbb{F}_2^W`$, and the wires at depth 0 are $x^{(0)}=(1,w)$. For each depth $d=1,\ldots,J$ the circuit fixes $n_d$ linear forms $y_p$, the *left operands*, and for each wire $c$ of $x^{(d)}$ it fixes linear forms $l_c$ and $`m_{c,p}`$. All of these forms are over $`\mathbb{F}_2`$ and are evaluated at $x^{(d-1)}$, and

```math
x_c^{(d)}=l_c+\sum_py_p\,m_{c,p}.
```

The constant wire, and any wire needed later, is copied upward. One left operand may serve many gates, and the length of the proof will depend on the number of left operands rather than the number of gates.

A statement fixes $M$ equations $\lambda_j(x^{(J)})=o_j$, with each $\lambda_j$ linear over $`\mathbb{F}_2`$, and $w$ is a witness if they all hold. Binary R1CS is the case $J=1$. A *claim at depth $d$* over a field $E$ is a pair $(A,v)$ of a vector and a value. It is true of $w$ if $\langle A,x^{(d)}\rangle=v$.

We first analyze a layer as an interactive protocol. Before each challenge is drawn, we name a small *bad set* of challenges, such that a prover who convinces the verifier without ever hitting one must have committed to a witness.

**Definition 1 (round-by-round knowledge).** A public-coin oracle proof has rounds $i=1,\ldots,R$, each a message $m_i$ followed by a uniform challenge $\chi_i$. It has errors $\varepsilon_i$ with extractor $\mathcal{E}(m_1,\chi_1,m_2)$ if every prefix $(\mathsf{st},m_1,\chi_1,\ldots,m_i)$, where $\mathsf{st}$ is the statement, defines a set $`\mathcal{B}_i`$ such that:

- (a) $`\Pr[\chi_i\in\mathcal{B}_i]\le\varepsilon_i`$;
- (b) on every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the output of $\mathcal{E}$ is a witness for $\mathsf{st}$.

For the non-interactive proof we ask for an extractor that only watches the queries, and never rewinds.

**Definition 2 (straight-line knowledge error).** An adversary with access to the oracles outputs a statement and a proof, and the verifier runs. The number $t\le 2^{128}$ bounds the distinct queries of both. The extractor reads the log of queries. The error is the probability that the verifier accepts and the extractor's output is not a witness.

## B. The algebraic rounds

As in the protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), we pass a claim down the circuit one depth at a time, until it is a claim about the committed input. Unlike theirs, our verifier takes time linear in the circuit. It carries the whole coefficient vector $A$, and we aim only for short messages.

Let $`E=\mathbb{F}_{2^s}`$ have basis $`b_0,\ldots,b_{s-1}`$ and trace-dual basis $`b_0^{*},\ldots,b_{s-1}^{*}`$. In each lemma the bit vectors are fixed and the prover's messages are arbitrary. A round has *error $\epsilon$* if, whenever the old claim is false, the new claim is true for at most a fraction $\epsilon$ of the challenges. The proofs follow the *discrepancy*, the difference between the two sides of a claim. They also show that honest messages keep a zero discrepancy at zero, so that true claims stay true.

The first step turns the $M$ equations into one claim at depth $J$. Since the equations are over bits, $s$ of them can share one random coefficient.

**Lemma 1 (packed batching).** Index the equations as $j=(u,i)$ with $`i<s`$. For uniform $\tau_u\in E$ put $`A=\sum\tau_ub_i\lambda_{u,i}`$ and $`v=\sum\tau_ub_io_{u,i}`$. If some equation fails, $(A,v)$ is true with probability $1/|E|$.

*Proof.* With $`e_{u,i}=\lambda_{u,i}(x^{(J)})+o_{u,i}`$, the discrepancy is $`\sum_u\tau_u\sum_ie_{u,i}b_i`$, a nonzero linear form in $\tau$. ∎

### Packing the left operands

Now take a claim $(A,v)$ at depth $d$, and substitute the gates. With $x=x^{(d-1)}$, $A'=\sum_cA_cl_c$ and $`A_p=\sum_cA_cm_{c,p}`$, it reads

```math
\langle A',x\rangle+\sum_py_p\langle A_p,x\rangle=v.
```

The sum is an inner product of length $n_d$, and the standard way to shorten one costs two field elements for each halving. But here every left entry is a single bit. Packing the bits $s$ at a time into elements of $E$ shortens the vector by a factor $s$, and we can do that for only one element per halving.

A bit is read back from a packed element $Y=\sum_iy_ib_i$ by a trace: $`y_i=\sum_{t<s}\mathrm{Fr}^t(Yb_i^{*})`$. Substituting this turns the inner product into $s$ terms, where term $t$ is an inner product with the packed vector, squared $t$ times. It remains to merge the terms.

Take $s=2$ and $A'=0$, so that the claim is $Z_0+Z_1^2=v$ for two such inner products. The prover sends a value $\hat{e}$ for $Z_1$, and the verifier squares it itself. That leaves two claims without any squaring, $Z_0=v+\hat{e}^2$ and $Z_1=\hat{e}$, and a random combination of them is a single inner product with the packed vector. For larger $s$, the same step merges the upper half of the terms into the lower half. We call it a *Frobenius round*, and its *arity* $a$ is the number of parts that it merges.

**Lemma 2 (Frobenius halving).** Let $`x\in\mathbb{F}_2^N`$, bits $`y_{u,i}`$ for $`u<n`$ and $`i<s`$, and public vectors $`A_{u,i},A'\in E^N`$ be given. Put $`Y_u=\sum_iy_{u,i}b_i`$. For an $`\mathbb{F}_2`$-linear map $\phi:E\to E$, applied to each coordinate, put

```math
Z(\phi)=\sum_uY_u\sum_ib_i^{*}\langle\phi(A_{u,i}),x\rangle.
```

A *state* $`(\phi_0,\ldots,\phi_{T-1},v)`$ claims that $`\langle A',x\rangle+\sum_{t<T}\mathrm{Fr}^tZ(\phi_t)=v`$.

1. The state with $T=s$ and $\phi_t=\mathrm{Fr}^{-t}$ claims that $`\langle A',x\rangle+\sum_{u,i}y_{u,i}\langle A_{u,i},x\rangle=v`$.
2. Fix $`1\le T'<T`$. Put $a=\lceil T/T'\rceil$, $\phi_t=0$ for $t\ge T$, and $`e_j=\sum_{t<T'}\mathrm{Fr}^tZ(\phi_{t+jT'})`$. The prover sends $`\hat{e}_1,\ldots,\hat{e}_{a-1}`$, honestly the $e_j$. The challenge is independent uniform $`\vartheta_1,\ldots,\vartheta_{a-1}\in E`$. The new state has the $T'$ maps $`\phi'_t=\phi_t+\sum_j\mathrm{Fr}^{-t}(\vartheta_j)\,\phi_{t+jT'}`$ and the value $`v'=v+\sum_j(\mathrm{Fr}^{jT'}\hat{e}_j+\vartheta_j\hat{e}_j)`$. The error is $1/|E|$.
3. At $T=1$ the claim is $\langle A',x\rangle+\sum_uY_uU_u=v$, with $`U_u=\langle\sum_ib_i^{*}\phi_0(A_{u,i}),x\rangle`$.

With $a=2$ this takes $\lceil\log_2s\rceil$ rounds of one element each.

*Proof.* (1) Since $x$ is a bit vector, $`\mathrm{Fr}^tZ(\mathrm{Fr}^{-t})=\sum_{u,i}(Y_ub_i^{*})^{2^t}\langle A_{u,i},x\rangle`$. The sum of $`(Y_ub_i^{*})^{2^t}`$ over $`t<s`$ is the trace of $`Y_ub_i^{*}`$, which is $`y_{u,i}`$.

(2) The old claim is $`\langle A',x\rangle+\sum_{j\ge 0}\mathrm{Fr}^{jT'}e_j=v`$. Let $\delta\ne 0$ be its discrepancy. Since $Z$ is $E$-linear in $\phi$, the new left side is $`\langle A',x\rangle+e_0+\sum_{j\ge 1}\vartheta_je_j`$. With $`\delta_j=e_j+\hat{e}_j`$, the new discrepancy is

```math
\delta+\sum_j\mathrm{Fr}^{jT'}\delta_j+\sum_j\vartheta_j\delta_j.
```

This is $\delta$ if all the $\delta_j$ are zero, and otherwise it is a non-constant affine form in $\vartheta$. Part (3) is the definition of $Z$. ∎

Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster) also uses the powers of the Frobenius map to pass between bits and packed elements. [Diamond and Posen](https://eprint.iacr.org/2024/504) compare it with their own method of packing, ring-switching, and [Liu and Zhang](https://eprint.iacr.org/2025/594) discuss both.

### Folding the inner product

The packed inner product is shortened by the folding of [Bootle et al.](https://eprint.iacr.org/2016/263) When only a few entries remain, the prover sends the left vector outright. We call that message the *tail*. With one factor now public, the claim is linear again.

**Lemma 3 (folds and the tail).** Let the claim be $\langle Y,U\rangle+l=v$, with $Y,U\in E^n$ and $l\in E$.

1. *Fold of arity $a$.* Pad the vectors with zeros and split them into $a$ equal blocks $`Y_{\alpha},U_{\alpha}`$. Put $`Y'=\sum_{\alpha}\vartheta^{\alpha}Y_{\alpha}`$ and $`U'=\sum_{\alpha}\vartheta^{a-1-\alpha}U_{\alpha}`$, and write $`\langle Y',U'\rangle=\sum_{j\le 2a-2}c_j\vartheta^j`$. The prover sends $`\hat{c}_j`$ for $j\ne a-1$, honestly $c_j$, and the challenge is $\vartheta\in E$. The new claim is $`\langle Y',U'\rangle+\vartheta^{a-1}l=\vartheta^{a-1}v+\sum_{j\ne a-1}\hat{c}_j\vartheta^j`$. The error is $(2a-2)/|E|$.
2. *Tail.* The prover sends $\hat{Y}\in E^n$, honestly $Y$, and the challenge is $\vartheta\in E^n$. The new claim is $\langle\hat{Y},U\rangle+\langle\vartheta,Y\rangle+l=v+\langle\vartheta,\hat{Y}\rangle$. The error is $1/|E|$.

*Proof.* (1) We have $`c_{a-1}=\langle Y,U\rangle`$. So the new discrepancy is a polynomial in $\vartheta$, of degree at most $2a-2$, whose coefficient of $\vartheta^{a-1}$ is the old discrepancy. (2) If $\hat{Y}=Y$, the discrepancy is unchanged. Otherwise it is a non-constant affine form in $\vartheta$. ∎

One depth thus consists of Frobenius rounds, folds and a tail, with the left operands indexed as $p=(u,i)$ for $`u<\lceil n_d/s\rceil`$. Throughout, $l$ and the entries of $Y$ and $U$ are $E$-linear forms in $x^{(d-1)}$ with public coefficients, so the claim after the tail is a claim at depth $d-1$.

With arity 2, a depth costs about $\log_2s+2\log_2(n_d/s)$ elements. For a million left operands and $s=106$, that is the 450 bytes of our example. The verifier must update the coefficients. Since $`\phi_0(A_p)=\sum_c\phi_0(A_c)m_{c,p}`$, this takes one table lookup per wire, one product per AND gate, and additions.

The commitment may live in another binary field, $K$. Because the wires are bits, a claim can move there without any message.

**Lemma 4 (field change).** For a uniform $`\mathbb{F}_2`$-linear map $\Theta:E\to K$, replace $(A,v)$ by $(\Theta A,\Theta v)$. The error is $1/|K|$.

*Proof.* On bit vectors $\langle\Theta A,x\rangle=\Theta\langle A,x\rangle$, and $\Theta\delta$ is uniform for $\delta\ne 0$. ∎

## C. One layer as an oracle proof

The algebraic rounds leave one linear claim about the witness. The commitment of [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md) settles it.

### The commitment

The witness becomes $r$ polynomials, the *rows*, over a small field. They are evaluated at a great many *positions*, and the $r$ values at one position form a *column*. The example in this table is the last layer of one of our prototypes. Its code has so low a rate that each opened column is worth about 17 bits of soundness.

| Parameters | Meaning | Example |
| --- | --- | --- |
| $L$, $D$ | The small field is $`F=\mathbb{F}_{2^L}`$, and $`K=\mathbb{F}_{2^{\kappa}}`$ with $\kappa=DL$ and $D\ge 2$ | 27, 4 |
| $r$, $k$ | There are $r$ rows of degree below $k$, where $D$ divides $k$ and $W\le rkL$ | 145, 148 |
| $n$, $q$ | There are $n$ distinct positions in $F$, of which $q$ are opened | $2^{26}$, 6 |
| $\eta$, $e$ | The rows are combined $\eta$ times, with multipliers of degree below $e$, where $`1\le e<k`$ | 2, 59 |
| $s_0$ | An extracted row may have a denominator of degree up to $s_0\ge 0$ | 116 |

Put $N_0=k+e-1$ and $a_0=2k-2+s_0$. Fix points $`\zeta_1,\ldots,\zeta_{k/D}\in K`$ of degree $D$ over $F$, with distinct minimal polynomials. By the Chinese remainder theorem, $`f\mapsto(f(\zeta_j))_j`$ is a bijection $`F[X]_{<k}\to K^{k/D}`$. For an array $\psi\in K^{r\times k/D}$, write $`\tilde{\psi}_i`$ for the polynomial that maps to its row $i$.

The prover pads $w$ to $rkL$ bits with bits that nothing reads, and packs them into an array $\xi$ by a basis of $K$ over $`\mathbb{F}_2`$. This too is a bijection, so every array stands for a vector of bits. A *word* is any set $S$ of points $(x,v)\in F\times F^r$, each a position with a column. The honest word has the point $`(x,(\tilde{\xi}_i(x))_i)`$ for each position $x$. We let a cheater's word omit or repeat positions, and write $`|S'|_x`$ for the number of distinct positions in a set $S'$.

To test the word, the verifier sends multipliers $`c\in(F[X]_{<e}^r)^{\eta}`$, and the prover returns the combined rows $`z\in F[X]_{<N_0}^{\eta}`$. Let $\mathcal{A}(c,z)$ be the set of points that agree with them, meaning that $z^{(l)}(x)=\sum_ic_i^{(l)}(x)v_i$ for all $l$.

This test does not force the rows to be polynomials, only fractions with a small common denominator. A *rational opening* of $\mathcal{A}$ is a pair $(p,g)$ with $p\ne 0$, $\deg p\le s_0$ and $`\deg g_i<s_0+k`$, such that $p(x)v_i=g_i(x)$ on $\mathcal{A}$. The challenge $c$ is *bad* if for some $z$ the set $\mathcal{A}$ has $`|\mathcal{A}|_x>N_0+s_0`$ and no rational opening.

**Fact 1 (bad multipliers are rare).** With $Q=|F|^{\eta}$, a uniform $c$ is bad with probability at most

```math
\varepsilon_1(|S|)=\binom{|S|}{N_0+s_0+1}Q^{-s_0-1}+Q^{-re}+\sum_{\substack{1\le j<r,\ \omega\ge 0\\ je+\omega\le s_0}}\binom{|S|}{k-1+(j+1)\min(\omega+1,e)+\omega}Q^{-je-\omega}.
```

This is Theorem 1 of [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md).

Fractions serve as well as polynomials, since we only need their values at the $\zeta_j$. The one danger is a pole there. So we define the *outcome* of $(S,c,z)$ in three cases. It is *far* if $`|\mathcal{A}|_x\le a_0`$ or $\mathcal{A}$ has no rational opening. Otherwise, take a rational opening by a fixed rule, and divide it by the greatest common divisor of its entries to get $`(p^{*},g^{*})`$.

- If no $`p^{*}(\zeta_j)`$ is zero, the outcome is *regular*, with the array $`\xi_{ij}^{*}=g_i^{*}(\zeta_j)/p^{*}(\zeta_j)`$.
- If some are, it is a *pole* at the first such $j$, with the vector $`\pi=(g_i^{*}(\zeta_j))_i`$.

To prove a linear claim $\langle\psi,\xi\rangle=y$, the prover sends $`z'=\sum_i\tilde{\psi}_i\tilde{\xi}_i`$. The values of $z'$ at the $\zeta_j$ sum to the inner product, and its values at the positions can be checked against columns.

**Lemma 5 (opening a linear claim).** Let $c$ not be bad, let $\deg z'\le 2k-2$, and let $\mathrm{Pass}$ be the set of positions of the points of $\mathcal{A}$ with $`z'(x)=\sum_i\tilde{\psi}_i(x)v_i`$. If $|\mathrm{Pass}|>a_0$, then either the outcome is regular and $`\sum_jz'(\zeta_j)=\langle\psi,\xi^{*}\rangle`$, or it is a pole at some $j$ and $`\sum_i\psi_{ij}\pi_i=0`$. At a pole, $\pi\ne 0$.

*Proof.* Since $a_0\ge N_0+s_0$, rational openings exist. Let $(p,g)$ be the one that the rule takes. The polynomial $`pz'+\sum\tilde{\psi}_ig_i`$ has degree at most $a_0$ and more than $a_0$ roots, so it is zero, and $`p^{*}z'=\sum\tilde{\psi}_ig_i^{*}`$. Evaluating at each $\zeta_j$ gives the two cases. If $\pi$ were zero, the minimal polynomial of $\zeta_j$ would divide all the entries of $`(p^{*},g^{*})`$, which are coprime. ∎

A pole thus survives only if $\psi$ happens to satisfy one linear equation. The protocol makes that unlikely by mixing a random vector $u$ into $\psi$.

### The layer protocol

1. **Commit.** The message is the word, and the challenge is $c$.
2. **Combine the rows.** The message is $z$, honestly $`z^{(l)}=\sum_ic_i^{(l)}\tilde{\xi}_i`$. The challenge is the $\tau$ of Lemma 1, together with $u\in K^r$.
3. **Descend the circuit.** For $d=J,\ldots,1$, run Frobenius rounds, folds and a tail over $E$, with arities fixed in advance.
4. **Change the field.** If $E\ne K$, there is an empty message and the challenge of Lemma 4.
5. **Pack the witness.** Move the constant wire into $v$. Run Lemma 2 over $K$ with $x=(1)$, $A'=0$, the packing basis, and the bits of $w$ as $y$, so that $Y=\xi$. It ends in a claim $\langle\psi^{\circ},\xi\rangle=y^{\circ}$. In its last round the message also has $`\hat{y}_u`$, honestly $`\sum_{i,j}u_i\xi_{ij}`$, and the challenge also has $\gamma\in K$. Put $`\psi_{ij}=\psi_{ij}^{\circ}+\gamma u_i`$ and $`y=y^{\circ}+\gamma\hat{y}_u`$.
6. **Open.** The message is $`z'\in F[X]_{<2k-1}`$, honestly $`\sum_i\tilde{\psi}_i\tilde{\xi}_i`$. The challenge is $q$ positions, and the verifier reads one point of $S$ at each. It accepts if these points satisfy the $\eta+1$ row equations that define $\mathrm{Pass}$, and $\sum_jz'(\zeta_j)=y$.

The positions may be drawn in two ways. With *subsets* they are a uniform $q$-subset, and we put $\Gamma(a)=\binom{a}{q}/\binom{n}{q}$. With *strata*, the positions are divided in advance into $q$ groups of sizes $n^{(1)},\ldots,n^{(q)}$, one is drawn uniformly from each, and we put $\Gamma(a)=(a/q)^q/\prod_in^{(i)}$. Either way, all $q$ fall in a given set of $a$ positions with probability at most $\Gamma(a)$. For strata, this is the inequality of arithmetic and geometric means.

The last sentence of the theorem counts the possible bad sets, which Section G will need.

**Theorem 1 (one layer).** The protocol is perfectly complete and satisfies Definition 1 with the errors below. The extractor outputs the first $W$ bits $`w^{*}`$ of $`\xi^{*}`$. The set $`\mathcal{B}_R`$ is empty when $|\mathrm{Pass}|>a_0$. For words with one point per position, $`\mathcal{B}_i`$ is always contained in a member of a family of at most $2^{S_i}$ sets, each of density at most $\varepsilon_i$, and this family depends on the parameters only.

| Round | $\varepsilon_i$ | $S_i$ |
| --- | --- | --- |
| 1 | $\varepsilon_1(\vert S\vert)$ | $nrL$ |
| 2 | $\max(2^{-s},2^{-\kappa})$ | $\max(M,r\kappa)+1$ |
| Frobenius round of arity $a$ over $E$ | $2^{-s}$ | $as$ |
| Fold of arity $a$ | $(2a-2)2^{-s}$ | $(2a-1)s$ |
| Tail of $n'$ elements | $2^{-s}$ | $(n'+1)s$ |
| Field change | $2^{-\kappa}$ | $s$ |
| Frobenius round of arity $a$ over $K$ | $2^{-\kappa}$ | $(a+1)\kappa$ |
| $R$ | $\Gamma(a_0)$ | $\log_2\binom{n}{a_0}$ |

*Proof.* For completeness, honest messages keep all claims true, honest rows pass everywhere, and $`z'(\zeta_j)=\sum_i\psi_{ij}\xi_{ij}`$.

Let $`\mathcal{B}_1`$ be the set of bad $c$. If $|\mathrm{Pass}|\le a_0$, let $`\mathcal{B}_R`$ be the set of challenges that lie inside $\mathrm{Pass}$. The other bad sets depend on the outcome, which is fixed before $\chi_2$. They are empty if the outcome is far, or if it is regular and $`w^{*}`$ is a witness. Two cases remain.

*A pole at $j$.* Put $`\mathcal{B}_2=\{\langle u,\pi\rangle=0\}`$, and if $`\chi_2\notin\mathcal{B}_2`$, put $`\mathcal{B}_{R-1}=\{\sum_i\psi_{ij}\pi_i=0\}`$. The last round of step 5 has $T'=1$, so $\psi^{\circ}$ is affine in $\vartheta$. The condition is therefore an affine form in $(\vartheta,\gamma)$, and its coefficient of $\gamma$ is $\langle u,\pi\rangle\ne 0$. The other sets are empty.

*Regular, and $`w^{*}`$ is not a witness.* Evaluate the circuit at $`w^{*}`$, so that every wire is a bit. If $i=2$ or the previous claim is false, let $`\mathcal{B}_i`$ be the set of challenges that make the new claim true, and otherwise let it be empty. Lemmas 1 to 4 bound these sets. In round $R-1$ the discrepancy of Lemma 2 gains a term $\gamma\delta_u$, where $\delta_u$ is the error in $`\hat{y}_u`$. It is still a nonzero constant or a non-constant affine form.

For condition (b), take an accepted transcript that avoids all the $`\mathcal{B}_i`$. Every queried position is in $\mathrm{Pass}$, whichever point was read, so $|\mathrm{Pass}|>a_0$ and Lemma 5 applies. A pole would put $\chi_2$ or $`\chi_{R-1}`$ in its bad set. So the outcome is regular, and the last claim $`\langle\psi,\xi^{*}\rangle=y`$ is true. If $`w^{*}`$ were not a witness, the first round with a true claim would have $`\chi_i\in\mathcal{B}_i`$.

For the families, we count the bits that name each set. The word names $`\mathcal{B}_1`$, and the equations' error bits or $\pi$ name $`\mathcal{B}_2`$. An algebraic round's set is named by the coefficients of its nonzero form or polynomial, or by $\delta$ for the field change. A set of $a_0$ positions that contains $\mathrm{Pass}$ serves for $`\mathcal{B}_R`$. ∎

The next lemma is what makes a layer cheap to hide. The verifier multiplies the prover's messages by challenges and squares them, and both operations are linear over bits. The tails are the only messages that enter the coefficients of later claims, so they will stay in the clear.

**Lemma 6 (linear decision).** Fix the statement, all challenges and the tails $\hat{Y}$. Then the verifier's decision is a system of $q(\eta+1)L+\kappa$ affine equations over $`\mathbb{F}_2`$ in the bits of the other messages and of the $q$ columns, and the verifier can compute the system without them.

*Proof.* In Lemmas 1 to 4, coefficient vectors and maps are updated from challenges and tails only, so $\psi$ is fixed. The value $v$ is updated by additions, products with fixed elements, powers of $\mathrm{Fr}$, and $\Theta$, so $y$ is $`\mathbb{F}_2`$-affine in the messages. The row equations and the sum $\sum_jz'(\zeta_j)$ are $F$-linear in the coefficients of $z$ and $z'$ and in the columns. The degree bounds hold by the lengths of the messages. ∎

## D. The virtual Keccak trace

We now express a list of Keccak calls as a layered relation with a small witness. The trace is *virtual* in that most of its states are never committed, and exist only as wires.

Let $f$ be Keccak-$`p[1600,R_0]`$. SHAKE128 has $R_0=24$ rounds, and TurboSHAKE128 of [Bertoni et al.](https://eprint.iacr.org/2023/342) has 12. A round applies an invertible $`\mathbb{F}_2`$-linear map, then the map $\mathrm{Chi}$ on each of 320 rows of 5 bits, and then adds a constant. Only $\mathrm{Chi}$ has AND gates. With $\bar{a}=1+a$ and indices modulo 5, it is $`\mathrm{Chi}(a)_i=a_i+\bar{a}_{i+1}a_{i+2}`$. So a round costs one depth going forward, and by the next lemma it costs two going backward.

**Lemma 7 (inverting Chi).** If $b=\mathrm{Chi}(a)$, then $`a_i=b_i+\bar{b}_{i+1}(b_{i+2}+\bar{b}_{i+3}b_{i+4})`$. The map $\mathrm{Chi}$ has depth 1, with 3 left operands per row. Its inverse has depth 2, with 3 and 5 left operands at the two depths, or with 2 and 2.

*Proof.* We have $`\bar{b}_{i+1}a_{i+2}=(\bar{a}_{i+1}+\bar{a}_{i+2}a_{i+3})a_{i+2}=\bar{a}_{i+1}a_{i+2}`$, so $`a_i=b_i+\bar{b}_{i+1}a_{i+2}`$. Applying this three times gives the formula, plus the term $`\bar{b}_{i+1}\bar{b}_{i+3}\bar{b}_ia_{i+1}`$. Two more applications, with $`\bar{b}_jb_j=0`$, turn that term into $`a_i\prod_j\bar{b}_j`$, which vanishes unless $b=0$. If $b=0$, then $`a_i=a_{i+2}`$ for all $i$, so $a$ is constant, and $a=0$ because $\mathrm{Chi}$ fixes the all-ones row. So the term is always zero.

Each product $`a_ja_{j+1}`$ contains $a_0$, $a_2$ or $a_4$, and these are the left operands of $\mathrm{Chi}$. For the inverse, compute $t=\mathrm{Chi}(b)$, and then $`b_i+\bar{b}_{i+1}t_{i+2}`$ with all five $b_j$ as left operands. For 2 and 2, note that the formula's cubic monomials have the index sets 134, 024, 013, 124 and 023. Form $b_0b_1$, $b_0b_2$, $b_1b_2$ and $b_1b_3$ at depth 1, with left operands $b_0$ and $b_1$. Every monomial of the formula is then a wire, or a wire times $b_3$ or $b_4$. ∎

At depth 8, one committed state therefore reaches 8 rounds forward and 4 backward, which is half of the permutation. For a whole call we commit to the states after rounds 4 and 16, and require that they meet:

```math
\underset{\text{input}}{0}\ \longleftarrow\ \underset{\text{committed}}{\mathbf{4}}\ \longrightarrow\ \underset{\text{must agree}}{12}\ \longleftarrow\ \underset{\text{committed}}{\mathbf{16}}\ \longrightarrow\ \underset{\text{output}}{24}
```

The call's input and output are now outputs of the circuit, so linear equations can speak about them. [Baum et al.](https://eprint.iacr.org/2026/109) make committed Keccak states meet in this way, four rounds forward and two backward, and [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) prove uncommitted Keccak rounds by sumcheck.

To describe sponges, we chain the calls. A *call system* has calls $c=1,\ldots,N$. Each has a block $`\mathsf{m}_c\in\mathbb{F}_2^{1344}`$, a start state $`\mathsf{in}_c`$, and the output $`\mathsf{out}_c=f(\mathsf{in}_c+(\mathsf{m}_c\Vert 0^{256}))`$. The start state is a public constant, or else $`\mathsf{out}_{c'}`$ for a fixed $`c'<c`$. The system has $M'$ affine equations in the bits of all the $`\mathsf{m}_c`$ and $`\mathsf{out}_c`$, and a *solution* is a choice of blocks that satisfies them. A *schedule* says that each call has $C$ committed states, and that state $i$ is run $\beta_i$ rounds backward and $\varphi_i$ forward.

**Lemma 8 (virtual trace).** Take a call system, and a schedule of integers $\beta_i,\varphi_i\ge 0$, for $i=1,\ldots,C$, with $\sum(\beta_i+\varphi_i)=R_0$. There is a layered relation with $`W=1600\,CN`$, $J=\max_i\max(\varphi_i,2\beta_i)$ and $`M=(1600\,C-1344)N+M'`$, whose circuit depends only on $N$ and the schedule, and whose witnesses are in efficient bijection with the solutions $`(\mathsf{m}_c)`$.

*Proof.* The witness holds $C$ states per call, and state $i$ stands after $`\sum_{i'<i}(\beta_{i'}+\varphi_{i'})+\beta_i`$ rounds. By Lemma 7 the circuit can run each state $\varphi_i$ rounds forward and $\beta_i$ rounds backward within depth $J$, and it copies the ends to depth $J$. Let $I_c$ be the first backward end of call $c$, and $O_c$ its last forward end. Read $`\mathsf{in}_c`$ as the constant or as $`O_{c'}`$. There are three groups of equations:

1. The forward end of state $i$ equals the backward end of state $i+1$.
2. The last 256 bits of $`I_c+\mathsf{in}_c`$ are zero.
3. The $M'$ equations hold, with $`\mathsf{m}_c`$ the first 1344 bits of $`I_c+\mathsf{in}_c`$, and $`\mathsf{out}_c=O_c`$.

Rounds are bijections, so the first group holds exactly when the states are the intermediate states of $f$ on $I_c$, and then $O_c=f(I_c)$. By induction on $c$, a witness gives a solution, and the blocks of a solution determine $I_c$ and so all the states. ∎

The schedule trades committed bits against depth. The one in the picture, $(\beta,\varphi)=(4,8)$ twice, takes 3,200 bits per call at $J=8$, and our prototypes use it in the last layer. In a middle layer they use $(1,2)$ eight times, which takes 12,800 bits at $J=2$.

Either way, the witness is nothing but Keccak states. Digests, columns and messages need no bits of their own, and the circuit has no field arithmetic, multiplexers or checks that a value is a bit. Even the wiring between calls lives in the equations.

## E. The tower with digests

The tower has layers $\ell=0,\ldots,\Lambda$, of which the first $\Lambda$ are hidden. Layer $\ell$ runs the layer protocol for a relation $`\mathcal{R}_{\ell}`$ and a statement $`\mathsf{st}_{\ell}`$. At the base, $`\mathsf{st}_0=x`$ is what we set out to prove, and $`\mathcal{R}_0`$ is a layered relation whose equations are $\mathsf{gen}(\mathsf{id},x)$, for a deterministic map $\mathsf{gen}$. Here $\mathsf{id}$ names all the parameters, the base circuit and $\mathsf{gen}$. Each higher relation will say that the layer below can be opened.

### Two hashes

We use one hash outside the circuits and another inside them.

**The challenge hash** $\rho$ has 256-bit answers. Every input to it names either a layer or a separate *key domain*. Each layer has its own transcript, which starts at $`\mathrm{cv}_0=\rho(\mathsf{init},\ell,\mathsf{id},\mathsf{st}_{\ell})`$. In round $i$ the prover supplies a string $\mu_i$, which stands for the message $m_i$, and a nonce $\nu_i$, and

```math
\mathrm{cv}_i=\rho(\mathsf{chain},\ell,i,\mathrm{cv}_{i-1},\mu_i,\nu_i).
```

The round *passes* if $`\mathrm{cv}_i<2^{256-g_i}`$, where the real number $g_i\ge 0$ is its grinding in bits. The challenge $\chi_i$ is read from the *stream* $`\rho(\mathsf{exp},\ell,i,\mathrm{cv}_i,j)`$, $j\ge 0$, by rejection sampling where needed.

**The hidden layers' hash** $h$ is SHAKE128 under a public key. The key is the block $\mathsf{k}=\rho(\mathsf{key},\mathsf{id},x)\Vert 0^{1088}$. We will want to swap Keccak for an ideal permutation, so we define $h$ over any permutation $P$ of 1600 bits. On blocks $`\mathsf{m}_1,\ldots,\mathsf{m}_j`$ the sponge has the states $`\mathsf{sp}_0=0`$ and $`\mathsf{sp}_i=P(\mathsf{sp}_{i-1}+(\mathsf{m}_i\Vert 0^{256}))`$. Let $h^P(m)$ be the first 256 bits of the state after $\mathsf{k}$ and then $m$, with SHAKE's padding. Thus $h^f(m)$ is SHAKE128 of $\mathsf{k}\Vert m$.

The aggregate prototypes take SHA-256 for $\rho$, under a condition given in Section J. Their inner proof and base circuit rely on a third hash. They are built on [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), which models BLAKE3's compression function, with any key input, [as a random oracle](../systems/hash-modes.md).

**Generation rule.** The base circuit and $\mathsf{gen}$ are fixed by the protocol, and not chosen by the prover. The circuit has no oracle gates. The map $\mathsf{gen}$ reads $\rho$ at most in the key domain, and never reads $P$.

All the theorems below assume this rule. Proposition 1 shows that the limit on what $\mathsf{gen}$ reads of $\rho$ is needed, and what can replace it.

### A hidden layer

A hidden layer commits to its word by a forest of complete 5-ary Merkle trees under $h$, each of depth at least 1, with one leaf for each position. The *cap* is the list of the roots, and $\mu_1=h(\text{cap})$. Every later round is either *hashed*, with $\mu_i=h(m_i)$, or *clear*, with $\mu_i=m_i$. Tails are always clear. Each input to $h$ ends in a tag that names its kind and fixes its length: leaf $(\ell)$, node $(\ell,\text{height},\text{index in the forest})$, cap $(\ell)$, or message $(\ell,i)$.

The prover sends $`\mathsf{clear}_{\ell}=(\mu_i,\nu_i)_i`$. It keeps the opening $`\mathsf{open}_{\ell}`$, which consists of the cap, the $q$ columns, the five children's digests of each node on their paths, and the messages of the hashed rounds.

The next statement is $`\mathsf{st}_{\ell+1}=(\mathsf{st}_{\ell},\mathsf{clear}_{\ell})`$. The next relation, $`\mathcal{R}_{\ell+1}`$, is that of Lemma 8 for the calls that evaluate $h^f$ on $`\mathsf{open}_{\ell}`$. The verifier absorbs the key itself, so each evaluation starts from the constant $f(\mathsf{k}\Vert 0^{256})$. The equations fix the tags and the padding, equate each digest with its slot in the parent or with $\mu_i$, and include the system of Lemma 6. The queried positions change only these equations, never the circuit.

For that, the number of calls must be the same whatever the positions. With strata this is automatic, because we take the $q$ trees as the strata, and the paths never meet. With subsets the number of trees is free, and a node on several paths is hashed once. We then impose a *node bound*: if the $q$ paths have more than a fixed number of nodes, the verifier rejects and $`\mathcal{R}_{\ell+1}`$ gets the equation $0=1$. This multiplies the honest prover's success rate per nonce by the probability that the bound holds. If the paths have fewer nodes, we fill up with dummy calls, which start from the same constant and whose whole block is fixed by equations. In both cases, equations $0=0$ make $M$ constant too.

### The last layer and the verifier

The last layer is an ordinary Fiat–Shamir proof that hashes only with $\rho$. It commits to its word by at most 5 binary trees of equal height, with inputs $(\mathsf{leaf},\Lambda,v)$ and $(\mathsf{node},\Lambda,\text{height},y_0,y_1)$. The string $\mu_1$ lists the roots, all other rounds are clear, the positions are a $q$-subset, and the columns and their siblings are sent. The whole proof is $`(\mathsf{clear}_0,\ldots,\mathsf{clear}_{\Lambda-1})`$ followed by the last layer.

For the analysis, each hidden layer gets a verifier that is shown the opening. This verifier, $`V_{\ell}^{\rho,P}(\mathsf{st}_{\ell+1},\mathsf{open}_{\ell})`$, does four things:

1. It checks that all rounds of the layers up to $\ell$ pass, and that their node bounds hold.
2. It computes $`\mathcal{R}_1,\ldots,\mathcal{R}_{\ell}`$, with the real $f$.
3. It checks all digests of $`\mathsf{open}_{\ell}`$ under $h^P$.
4. It checks the system of Lemma 6.

The real verifier $`V_{\Lambda}=V_{\Lambda}^{\rho,f}`$ does the same with the last layer's trees.

**Lemma 9 (link between layers).** If all rounds of the layers up to $\ell$ pass and their node bounds hold, then the witnesses of $`\mathcal{R}_{\ell+1}`$ are in efficient bijection with the strings $`\mathsf{open}_{\ell}`$ that $`V_{\ell}^{\rho,f}`$ accepts. Hence the tower is complete, up to failed searches for nonces. The circuit of $`\mathcal{R}_{\ell+1}`$ is fixed by $\mathsf{id}$, and its equations are computed from $`\mathsf{st}_{\ell+1}`$ with no queries to $P$, and with queries to $\rho$ only in the layers up to $\ell$ and the key domain.

*Proof.* A solution of the call system is a choice of the unfixed block bits, that is, of $`\mathsf{open}_{\ell}`$, which satisfies exactly the remaining checks of $`V_{\ell}^{\rho,f}`$. Lemma 8 gives the bijection. Completeness follows from Theorem 1, if the prover skips last-round nonces that break the node bound.

By Lemma 8, the circuit depends only on the number of calls and the schedule. The equations use $\mathsf{k}$, the $\mu_i$, the positions and the system of Lemma 6. That system depends on the tails, the challenges of layer $\ell$ and the equations of $`\mathcal{R}_{\ell}`$. The claim about queries follows by induction on $\ell$, starting from the generation rule. ∎

The proof may be compressed further for transmission. Any deterministic decoder with access to $\rho$ may precede $`V_{\Lambda}`$, since we can run it inside the adversary and count its queries in $t$. This covers sending positions in place of roots, coding the nonces, and letting the verifier search for their low bits. It also covers the *short format* of [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md), which omits the coefficients that the verifier's checks determine: $q$ of each combined row, and $D$ more of $z'$. The honest prover may also skip nonces that give long paths.

### Extraction

To extract from a hidden layer, we must read Merkle trees out of a log of queries to the permutation. The usual argument on the graph of a sponge shows that this is possible, unless the last 256 bits of two states coincide by accident.

**Lemma 10 (sponge log).** Let $P$ be a uniform permutation that gets $t\le 2^{128}$ forward and inverse queries. Call the last 256 bits of a state its *inner part*. Call a forward query *rooted* if the inner part of its input is zero, or is the inner part of the answer to an earlier rooted query. Outside an event of probability at most $`(1+2^{-1400})\,t(t+1)/2^{257}`$:

- every rooted query has exactly one *history*, a list of blocks $`\mathsf{m}_1,\ldots,\mathsf{m}_j`$ that leads to it, which is known before its answer and whose proper prefixes are histories of earlier rooted queries;
- all calls of any sponge evaluation contained in the final log were first asked as rooted forward queries, in order.

Given the past, the first 1344 bits of a fresh forward answer lie in any set with at most $1+2^{-1400}$ times the uniform probability.

*Proof.* A fresh answer is uniform on at least $2^{1600}-t$ values, which gives the factor. The event is that one of two things happens:

- the answer to a rooted query has an inner part that is zero, or is the output inner part of an earlier rooted query, or is the input inner part of an earlier pair that is not rooted;
- the answer to an inverse query has an inner part that is zero, or is the output inner part of an earlier rooted query.

The $i$-th query has at most $i$ such values to hit, which gives the bound. Outside the event, rooted outputs have distinct nonzero inner parts. So a rooted query has one predecessor, and its block is the sum of the two outer parts.

Now take an evaluation in the log, with inputs $u_1,\ldots,u_j$. The pair at $u_1$ has inner part zero, so it was asked forward and is rooted. Suppose that the query at $u_i$ is rooted. If the pair at $`u_{i+1}`$ had been logged no later, the answer at $u_i$ would have hit its input inner part, which is in the event whether or not that pair is rooted. If it had been logged later by an inverse query, that answer would be in the event. So it is a later rooted query. ∎

Let $\varepsilon=\max 2^{-g_i}\varepsilon_i$, over all layers and rounds, be the largest round error after grinding.

**Theorem 2 (last layer, real hash).** Let $\rho$ be a random oracle and $f$ the real permutation. The straight-line knowledge error of $`V_{\Lambda}`$ for $`\mathcal{R}_{\Lambda}`$ is at most $`\bar{\delta}=t\varepsilon+1.5\,t^2/2^{256}`$. For $\Lambda\ge 1$ the extractor outputs an opening $`\mathsf{open}_{\Lambda-1}`$ that $`V_{\Lambda-1}^{\rho,f}`$ accepts. For $\Lambda=0$ it outputs a witness of $`\mathcal{R}_0`$.

**Theorem 3 (hidden layer, opened, ideal permutation).** Let $`\ell<\Lambda`$, and let $P$ be a uniform permutation, independent of the random oracle $\rho$. The straight-line knowledge error of $`V_{\ell}^{\rho,P}`$ for $`\mathcal{R}_{\ell}`$ is at most $`t\varepsilon+2.01\,t^2/2^{256}`$.

An input to $\rho$ counts as one query, however many blocks it has. The two theorems share a proof. Unless two 256-bit values coincide by accident, whatever a digest stands for was fixed before the challenge that follows it. Each query that extends a transcript is then a single attempt at a bad set.

*Proof.* For Theorem 2, put $\ell=\Lambda$. Fix $\rho$ outside layer $\ell$, and average at the end. By the generation rule and Lemma 9, $`\mathcal{R}_{\ell}`$ and $\mathsf{k}$ are then functions of $`\mathsf{st}_{\ell}`$. We may ignore node bounds, since they only remove accepting runs.

In Theorem 2, the *hash queries* are the leaf and node queries. In Theorem 3, we exclude the event of Lemma 10, and a hash query is a rooted query whose history is one block followed by a padded, tagged input of layer $\ell$. By its answer we mean the digest.

*Clashes.* The *type* of a query is its tag, or $\mathsf{init}$, or $(\mathsf{chain},i)$, or $(\mathsf{exp},i)$. A *pointer* is a 256-bit field of a query that the construction fills with an answer of a fixed type. A fresh query of a type other than $\mathsf{exp}$ *clashes* if its answer hits a *target*: the answer of an earlier query of its type, or a pointer to its type in an earlier query.

An earlier query gives a fresh one at most one target, except that a parent whose children share a type gives them up to five. In a hidden layer these parents are the nodes of height 1, over the leaves. In the last layer they are all the nodes, and the round-1 query, which we place above the roots. In both cases parent and child have heights of opposite parity. With $t_0$ and $t_1$ queries of each parity, the targets therefore number at most $\binom{t}{2}+4t_0t_1\le\binom{t}{2}+t^2$ on every run. This gives the second term of Theorem 2. Adding the event of Lemma 10 gives $`(1+2^{-1400})\,2t^2/2^{256}`$ for Theorem 3.

*Sampling.* On a fresh chain query, draw the answer together with an independent stream. If there is no clash, no $\mathsf{exp}$ value at that answer is defined yet, and we define those values by the stream. The result is still a random oracle.

*Prefixes.* Suppose that there has been no clash so far. A fresh chain query of round $i$ is *linked* if its pointer $`\mathrm{cv}_{i-1}`$ is the answer to an earlier $\mathsf{init}$ query, for $i=1$, or to an earlier linked query of round $i-1$. Through its ancestors, a linked query defines a *prefix* of the oracle proof:

- The statement and the clear messages are read from the queries, and the earlier challenges from the ancestors' streams.
- The word is found by *descent* from $\mu_1$, through the hash queries that precede the round-1 ancestor and, in a hidden layer, have first block $\mathsf{k}$. Where the descent fails, the column is 0.
- The message of a hashed round $j$ is the content of the hash query with answer $\mu_j$ that precedes the round-$`j`$ ancestor, or 0 if there is none.

The query is *lucky* if it passes and its challenge is in $`\mathcal{B}_i`$. The prefix is fixed before the answer and the stream are drawn, so this has probability at most $\varepsilon$.

*Conclusion.* Let the verifier accept, with no clash and no lucky query. A query whose answer fills a pointer of another query was then asked first. So the verifier's chain queries are linked to each other, every opened leaf, node and cap precedes its parent and the round-1 query, and every hashed message precedes its chain query. The verifier of the oracle proof therefore accepts the transcript that the prefixes define, and no $\chi_i$ is in $`\mathcal{B}_i`$. The extractor reads the word, $c$ and $z$ from the log, and applies Theorem 1 and then Lemma 9. ∎

The extractor takes $\tilde{O}(t)$ steps and $O(\eta ren)$ operations in $F$, where $\eta ren=2\cdot145\cdot59\cdot2^{26}\approx2^{40}$ for the example of Section C. It then solves a linear system for the rational opening, for which $2s_0+k$ points suffice, by the proof of Lemma 2 of [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md).

The error bounds for $`\mathcal{R}_{\ell}`$, here and in Theorems 5 to 7, use the lower layers only through the last sentence of Lemma 9. So the base layer can be replaced by any other whose call system has constant $N$ and $M$ and is computed from $`\mathsf{st}_1`$, which contains $x$, with queries only to layer 0 and the key domain. The bounds for $\ell\ge 1$ still hold, with $\varepsilon$ taken over the layers from $\ell$ up. What a witness of $`\mathcal{R}_1`$ then proves depends on that base layer. Section K treats the one in the aggregate prototypes.

### Why the generation rule is needed

A map $\mathsf{gen}$ that can compute challenges can look ahead, and choose false equations that the batching step will not notice. The remedy is to hash the generated equations themselves into the transcript. [Fenzi](https://eprint.iacr.org/2026/1838) studies this failure for generated relations in general, and proves that the remedy works (Theorem 5.5 there). Here are both for our tower.

**Proposition 1 (the generation rule).** (a) Let $\Lambda=0$ and $M>s$. There is a map $\mathsf{gen}$ that reads $\rho$ in layer 0, such that no $x$ has a witness and yet a prover as efficient as the honest one is always accepted, up to failed searches for nonces.

(b) Keep the circuit fixed and free of oracle gates. Let the verifier's $`\mathrm{cv}_0`$ of layer $\ell$ also absorb $\mathsf{k}$ and a string that, with $`\mathsf{st}_{\ell}`$, determines the equations of $`\mathcal{R}_{\ell}`$ without oracles. Then Theorems 2, 3 and 7 hold for layer $\ell$ whatever $\mathsf{gen}$ reads, with its queries counted in $t$.

*Proof.* (a) Rounds 1 and 2 do not use the equations. Let $\mathsf{gen}(\mathsf{id},x)$ run them for $w=0$, with the first passing nonces, and read $\tau$. Since $M>s$, there is a nonzero $`e\in\mathbb{F}_2^M`$ with $`\sum\tau_ub_ie_{u,i}=0`$. The map outputs $\lambda_j=0$ and $o_j=e_j$, so some equation reads $0=1$. The prover uses the same nonces. The claim after round 2 is $(0,0)$, which is true of $w=0$, and honest messages keep it true.

(b) Run the computation of the string and of $\mathsf{k}$ inside the adversary, and let the statement include them. Do not fix $\rho$ outside layer $\ell$. The prefix of a linked query takes the relation and the key from its $\mathsf{init}$ ancestor, so it is still fixed before the answer is drawn. Both are read as data and not as pointers, and queries to $\rho$ outside layer $\ell$ have no type, so the count of clashes stands. ∎

For $\ell\ge 1$, the string of part (b) lists the lower layer's positions, its $q(\eta+1)r$ row coefficients in $F$, the challenges of its steps 3 to 5, and the constant term of $y$. For $\ell=0$, it is the part of the equations that depends on $x$ or on an oracle. It adds no bytes to the proof. Above a layer of $2^{23}$ witness bits, [we compute](../../code/recursion/keccak-layer-tower/composition.py) that it adds about 32 kB of hashing.

### Shorter digests and quantum queries

The last layer can shorten its Merkle paths with a [*sorted tree*](../sets/short-digest-merkle-trees.md). Such a tree has digests below 256 bits, and binds the prover only to a set of points, which may be somewhat larger than the honest word. This is why Theorem 1 allows arbitrary sets. The same page has a bound for quantum attackers, which rests on a lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834).

**Corollary 1 (sorted tree; quantum queries).** The last layer meets Definition 2 of [the sorted Merkle trees](../sets/short-digest-merkle-trees.md), with $`\mathsf{st}_{\Lambda}`$ as the statement and $\varepsilon_1$ evaluated at the enlarged size of the set. Let it use the trees and the transcript of that page, whose challenge queries read the full prefix. Then Theorem 1 there replaces $\bar{\delta}$. Against $t$ quantum queries, Theorem 2 there bounds the last layer's knowledge error by

```math
6t^2\max(\varepsilon+t2^{-256},\ n_0t2^{-\sigma_{*}})+t2^{-255},
```

for $n_0\ge 2$ roots and node outputs of at least $`\sigma_{*}`$ bits.

*Proof.* The errors and the extractor of our Theorem 1 hold for arbitrary sets $S$, which is what that definition asks. The game there forbids the protocol and its relation to call the oracle. So, as in the proof of Theorem 2, we fix $\rho$ outside layer $\Lambda$, give those values to the adversary, and average at the end. A query to $\rho$, even a quantum one, then takes at most one query to the oracle of layer $\Lambda$. ∎

With 128-bit rounds, a few roots and digests of 213 bits or more, the quantum bound reaches $1/2$ near $t=2^{62}$.

## F. What composes and what does not

To extract a witness from the whole tower, we peel it from the top. The last layer's extractor gives an accepted opening of the layer below. The attacker and that extractor together are then an attacker against the lower layer, with its opening shown, and we repeat. Whatever extractors we use on the way down, their errors add.

**Theorem 4 (composition).** Let $`\mathcal{A}_{\Lambda}`$ be an adversary against $`V_{\Lambda}`$, let $`\mathcal{E}_{\Lambda}`$ be the extractor of Theorem 2, Theorem 7 or Corollary 1, and let $`\mathcal{E}_0,\ldots,\mathcal{E}_{\Lambda-1}`$ be any algorithms with access to $\rho$ and to the run so far. Let $`\mathcal{A}_{\ell-1}`$ run $`\mathcal{A}_{\ell}`$, $`V_{\ell}^{\rho,f}`$ and $`\mathcal{E}_{\ell}`$, and output $`\mathsf{st}_{\ell}`$ with the opening that Lemma 9 gives. Let $`\delta_{\ell}`$ be the probability that $`V_{\ell}^{\rho,f}`$ accepts the output of $`\mathcal{A}_{\ell}`$ and $`\mathcal{E}_{\ell}`$ does not output a witness of $`\mathcal{R}_{\ell}`$. Then the probability that $`V_{\Lambda}`$ accepts and $`\mathcal{E}_0`$ does not output a witness of $`\mathcal{R}_0`$ is at most $`\delta_0+\cdots+\delta_{\Lambda}`$.

*Proof.* If $`V_{\ell}`$ accepts, then all lower rounds pass and their node bounds hold. If $`\mathcal{E}_{\ell}`$ also succeeds, then $`V_{\ell-1}^{\rho,f}`$ accepts, by Lemma 9. Take a union bound. ∎

### The heuristic

Theorems 2 and 7 bound $`\delta_{\Lambda}`$, but Theorem 3 does not bound the other terms. In its game, layer $\ell$ hashes with an ideal permutation $P$, although its circuit may still contain the real $f$, and the extractor reads the log of queries to $P$. The real tower has $P=f$, and $f$ leaves no log.

So we use the *random-oracle heuristic*, the usual heuristic of recursion. We take the bound of Theorem 3 for $`\delta_{\ell}`$ anyway, with $t$ the cost of $`\mathcal{A}_{\ell}`$ counted in hashes. We do this only for *uniform* adversaries, which have no precomputed advice.

The cost of $`\mathcal{A}_{\ell}`$ includes the verifiers and extractors of the higher layers. Suppose that each layer multiplies it by an overhead $\mathsf{o}$, so that $`\delta_{\ell}`$ is taken at $\mathsf{o}^{\Lambda-\ell}t$. An overhead of 1 charges the extractors nothing for storing and searching a log of $t$ entries. Sorting that log takes about $t\log_2t$ steps, and $\mathsf{o}=128$ charges each of them as a hash. [We compute](../../code/recursion/keccak-layer-tower/composition.py) the value of $\log_2t$ at which the sum reaches $1/2$, for the round errors of our prototypes. Only the column $\Lambda=0$ is free of the heuristic.

| $\varepsilon$ | Overhead $\mathsf{o}$ | $\Lambda=0$ | $\Lambda=1$ | $\Lambda=2$ | $\Lambda=3$ |
| --- | --- | --- | --- | --- | --- |
| $\frac{15}{16}2^{-128}$ | 1 | 126.5 | 125.6 | 125.2 | 124.8 |
| $\frac{15}{16}2^{-132}$ | 1 | 127.2 | 126.5 | 126.2 | 126.0 |
| $\frac{15}{16}2^{-132}$ | 2 | 127.2 | 125.8 | 124.7 | 123.7 |
| $\frac{15}{16}2^{-132}$ | 128 | 127.2 | 119.9 | 112.9 | 105.9 |

With no overhead, three hidden layers cost less than two bits in all. An overhead costs up to $\log_2\mathsf{o}$ more bits for each of them. Better rounds would gain little, because digests and capacity have 256 bits: even $\varepsilon=0$ gives only 126.3 for $\Lambda=2$.

The recursion inside the inner proof adds its own errors, under the same heuristic. In the aggregate prototypes it has up to ten levels, with rounds of at least 132.2 bits and a collision term of $t^2/2^{257}$ each. The base circuit runs one more level of Fiat–Shamir, in the *table rounds* of Section K. If we count each level once, take $\mathsf{o}=1$ and charge the base layer as in Theorem 3, then the total for $\Lambda=2$ and 132-bit rounds reaches $1/2$ at $t=2^{125.6}$. An overhead compounds through these levels too. The table rounds and the inner proof's top level are both read from the base layer's witness, so they are taken at $\mathsf{o}^3t$, and the tenth level at $\mathsf{o}^{12}t$. Then $\mathsf{o}=2$ gives $t=2^{115.7}$. Counting every merged proof, rather than every level, loses more, as Section F of [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md) shows.

### Why the hidden hash cannot be an oracle

We might hope to avoid the heuristic by making $h$ an oracle in the next layer's relation too. But a verifier that never queries $h$ on the opening knows nothing about its value there, so the prover can pretend that the value is anything it likes.

**Proposition 2 (the hidden hash cannot be an oracle).** Let $h$ be a random function from $`\{0,1\}^N`$ to $`\{0,1\}^{256}`$, and let $(\mathcal{P}^h,\mathcal{V}^h)$ be an argument for the relation $h(m)=d$ that is complete for every $h$. Let $p$ bound the probability that $\mathcal{V}$ queries $m$ on an honest proof, for uniform $m$. Then some prover as efficient as $\mathcal{P}$ is accepted with probability at least $1-p$, while any extractor, with $t'$ queries made in total, outputs a witness with probability at most $(t'+1)/2^{256}$.

*Proof.* Draw uniform $m$ and $d$, let $h'$ equal $h$ except that $h'(m)=d$, and output $d$ and $\mathcal{P}^{h'}(d,m)$. The pair $(h',m)$ has the honest distribution, and $\mathcal{V}^h$ behaves as $\mathcal{V}^{h'}$ unless it queries $m$. The value $d$ is independent of $h$, so each fresh value of $h$ equals it with probability $2^{-256}$. ∎

This is a simple case of the barrier of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728), who show that the random-oracle model has no succinct arguments for general computations that query the oracle. The conditional lower bound of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) on the length of random-oracle arguments is no obstacle here. It concerns non-adaptive verifiers with sublinearly many queries, unlike ours, and up to its constant it comes to only a few hundred bits.

### The top hidden layer from collision resistance

A hidden layer takes all its challenges from $\rho$, and uses $h$ only to commit. So it should be enough for $h$ to be binding, and for the top hidden layer it is. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) prove a general result of this kind (their Theorem 1), for Fiat–Shamir over functional commitments, of which vector commitments are a special case. Here is a concrete bound for our layer.

With no log to read the word from, the extractor rewinds the attacker to the last challenge, draws new positions, and collects columns until it has $a'$ of them. Some may be inconsistent with the rest. But an attacker who often opens one digest in different ways gives us collisions of $h$, so we can expect at most $e'$ wrong columns, and correct them as errors in a code.

**Theorem 5 (one hidden layer from collision resistance).** Let layer $\ell=\Lambda-1$ use digests, as in Section E, and let $`\mathcal{A}_{\Lambda}`$ be uniform.

- Let $T$ be the time and $t$ the queries of the adversary $`\mathcal{A}_{\ell}`$ of Theorem 4 followed by $`V_{\ell}^{\rho,f}`$. The time includes sampling $\rho$ outside the key domain and keeping its table.
- Let $\bar{\delta}$ be the classical bound for the last layer, from Theorem 2, Theorem 7 or Corollary 1.
- Let $\mathrm{Adv}(T')$ bound the probability that a uniform algorithm, in time $T'$ and with access to the random key domain of $\rho$, outputs a statement $x$ and a collision of $h^f$ under the key $\mathsf{k}$ of $x$.
- Let $n_1$ be the number of vertices of the Merkle forest with its cap. For $i>1$, put $n_i=1$ if round $i$ is hashed and $n_i=0$ if it is clear.
- Fix $\theta\ge 2$, $B>2$, and integers $e'$ and $a'$ with $`n\ge a'\ge\max(a_0+1+e',\,k+2s_0+2e')`$.

Then a rewinding extractor outputs a witness of $`\mathcal{R}_{\ell}`$ whenever $`V_{\Lambda}`$ accepts, except with probability

```math
\bar{\delta}+\frac{t^2}{2^{257}}+t\varepsilon+\frac{\theta\,t\,\Gamma(a')}{2^{g_R}}+B\sqrt{2t\,\mathrm{Adv}(2T)\sum_in_i2^{-g_i}}+\Pr\Big[\mathrm{Bin}\Big(a',\frac{\theta}{(\theta-1)B}\Big)>e'\Big]+\exp(-a'/2).
```

Its expected time is at most $T(1+4a't2^{-g_R})$, plus the time to solve a linear system.

*Proof.* Fix the randomness of $`\mathcal{A}_{\ell}`$, and the values of $\rho$ on the key domain and on lower layers. All reruns share them. Append $`V_{\ell}^{\rho,f}`$, and sample the rest of $\rho$ lazily, treating layer $\ell$ as in Section E. Clashes now concern only $\mathsf{init}$, $\mathsf{chain}$ and $\mathsf{exp}$ queries, and have probability at most $t^2/2^{257}$. Call a run *good* if $`V_{\ell}`$ accepts without a clash. The first two terms of the bound cover the runs that $`V_{\Lambda}`$ accepts and that are not good.

*Forks.* A round-$`i`$ *fork* $\mathsf{s}$ is the run up to the answer of a fresh linked round-$`i`$ query that passes without a clash, before its stream is drawn. Let $t_i$ be the expected number of round-$`i`$ queries, so that $\sum t_i\le t$. There are at most $t_i2^{-g_i}$ such forks in expectation. A continuation of $\mathsf{s}$ is *useful* if the run is good and $`V_{\ell}`$ uses that query. Below, $`\sum_{\mathsf{s}}`$ ranges over a run's forks of one round, so that an event that implies usefulness has probability $`\mathbb{E}\sum_{\mathsf{s}}\Pr[\text{event}\mid\mathsf{s}]`$.

*Tables.* In place of the log, we take each digest to stand for whatever the adversary is likeliest to open it to. The *items* of round $i$ are the $n_i$ vertices under $\mu_i$. We define the *table* $`\Pi_{\mathsf{s}}`$ from the top down: $`\Pi_{\mathsf{s}}(v)`$ is the likeliest content of item $v$ among the useful continuations that open $v$ and agree with $`\Pi_{\mathsf{s}}`$ above $v$. Ties are broken by a fixed order, and the content is 0 if there is no such continuation. A good run *deviates* if an opened item of some round differs from the table of the fork used for that round.

*Deviations give collisions.* Let $`\mathsf{p}_v(\mathsf{s})`$ be the probability that a continuation is useful and that $v$ is its first deviating item, in a fixed top-down order. The probability of deviating in round $i$ is then $`\Delta_i=\mathbb{E}\sum_{\mathsf{s},v}\mathsf{p}_v(\mathsf{s})`$. For each $i$, a collision finder runs the adversary once, rewinds to the round-$`i`$ fork that was used, and runs it again.

Let $`\mathsf{q}_v\ge\mathsf{p}_v`$ be the probability of a useful continuation that opens $v$ and agrees with the table above it. Any one content other than the likeliest accounts for at most half of $`\mathsf{q}_v`$. So after a run that first deviates at $v$, the second run opens a different content, under the same digest and key, with probability at least $`\mathsf{p}_v/2`$. By Cauchy–Schwarz,

```math
\mathrm{Adv}(2T)\ge\frac{1}{2}\,\mathbb{E}\sum_{\mathsf{s},v}\mathsf{p}_v^2\ge\frac{\Delta_i^2}{2t_i2^{-g_i}n_i}.
```

By Cauchy–Schwarz again, over $i$, the sum $\Delta=\sum\Delta_i$ is at most the square root in the statement.

*Luck.* The ancestors of a fork are earlier forks of the same run. Their tables, clear messages and streams, with the fork's own message or table, give a prefix that is fixed before the new stream is drawn. So the probability that some fork of a round $`i<R`$ has its challenge in $`\mathcal{B}_i`$ is at most $t\varepsilon$. Exclude this event.

*Collecting columns.* The extractor reruns the adversary from the round-$`R`$ fork $\mathsf{s}$ that was used. From each useful continuation it stores one column at a new position, if there is one. It stops when it has stored $a'$ columns or seen $4a'$ useful continuations. Let $\mathsf{u}=\mathsf{u}(\mathsf{s})$ be the probability that a continuation is useful, and $\mathsf{d}=\mathsf{d}(\mathsf{s})$ the probability that it is useful and deviates in some round. The expected number of reruns is at most $`\mathbb{E}\sum_{\mathsf{s}}\mathsf{u}\cdot 4a'/\mathsf{u}`$, which gives the time.

The fork used has $`\mathsf{u}<\theta\,\Gamma(a')`$ with probability at most the fourth term, and $\mathsf{d}>\mathsf{u}/B$ with probability at most $`\mathbb{E}\sum_{\mathsf{s}}B\mathsf{d}\le B\Delta`$. Suppose that neither happens. A useful continuation then has no new position with probability at most $1/\theta\le 1/2$, so by Hoeffding's inequality we reach $a'$ columns except with probability $\exp(-a'/2)$. Each stored column comes from a deviating run with conditional probability at most $\theta/((\theta-1)B)$. So, outside the binomial term, at least $a'-e'>a_0$ columns come from runs that follow all the tables.

*Decoding.* In those runs, the verifier of the oracle proof accepts the transcript that the tables define. Their columns are therefore points of the tables' word at positions in $\mathrm{Pass}$, and $`\mathcal{B}_R`$ is empty. By Theorem 1 the outcome is regular and $`w^{*}`$ is a witness. It remains to recover the rational opening $(p,g)$ of $\mathcal{A}(c,z)$, which we do in the manner of Berlekamp and Welch.

The extractor finds a nonzero $(\check{p},\check{g})$ with $\deg\check{p}\le s_0+e'$, $`\deg\check{g}_i<s_0+e'+k`$ and $`\check{p}(x)v_i=\check{g}_i(x)`$ at the stored points. One solution is $(p,g)$ times the polynomial that vanishes at the positions stored from deviating runs. In any solution $\check{p}\ne 0$, since otherwise each $`\check{g}_i`$ has more roots than its degree. Also, $`\check{p}g_i+p\check{g}_i`$ has degree below $2s_0+e'+k\le a'-e'$ and at least $a'-e'$ roots. So $`\check{g}_i/\check{p}=g_i/p`$, and reducing these fractions and evaluating them at the $\zeta_j$ gives $`w^{*}`$. ∎

The bound is loose because of its square root. For the hidden layer of the test case of Section I, under a last layer with a 256-bit tree, take $\theta=16$, $B=4$, $a'=8{,}236$, $e'=2{,}745$ and $T\approx t$. [We compute](../../code/recursion/keccak-layer-tower/layer_checks.py) that the binomial term is $2^{-134}$, the fourth term is $t2^{-108}$, and $\sum n_i2^{-g_i}=2^{8.9}$. The rest depends on what we assume about collisions, and here are two illustrative hypotheses.

- With the birthday bound $\mathrm{Adv}(T)\le T^2/2^{256}$, which counts collisions in the digest and in the sponge's inner part, the error reaches $1/2$ at $t=2^{79.4}$. But the bound on the extractor's time passes $2^{127}$ at $t=2^{70.8}$, and extracting a proof of a 128-bit system more slowly than that says nothing. So we count 70 bits.
- With only $\mathrm{Adv}(T)\le T/2^{127}$, the error reaches $1/2$ at $t=2^{55}$.

For the top hidden layers that follow Section C in our prototypes with 132-bit rounds, [the same calculation](../../code/recursion/keccak-layer-tower/round_errors.py) guarantees 66 to 70 bits under the first hypothesis, and 55 to 56 under the second. It too takes $T\approx t$. If sampling $\rho$ and the last layer's extractor make $T=\mathsf{o}t$, the guarantee under either hypothesis falls by $\frac{1}{2}\log_2\mathsf{o}$ bits, or 3.5 bits for $\mathsf{o}=128$. Neither hypothesis covers attackers with advice, whose search for sponge collisions is studied by [Freitag, Ghoshal and Komargodski](https://eprint.iacr.org/2022/1009).

For the top hidden layer, then, the heuristic buys only tightness. Extending Theorem 5 to two nested hidden layers is an open problem.

### Diagonal attacks

Theorems 2, 5 and 7 hold for every circuit that obeys the generation rule, even one that contains $f$. But $\rho$ too must become a real hash in the end, and a *diagonal attack* exploits this with a relation that computes its own challenges. Here we have an argument rather than a theorem: the tower lacks the preconditions of two published attacks.

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) use a circuit, chosen by the prover or universal, that computes the commitment and the challenge hash on uncommitted wires. Our circuits have uncommitted wires too, so we take the countermeasure of their Section 5 and restrict the circuits. They are fixed, and we add a *rule on the challenge hash*: neither the circuits nor $\mathsf{gen}$ may evaluate the hash that instantiates $\rho$, apart from deriving the key. Above the base, moreover, each wire reads just one committed state, through at most 8 rounds forward or 4 backward. Whether these rules suffice is open. [Arnon and Yogev](https://eprint.iacr.org/2025/329) propose another countermeasure, based on a proof of work.

[Fenzi](https://eprint.iacr.org/2026/1838) uses a relation generated by a program that the prover supplies. Our $`\mathcal{R}_{\ell+1}`$ is generated too, but by a fixed map that reads only lower layers, and with Proposition 1(b) it no longer matters what the map reads.

The inner proof's recursive levels do evaluate the hash from which their challenges are derived, and all their gate outputs are committed. The tower leaves this unchanged. In a middle layer, Keccak appears both inside the circuit and as the layer's idealized hash. Taking $\Lambda=1$ over a BLAKE3 base circuit avoids this, and two of the towers in Section I are built that way. With that choice, no layer's circuit computes the hash that is idealized for that layer, except in the accumulation and the table rounds of Section K. Those two towers have proofs [848 and 813 bytes longer](../../code/recursion/keccak-layer-tower/summary.out) than the ones with $\Lambda=2$.

## G. Seeded hidden layers

A digest takes 256 bits because it must resist collisions, but a challenge can be expanded from about half as many. So a hidden layer sends less if it runs Fiat–Shamir with Keccak, sends only a short *seed* for each challenge, and lets the next layer prove that the seeds are right. For the hidden layer of the test case in Section I, with its grinding raised to 18 bits in each round but the last, [we compute](../../code/recursion/keccak-layer-tower/seeds.out) seeds of 117 to 142 bits for those rounds, at $\omega_0=256$ below. The last round takes a seed of 256 bits, as in the variant below. Leaving nonces aside, the layer then sends 230 bytes in place of 382.

This saving of about 0.15 kB per layer, or [0.12 and 0.25 kB](../../code/recursion/keccak-layer-tower/summary.out) in the two hidden layers of a prototype over $2^{25}$ bits, costs us Theorem 5. The challenges now take their randomness and their grinding from $f$, so a seeded layer rests on the heuristic alone, applied to Theorem 6 below.

**Construction.** The trees are as before, and one sponge replaces the digests.

1. The sponge first absorbs a *role block* that names $\ell$ and, unlike $\mathsf{k}$, ends in a 1 bit. It then absorbs a prefix-free encoding of $`(\mathsf{id},\mathsf{st}_{\ell})`$. The verifier computes this state outside the circuit.
2. Round $i$ absorbs $m_i$ (the cap, if $i=1$), zeros and a nonce, in a fixed number of blocks. The last byte is 0x9F, which is SHAKE's padding, so each output is a SHAKE128 output.
3. The first $g_i$ bits of the output must be zero, where $g_i$ is now an integer. The next $\sigma_i$ bits are the seed $d_i$.
4. The challenge is read from $\rho(\mathsf{smp},\ell,i,\alpha_i,d_i,\cdot)$. Here $`\alpha_i\in\{0,1\}^{\omega_0}`$, with $\omega_0\ge 0$, is any function of the clear data sent before $d_i$.

Now $`\mathsf{clear}_{\ell}`$ holds the seeds and the tails. The nonces are hidden and unconstrained, and the zero bits and the seeds are equations on the outputs $`\mathsf{out}_c`$. Further equations fix the absorbed tails to the clear ones, and fix the zeros and the last byte that each round absorbs. Lemma 9 and Theorem 2 hold unchanged.

A *variant* grinds the last round with $\rho$. Round $R$ then has no zero bits and $\sigma_R=256$. Its test for passing and its challenge come from the stream $\rho(\mathsf{last},\ell,d_R,\nu,j)$, with a clear nonce $\nu$: a test of $g_R$ bits from $j=0$, and the challenge from $j\ge 1$. This seed must be long, since many transcripts share a short seed, and one query to $\rho$ would test them all.

For the analysis we fix $\rho$ and let the adversary know all of it. Collisions of $\rho$ are then free, which is why the sponge absorbs the statement itself rather than its digest. All that we need from $\rho$ is that no bad set is reached by too many seeds, and Theorem 1 counted the bad sets for this purpose.

**Lemma 11 (sampler).** Put $`\bar{U}_i=2^{\sigma_i}\varepsilon_i`$, and let $`U_i\ge\bar{U}_i`$ satisfy

```math
U_i\ln(U_i/\bar{U}_i)-U_i+\bar{U}_i\ge(S_i+\omega_0+128)\ln 2.
```

For each layer, the following holds except with probability $`R\,2^{-128}`$ over $\rho$. For every $i$, every $\alpha_i$ and every set in the family of Theorem 1, fewer than $U_i$ seeds give a challenge in the set.

*Proof.* For a fixed set and $\alpha_i$, the count is dominated by a binomial of mean $`\bar{U}_i`$. By Chernoff's bound it reaches $U_i$ with probability at most $`\exp(U_i-\bar{U}_i)\,(\bar{U}_i/U_i)^{U_i}`$. Take a union bound. ∎

**Theorem 6 (seeded layer, opened, ideal permutation).** Fix any $\rho$ for which the conclusion of Lemma 11 holds, and let the adversary know it. For a uniform permutation $P$, the straight-line knowledge error of $`V_{\ell}^{\rho,P}`$ is at most

```math
t\max_iU_i2^{-\sigma_i-g_i}+2.01\,t^2/2^{256}.
```

In the variant, with the $\mathsf{last}$ domain of $\rho$ left as a random oracle, the term for $i=R$ is $2^{-g_R}\varepsilon_R$.

*Proof.* Exclude the event of Lemma 10. A *round-$`i`$ query* is a rooted query whose history parses as a role block, a statement and rounds $1,\ldots,i$, and this parse is unique. The query's ancestors were asked earlier, so the statement, all the messages, the earlier seeds, $\alpha_i$ and the earlier challenges are known before its answer.

Treat the cap's entries in the history of a round-1 query as its pointers, define clashes for tree queries as before, and define the word by descent at the time of the round-1 ancestor. Then $`\mathcal{B}_i`$ is fixed, and the answer has $g_i$ zeros followed by one of the fewer than $U_i$ bad seeds with probability at most $(1+2^{-1400})U_i2^{-\sigma_i-g_i}$. The verifier's transcript is one sponge evaluation, so we conclude as in Section E.

In the variant, treat $d_R$ as a pointer to the type of round-$`R`$ queries. Without a clash it names one history, and we draw the whole stream at the first $\mathsf{last}$ query with these $d_R$ and $\nu$. That query is lucky with probability at most $2^{-g_R}\varepsilon_R$. The count of targets is unchanged, and the constant 2.01 absorbs the factors $1+2^{-1400}$. ∎

Over a random $\rho$ the error gains the term $`R\,2^{-128}`$ of Lemma 11, whose conclusion cannot be checked for a concrete $\rho$. Some rounds do not need the lemma. Suppose that a challenge is one element of a field of at least $\sigma_i$ bits, and that its bad set lies among the roots of a nonzero polynomial of degree below $U_i$. Then the *raw seed*, embedded injectively in the field, can be the challenge.

Seeds also call for more care over diagonal attacks. The map $\mathsf{gen}$ must not evaluate $f$, or else the attack of Proposition 1(a) runs on $f$ alone once the batching challenge is a raw seed. A seeded layer with $f$ in its own circuit, as every layer $\ell\ge 1$ has, needs two more rules: no uncommitted path evaluates all of $f$, and rounds 1 and 2 do not use raw seeds. With the schedule of a middle layer, such a path spans at most 2 rounds forward or 1 backward. Under the second rule the batching challenge $\tau$ is an answer of $\rho$, which the rule on the challenge hash keeps out of the circuits and of $\mathsf{gen}$. So $f$ alone may give the seed, as it does for $w=0$, but does not give $\tau$. This too is an argument rather than a theorem.

## H. The nonce chain

The last layer's fields are smaller than the security level, and grinding makes up the difference: about 160 rounds are ground by 18 to 24 bits each. Their nonces add up. The verifier can search for the low bits of each nonce itself, but that trades bytes for time. The *nonce chain* brings these nonces down to about 1.6 bits each, plus one short state, with no search.

Grinding asks for a nonce whose hash starts with $g$ zeros. Any other target of $g$ bits is just as hard to hit, so the target may as well carry information. Let the first round aim at zero, and let each later round aim at *the previous round's nonce*. Each hash covers its own nonce and the messages so far, but not the earlier nonces. After three rounds, the prover sends only the third nonce. The verifier hashes it to recover the second, hashes that to recover the first, and checks that the first one's hash starts with zeros. This is the shape of [Neven](https://eprint.iacr.org/2008/063)'s sequential aggregate signatures, where checking one signature recovers the one before it.

Two things need repair. A nonce now has only $g$ bits, so there may be none that works, and the prover needs a counter with which to try again. There may also be several, and a cheater who has many valid nonces for one round has many targets for each hash of the next. So we pass along a longer *state*. Part of it is the target, and the rest goes into the hash's input, so that one query can rarely aim at two states.

**Construction.** We chain rounds $2,\ldots,R'+1$ of the last layer, where $`R'+1<R`$, and renumber them $i=1,\ldots,R'$. Their grinding is by integers $g_i\le g$, and the states have $b$ bits. The chain uses three further domains of $\rho$, called $\mathsf{T}$, $G$ and $G'$, which all name layer $\Lambda$. Reading any block of a long $G'$ answer counts as a query to it. Start from $`T_0=\mathrm{cv}_1`$ and the state $`\mathsf{s}_0=0^b`$. In round $i$ the prover takes four steps.

1. Hash the message, with a counter $`\mathsf{c}_i<64`$, to get $`T_i=\rho(\mathsf{T},i,T_{i-1},m_i,\mathsf{c}_i)`$.
2. Split the state as $`\mathsf{s}_{i-1}=(\mathsf{y},\mathsf{z})`$, where the target $\mathsf{z}$ has $g_i$ bits. Mask the rest as $\mathsf{y}'=\mathsf{y}+G(i,T_i,\mathsf{z})$.
3. Scan $`\nu\in\{0,1\}^{g_i}`$ until $G'(i,T_i,\mathsf{y}',\nu)$ starts with $\mathsf{z}$. If no $\nu$ works, increase $`\mathsf{c}_i`$ and return to step 1.
4. Use the rest of that answer as the stream for the challenge, and put $`\mathsf{s}_i=(\mathsf{y}',\nu)`$.

The proof contains the counters, in unary, and the final state $`\mathsf{s}_{R'}`$. The verifier first computes all the $T_i$. Then, for $i=R',\ldots,1$, it reads $\mathsf{z}$ and the challenge from $`G'(i,T_i,\mathsf{s}_i)`$, and unmasks $\mathsf{y}=\mathsf{y}'+G(i,T_i,\mathsf{z})$ to get the previous state. It requires that $`\mathsf{s}_0=0^b`$. The ordinary transcript then resumes, with a $\mathsf{chain}$ query that has $`T_{R'}`$ as its pointer and also contains $`\mathsf{s}_{R'}`$.

Since the challenges come out backward, the verifier must be able to decode every chained message without knowing any chained challenge. This holds for steps 2 to 5 of the layer protocol, but not for step 6 in the short format.

**Cost.** Because trials succeed independently, each with probability $2^{-g_i}$, a round uses $2^{g_i}$ of them on average, as ordinary grinding does. A scan fails with probability at most $\exp(-1)$, which bounds a counter's expected length by 1.59 bits and its chance of overflow by $\exp(-64)$. Over 160 rounds with $g=24$, the counters and the state of Theorem 7 average [43 bytes](../../code/recursion/keccak-layer-tower/seeds.out), compared with 360 to 480 bytes for sending the nonces themselves, at 18 to 24 bits each. In the test case of Section I, taken with a 256-bit tree, the verifier searches for 16 bits of each unchained nonce. Chaining there [shrinks the nonces](../../code/recursion/keccak-layer-tower/summary.out) from 169 bytes to 50, and the search from $2^{22.3}$ hashes to $2^{17.4}$.

The proof of soundness shows that no transcript has many valid states, at most $X$ below. With $b$ large enough, two of them rarely share the part that goes into the hash.

**Theorem 7 (nonce chain).** Let $X=64R'^2$. With the chain and 256-bit trees, Theorem 2 holds with error

```math
t\varepsilon\max(1,\,2^{2g-b-1}X^2)+t2^{-141}+1.5\,t^2/2^{256}.
```

For $R'\le 200$ and $b\ge 2g+42$, the maximum is 1.

With $g=24$, for example, a state of 90 bits is enough.

*Proof.* Treat $`T_{i-1}`$ in a $\mathsf{T}$ query, and $T_i$ in a $G$ or $G'$ query, as pointers. Like $\mathsf{exp}$ queries, $G$ and $G'$ queries do not clash themselves. Each of these queries gives a later one at most one target for a clash, so the bound on clashes stands. A $\mathsf{T}$ query is *linked* if its pointer is the answer to an earlier linked query of the round before.

When a fresh linked $\mathsf{T}$ query of round $i$ gets an answer $T$ that does not clash, no entry of the tables $G(i,T,\cdot)$ and $G'(i,T,\cdot)$ is defined yet, and we draw them whole. We say that $T$ is *formed*, and write $T^{-}$ for its parent. Its set of valid states is defined by induction from $`\mathcal{S}(T_0)=\{0^b\}`$. Let $\mathcal{Z}(T,\mathsf{y}')$ be the set of $\mathsf{z}$ with $(\mathsf{y}'+G(i,T,\mathsf{z}),\mathsf{z})\in\mathcal{S}(T^{-})$, which are the values that a query with $\mathsf{y}'$ can aim at. Then $\mathcal{S}(T)$ is the set of $(\mathsf{y}',\nu)$ whose $G'$ answer starts with a member of $\mathcal{Z}(T,\mathsf{y}')$.

The verifier's backward step is a function, so a member of $\mathcal{S}(T)$ has just one sequence of earlier challenges. In an accepted run without a clash, every $T_i$ is formed, and $`\mathsf{s}_i\in\mathcal{S}(T_i)`$ by induction from $`\mathsf{s}_0`$.

*Size.* Put $x=|\mathcal{S}(T^{-})|$. Given the $G$ table of $T$ and everything drawn before $T$, the size $|\mathcal{S}(T)|$ is a sum of independent bits, with mean $`\sum_{\mathsf{y}'}|\mathcal{Z}(T,\mathsf{y}')|=x`$. By Chernoff's bound, a sum of independent bits with mean at most $x'$ reaches $x''\ge x'$ with probability at most $\exp(-(x''-x')^2/(x''+x'))$. Take $x'=(8i-4)^2$ and $x''=(8i+4)^2$. The exponent is $(128i)^2/(128i^2+32)\ge 98$, and $`\exp(-98)<2^{-141}`$. So outside probability $t2^{-141}$, every formed $T$ of round $i$ has $|\mathcal{S}(T)|\le(8i+4)^2$, by induction from $|\mathcal{S}(T_0)|=1$. The parent $T^{-}$ belongs to a round $i\le R'-1$, and so $|\mathcal{S}(T^{-})|\le X$.

*Luck in round $i$.* Take a $G'$ query at a formed $T$ with $|\mathcal{S}(T^{-})|\le X$. Call it lucky if its answer starts with some $\mathsf{z}\in\mathcal{Z}(T,\mathsf{y}')$, and its challenge lies in the bad set of the prefix that $T$, $\mathsf{y}'$ and $\mathsf{z}$ determine. Condition on the adversary's view, on all tables of earlier rounds, and on the $G$ tables of round $i$ drawn so far. A fresh $G'$ entry is independent of these, so it is lucky with probability at most $`|\mathcal{Z}(T,\mathsf{y}')|\,\varepsilon`$.

This exceeds $\varepsilon$ only where two valid states share $\mathsf{y}'$. At most $2^g$ queries share $(T,\mathsf{y}')$, and $`\sum_{\mathsf{y}'}\max(|\mathcal{Z}(T,\mathsf{y}')|-1,0)`$ is at most the number of pairs in $\mathcal{S}(T^{-})$ that give the same $\mathsf{y}'$. A pair with equal $\mathsf{z}$ never does, and any other pair does with probability at most $2^{g-b}$. With $N_i$ queries to $G'$ and $`N'_i`$ to $\mathsf{T}$ in round $i$, a lucky query therefore occurs with probability at most $`\varepsilon\,\mathbb{E}[N_i+2^{2g-b-1}X^2N'_i]`$. This holds in whatever order the adversary visits the rounds.

*Other rounds.* The round that yields $T_0$ is as in Section E. For the rounds after the chain, condition on all tables drawn so far. A query with $`\mathsf{s}\in\mathcal{S}(T_{R'})`$ then has one prefix. The counts of queries sum to at most $t$. The verifier queries $G'$ at every $`\mathsf{s}_i`$, so an accepted run with no clash, small sets and no lucky query avoids all the $`\mathcal{B}_i`$. Finally, $`X^2<2^{43}`$ for $R'\le 200$. ∎

The sizes need not be powers of two. Let $2^b$ be the number of states, and $2^{g_i}$ the number of values of $\mathsf{z}$ and of $\nu$. The proof uses only that in each round the states are in bijection with pairs $(\mathsf{y},\mathsf{z})$, that $\mathsf{y}$ ranges over a group on which $G$ is uniform, and that an answer of $G'$ aims at no more than one $\mathsf{z}$, and at each with probability at most $2^{-g_i}$, independently of its stream. The verifier rejects an answer that aims at none. Our prototypes use sets of $9\cdot 2^j$ values, and a state with one digit modulo 9.

We have no proof for the chain together with a sorted tree, or against quantum queries. The rounds of a hidden layer must not be chained, because Theorem 5 relies on the order of the queries.

## I. Parameters and numbers

The sizes and times of towers come from [prototypes](../../code/recursion/keccak-layer-tower/README.md), and Section J says how their encodings differ from the text. [The times](../../code/recursion/keccak-layer-tower/summary.out) are on a Xeon Platinum 8375C, with the prover on three cores and the verifier on one. A prototype with 132-bit rounds is sized so that $2^{-g_i}\varepsilon_i\le\frac{15}{16}2^{-132}$ in every round of its layers, and likewise for 128-bit rounds. In a seeded layer the left side is the round's term in Theorem 6. [A script](../../code/recursion/keccak-layer-tower/certify.py) checks this on the parameter files. In the tables below, grinding supplies up to 30 of the 132 bits, or up to 32 of the 128.

### The aggregate prototypes

Using [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), we merge full transactions of [the registry design](../systems/registry-specification.md) into an inner proof with a fixed shape and a size of 67.3 kB. Merging 128 transactions needs [15 core-seconds](../../code/recursion/keccak-layer-tower/base-layer/wrap.out). The times below do not include this step.

The base circuit [checks this proof](../../code/recursion/keccak-layer-tower/base-layer/size.out) with 1,282 BLAKE3 calls and a witness of $2^{24}$ bits. Besides binary gates, it has gates for products in $`\mathbb{F}_{2^{192}}`$. The inner proof comes with an *accumulator*, a deferred claim about its circuits that would take 1,248 bytes to send. Six table rounds inside the circuit replace it with 87 bytes. Section K defines and analyzes this layer, whose commitment uses the deep pin.

The four towers below are sized for 132-bit rounds, and use subsets, 256-bit trees, the nonce chain, and digests rather than seeds. For the layers that follow Section C, [a script](../../code/recursion/keccak-layer-tower/round_errors.py) lists the commitment parameters and computes the errors of the first and last rounds. In the table, each mean is over five aggregates of 2 or 3 transactions. The next column is one run on 128 transactions, and is about the same because the inner proof's shape is fixed.

| Layers above the base | $\Lambda$ | Mean bytes | Bytes for 128 transactions | Prover, core-seconds | Verifier, seconds |
| --- | --- | --- | --- | --- | --- |
| As in Section C | 1 | 15,658 | 15,706 | 19 | 0.20 |
| As in Section C | 2 | 14,810 | 14,939 | 13 | 0.34 |
| Deep pin | 1 | 14,661 | 14,693 | 12 | 0.20 |
| Deep pin | 2 | 13,848 | 13,902 | 15 | 0.36 |

Under Assumption 1 (Section K), and up to encodings, Theorem 7 covers the last layer of each tower, and Theorems 3 and 5 cover the middle layer where there is one. Proposition 4 carries them over to the deep pin. Only the base layer's transcript absorbs a digest of its equations, and none absorbs the key, so these prototypes rely on the generation rule rather than on Proposition 1(b).

A proof has [179 to 198 rounds](../../code/recursion/keccak-layer-tower/runs/rounds.out), which the prover must grind one after another. Prover and verifier together need about 0.7 GB of memory.

The virtual trace nearly halves the proof. If the tower with one hidden layer and the deep pin commits to every Keccak round, and goes without the nonce chain, it grows from 14.7 to 26.9 kB.

### Against the ordinary wrap

The ordinary wrap of the same inner proof has 52,220 bytes, takes 2.3 core-seconds to prove, and verifies in 0.06 s. So the four towers save 37 to 38 kB per block and add 0.14 to 0.30 s of verification on one core. [We compute](../../code/recursion/keccak-layer-tower/composition.py) that relaying and syncing are then slower on links above 1.0 to 2.1 Mbit per second. With a block every 75 s, a validator saves 15 to 16 GB per year, and pays 16 to 35 core-hours for it.

A slow verifier also invites junk, since a valid proof with one flipped bit takes almost a full verification to reject. A design that uses the tower should therefore bind the proof's bytes in the block header, check the header first, and relay the proof only inside a mined block. Sending junk then costs as much as mining a block, at the least work that a node accepts in a header before it verifies.

A slow prover may be overtaken. If proving takes 15 s, a new block arrives meanwhile with probability 18%, against 3% for 2 s. That block may contain some of the same transactions. We can *cut* those out of the aggregate, leaving their digests, and the proof stays valid. That costs [36 bytes per dropped transaction](../../code/recursion/keccak-layer-tower/base-layer/size.out). Any further merging, though, must start from the inner proof or the ordinary wrap.

### Against our other short proofs

The ordinary wrap can itself be shortened if the proofs below it, down to the wallets', change as well. [Pinning the last level](pinned-folding-level.md) brings it from 52.2 kB down to 42.5 kB, or to 38.4 kB in a variant that asks more of the heuristic, with 132-bit rounds and about the same proving time. Against those two, the towers save 27 to 29 kB and 23 to 25 kB.

Our [terminals](../short-proofs/recursive-backend-block-proof.md) also hide layers under SHAKE128, over the proofs of other designs. [For the recursive design](../short-proofs/short-hash-proofs.md#3-shorter-block-proofs-for-the-recursive-design), on the same processor and with 132-bit rounds, one hidden layer gives 17.0 kB. Two give 14.6 kB, with a short hashed argument in place of the accumulator. They verify in 31 and 51 ms, against 9 ms for the 59.8 kB proof that they replace.

### Where the bytes go

With arity 2 and the short format, the last layer takes

```math
qrL+\eta L(N_0-q)+L(2k-1-q-D)+s\sum_d\big(\lceil\log_2s\rceil+2f_d+n'_d\big)+\kappa(\lceil\log_2\kappa\rceil+1)
```

bits, plus paths, positions and nonces. The terms are the columns, $z$, $z'$, the descent of the circuit, and step 5. Depth $d$ has $f_d$ folds and a tail of $`n'_d\le 5`$ elements. In a hidden layer, hashing $\mathsf{B}$ bytes, tag included, costs $\lfloor\mathsf{B}/168\rfloor+1$ Keccak calls.

We can now follow the test case from the top of this page. It proves knowledge of a 33,856-byte BLAKE2s preimage, written as binary R1CS, with one hidden layer, 128-bit rounds and no nonce chain. Its last layer has a sorted tree, with digests of 216 to 232 bits rather than 256. The proof that we take apart has 13,093 bytes, and is the shortest of [five runs](../../code/recursion/keccak-layer-tower/runs/test-sorted.out) with mean 13,264.

| Layer | $W$ | $J$ | $s$ | $L,D$ | $k,e,s_0,r$ | $n$ | $q$ | $\log_2\varepsilon_R$ | $g_R$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Hidden | 8,396,288 | 1 | 120 | 24, 5 | 800, 260, 461, 440 | $6\cdot 5^9+2\cdot 5^8$ | 8 | −98.5 | 29.6 |
| Last | 694,400 | 8 | 106 | 25, 5 | 175, 78, 154, 159 | $2^{25}$ | 6 | −96.2 | 31.9 |

Both layers have $\eta=2$ and $g_1=15$. Before grinding, their first rounds have errors $2^{-172.8}$ and $2^{-114.3}$, the latter for the $2n$ points that the sorted tree allows. The hidden layer uses strata. It pays a digest for each round and little for long messages, so its arities are high: 12 and 10 in the Frobenius rounds, and 12, 12, 17 and 17 in the folds. It sends 11 digests, a tail of 2 elements and 3 bytes of nonces, or 385 bytes in all.

The next table sets what that layer keeps back beside what the last layer sends in its place. [A script](../../code/recursion/keccak-layer-tower/layer_checks.py) computes the errors and the items of fixed length.

| Item | Hidden layer, bytes kept back | Keccak calls to hash them | Last layer, bytes sent |
| --- | --- | --- | --- |
| Columns | 10,560 | 64 | 2,981 |
| Rows $z$ and $z'$ | 11,151 | 67 | 2,594 |
| Merkle paths, with the hidden layer's cap | 11,456 | 72 | 3,274 |
| Algebraic rounds | 2,235 | 14 | 3,676 |
| Nonces and positions | | | 183 |
| Total | 35,402 | 217 | 12,708 |

The commitment, in the first three rows, costs the last layer about 9 kB. Its eight depths take 3.6 kB of the algebraic rounds, about two thirds of it in folds.

### What each device saves

The table gives [mean sizes](../../code/recursion/keccak-layer-tower/summary.out) with and without one device, and the result that covers it.

| Device | Tower | Bytes without | Bytes with | Covered by |
| --- | --- | --- | --- | --- |
| Nonce chain | Test case, 256-bit tree | 13,930 | 13,759 | Theorem 7 |
| Sorted tree | Test case | 13,930 | 13,264 | Corollary 1 for another transcript format, not for this tower's (Section J) |
| Twelve rounds of Keccak | Test case, sorted tree | 13,264 | 11,413 | The same, with TurboSHAKE's permutation (Section D) assumed in place of SHAKE's |
| Seeds | $2^{25}$ bits, 128-bit rounds | 14,133 | 13,666 | Theorem 6, through the heuristic alone |
| Seeds, and 37 core-seconds in place of 15 | Last aggregate tower | 13,848 | 12,933 | The same, by Proposition 4 and under Assumption 1 |

### Larger witnesses

To see how the size depends on the base layer's witness, of $W_0$ bits, we built towers over BLAKE2s preimages of 34 to 383 kB. In the table every layer follows Section C, with 132-bit rounds, digests, subsets, 256-bit trees and, in the last layer, the nonce chain. The means are over five runs, and grinding takes about $2^{30.6}$ hashes in all. [A script](../../code/recursion/keccak-layer-tower/round_errors.py) lists each layer's commitment parameters.

| $\log_2W_0$ | $\Lambda$ | Keccak calls for each hidden layer | Mean bytes | Prover, core-seconds | Verifier, seconds |
| --- | --- | --- | --- | --- | --- |
| 23 | 1 | 217 | 14,146 | 38 to 53 | 0.22 |
| 24 | 2 | 307, 181 | 14,210 | 43 to 52 | 0.53 |
| 25 | 2 | 406, 204 | 14,538 | 43 to 68 | 0.86 |
| 26.5 | 2 | 612, 232 | 15,094 | 71 to 98 | 1.95 |

From the first row to the last, the witness grows elevenfold, at the price of a second hidden layer and less than 1 kB. The verifier still runs every layer, so its time grows nearly in proportion to the witness.

The last two rows are the range that an aggregate would need if its base layer were simply the protocol of Section C, checking the inner proof bit by bit. Adding 1.2 kB for the accumulator, we estimate that such a tower would take 15.7 to 16.3 kB.

We can also hide nothing. For $\Lambda=0$, Theorem 2 extracts, in the random-oracle model, an inner proof that passes the circuit's checks. The heuristic is then needed only for the calls that accumulate its deferred claims, and for the inner proof's own recursion. [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md) sizes this case, with its own algebraic rounds, for 128-bit rounds and a budget of $2^{32}$ hashes, which allows 28.8 bits of grinding. It gives 27.7, 51.7 and about 85 kB at $2^{23}$, $2^{25}$ and $2^{26.5}$ bits, against 14.1, 14.5 and 15.1 kB here, where the rounds have 132 bits but the prover grinds more.

Proposition 1 of that page shows what a layer must overcome: every byte that it checks has a price in witness bits. With BLAKE3 and one witness bit per gate, the price is 163 bits. The virtual trace pays $12{,}800/168\approx 76$ in a middle layer and $3{,}200/168\approx 19$ in the last, and by Lemma 6 there is nothing else to pay for, since the challenges and all the field arithmetic stay outside the circuit. That is how the witness in the third row falls from $2^{25}$ bits to $2^{22.3}$, and then to $2^{19.3}$.

## J. Lean, prototypes and related work

### What Lean checks

Lean checks the algebra of a layer, the Keccak circuit and the core of the nonce chain. The last two are in [this page's folder](../../lean/recursion/keccak-layer-tower), and the algebra is in [the folder for Ligero with polynomial challenges](../../lean/short-proofs/ligero-polynomial-challenges).

- **The commitment.** Lean has Fact 1 (`bad_challenge_le`), Lemma 5 with the check for poles (`RationalOpening.core`, `RationalOpening.rbr`), and the bound for strata (`StratifiedQueries.unequal`).
- **The algebraic rounds.** For single rounds of any arity it has the errors of Lemmas 2 to 4 (`auto_halving_sound_indep`, `halving_sound_arity`, `halving_final_merge` and `rerandomise`). For whole circuits at arity 2 it has soundness and completeness (`AndLayerRounds.gkr_sound`, `gkr_complete`).
- **A whole layer.** The theorem `rot_gkr_sr` bounds the knowledge error by $t\varepsilon$, against a prover who makes $t$ moves and may resume from any transcript that it has reached. It treats the oracle proof, in which the word is sent whole and nothing is hashed, and takes any extractor that meets the definition of the outcome, without its running time. Its protocol is a variant of Section C, with rounds of arity 2, unpacked batching, any complete descent for step 5 whose rounds err with probability at most $1/|K|$ before grinding (`Desc.step` builds one with traces), separate rounds for poles, and whole numbers of grinding bits. In [the deep pin's folder](../../lean/short-proofs/deep-pin), `dp_gkr_sr` does the same for a variant with the deep pin, with its round errors left as hypotheses.
- **The Keccak circuit.** Lean has Lemma 7 with 2 and 2 operands (`split22`), and Lemma 8 for schedules that repeat the pair $(\beta,\varphi)=(\lfloor J/2\rfloor,J)$, the last states cut short if need be (`layer_circuit`, `call_system`). The theorem `keccak24_system` is the case of two committed states and depth 8, for the permutation of FIPS 202.
- **A last layer.** The theorem `last_layer` joins the two, for 181 calls and the commitment parameters in the table of Section C. With challenge fields of 108 bits and up to 29 bits of grinding, the oracle proof is complete, and its knowledge error is at most $t2^{-132}$.
- **The nonce chain.** The theorems `chain_sound` and `chain_sound_short` have the size and luck steps of Theorem 7 for the chained rounds, with its constants. Their oracles are indexed by abstract names in place of the digests $T_i$, and the verifier's queries count among the $t$.

The other results are proved on paper, including Theorems 2 to 6 and the lemmas and propositions of Section K.

### How the prototypes differ

All the prototypes take SHA-256 for $\rho$, which none of their circuits computes. In a layer with digests, a message of at most 256 bits is clear. The last layer uses the short format, sends its positions in place of its roots, and leaves the low bits of the unchained nonces for the verifier to find. Section E allows these encodings. The following changes leave the bounds as they are.

- A round's test for passing reads 64 bits of the answer, and passes with probability at most $2^{-g_i}$.
- A fold's claim is divided by $\vartheta^{a-1}$, and a challenge of zero counts as a failed node bound, which only removes accepting runs.
- The polynomial $z'$ is written as its values at the $\zeta_j$ and its quotient by the product of their minimal polynomials, as $`h_{\star}`$ is in Proposition 4(d). This is a linear change of coordinates.
- The equations $0=0$ are left out. The others take their weights from the stream in order, so the batched claim is the one that padding at the end would give, and the errors and sizes are computed with an upper bound on $M$.
- The nonce chain's state has a digit of radix 9, so its $g_i$ are not integers. Its counters stay below 64, and $b\ge 2g+42$.
- Seeded layers use the variant of Section G. Their $\alpha_i$ is a digest of the statement, so $\omega_0=256$. Rounds 1 and 2 of a layer above the base do not use raw seeds.

SHA-256 iterates a compression function, so we let it stand for $\rho$ only where no padded input extends another. With 256-bit trees and a fixed $\mathsf{id}$, the first bytes of an input fix its number of blocks, so none does. Model the compression function as a random function, and let $t$ count its calls. The argument of Lemma 10, with the chaining value as the inner part, shows that outside an event of probability $t(t+1)/2^{257}$ each input's last call has one history and a fresh answer, which serves as the value of $\rho$. This raises the 1.5 of Theorems 2 and 7 to 2, and adds that probability to the bound of Theorem 5. Theorem 3 keeps its 2.01, since the calls to the two primitives share $t$. So does Theorem 6, for an adversary that learns $\rho$ only through these calls. In the table of Section F, [the entries](../../code/recursion/keccak-layer-tower/composition.out) for $\Lambda=0$ fall from 126.5 to 126.3 and from 127.2 to 127.0, and the others by less than 0.1.

A sorted tree uses SHA-512 to hash its leaves but retains the transcript of Section E. Corollary 1 therefore does not apply to towers built with a sorted tree, including the test case. The inner proof is produced by the merge circuits of [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md). That system's tweaks and its table of circuits differ from those given in the specification of the registry design.

### More related work

Orion, by [Xie, Zhang and Song](https://eprint.iacr.org/2022/1010), also shortens a proof by proving its column openings in a second one. [Den Hollander and Slamanig](https://eprint.iacr.org/2024/1164) repair that composition and prove it secure. Short hash-based proofs for small witnesses, which a last layer needs, are the subject of SmallWood, by [Feneuil and Rivain](https://eprint.iacr.org/2025/1085).

Our ideal-model arguments have several close relatives. [Chiesa and Orrù](https://eprint.iacr.org/2025/536) analyze Fiat–Shamir from a duplex sponge in overwrite mode, [Coratger, Khovratovich, Mennink and Wagner](https://eprint.iacr.org/2026/089) extract from Merkle trees built on a permutation, and [Herold et al.](https://eprint.iacr.org/2026/016) analyze grinding. Lemma 11 reduces a verifier's randomness by sampling, as [Arnon, Bhangale, Chiesa and Yogev](https://eprint.iacr.org/2022/790) do for oracle proofs in general.

The step of Theorem 5 that compares two runs is the classic forking argument, which [Rotem and Segev](https://eprint.iacr.org/2021/971) extend to higher moments. [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) study what rewinding costs in succinct arguments. The nonce chain has the shape of a sequential aggregate signature, and [Meneghetti and Signorini](https://eprint.iacr.org/2023/784) build those from signatures that may have to retry, as our rounds do.

## K. Appendix: the deep pin in the tower, and the base layer

The base layer of the aggregate prototypes departs from Section C in two ways. It tests its word with the deep pin, as the upper layers may too. And its circuit is not a layered relation. To check the inner proof it makes 1,282 BLAKE3 calls and about ten thousand products in a 192-bit field, and we prove those products directly, without writing them as AND gates.

The tower can accommodate both changes, because it asks little of a layer: small bad sets, and a decision that is linear over bits. We prove these for any *deep layer*, meaning one that uses the deep pin, and then build the base layer as one.

### What we take from the deep pin

As in Section C, the witness is packed into $r$ rows of degree below $k$, here called $f_1,\ldots,f_r$. A cheater's word may lie near a great many *candidates* for these rows, each a fraction $g/p$, which we write as $\pi=(p,g)$. A fraction *fits* a point $(x,v)$ if $p(x)v=g(x)$, and otherwise *misses* it.

[The deep pin](../short-proofs/deep-pin.md) makes the prover choose among the candidates. The verifier draws a point $\xi$ and coefficients $\varphi_i$ from a very large extension of $F$, and the prover answers with the *pin* $y_0=\sum_i\varphi_if_i(\xi)$. Unless that challenge is bad, at most one of the *heavy* candidates, those with a real prospect of passing, survives this answer. We call it $`\pi^{*}`$.

The algebraic rounds then leave an inner product with the packed witness, and a *block fold* turns it into a second evaluation $y'$ of the rows, with coefficients $\psi$. The two evaluations are tested together. Each defines a quotient that the verifier can compute from any point $(x,v)$. The pin's is $(\langle\varphi,v\rangle+y_0)/(x+\xi)$, and the other has the same form. The verifier projects the pair to $F$ by random linear maps $\gamma$. The prover's *response* $z$, a tuple of polynomials, must *agree* with the projections at the opened columns.

From here on $\xi$, $\varphi$ and $\gamma$ have these meanings. We also take the following symbols from that page.

| Symbols | Meaning |
| --- | --- |
| $k_1$, $k_2$ | A row has $k_2$ pieces of $k_1$ coefficients, where $k=k_1k_2\ge 2$ and $D$ divides $k_1$. Each piece is read at $k_1/D$ points $\zeta_j\in K$. |
| $\Omega$, $\Omega(\pi)$ | The array over $K$ that packs $w$, padded with unread bits to $rkL\ge W$ bits; the array that a fraction stands for. |
| $K_0$, $K'$ | The extensions of $F$ for the pin and the block fold, of degrees $`t_{\star}\ge 2`$ (there $t$) and $D'\ge 2$. |
| $\eta$ | The number of projections, so that $\gamma$ is given by $`\eta(t_{\star}+D'k_2)`$ elements of $F$. |
| $\mathrm{qu}$, $\mathrm{top}$ | The pair of quotients at a point; the last of the $k_2$ coordinates of $y'$ over $K'$. |
| $`a_{\star}`$, $t_0$ | The thresholds for agreement (there $a$) and for rank, with $`1\le t_0\le t_{\star}`$ and $`k-1+t_0\le a_{\star}\le n`$. |
| $s_0$ | The bound on the *norm* of a heavy candidate: $\deg p\le s_0$ and $`\deg g_i<s_0+k`$. |
| $`\mathcal{B}_{\mathrm{pin}}`$, $`\mathcal{B}_{\mathrm{proj}}`$, $`\varepsilon_{\mathrm{pin}}`$, $`\varepsilon_{\mathrm{proj}}`$ | The bad sets for $(\xi,\varphi)$ and for $\gamma$, and their errors for uniform $\varphi$. Like $s_0$, they depend on two real thresholds, which we fix. |

Our proofs use Theorem 1, Lemma 2 and Lemma 4 of that page, with their terms, and call them the *pin theorem*, the *rank lemma* and the *fold lemma*. Results cited by number are those of this page. The pin theorem says that if both bad sets are avoided and a response agrees at $`a_{\star}`$ positions, then $`\pi^{*}`$ exists, satisfies the second evaluation, and can be computed from those positions. The extractor needs the response to find them. So we read Definition 1 with a *late* extractor, which is given $(\mathsf{st},m_1,\chi_1,\ldots,m_R)$.

### A deep layer

Between the pin and the packing of the witness, we can run any rounds that reduce the relation to one linear claim and that, like those of Section B, are cheap to hide. We call them a front end, and we call a prefix of their transcript live when what it leaves to be proved is true.

Precisely, take any relation on $`w\in\mathbb{F}_2^W`$. A *front end* for it is a public-coin protocol with uniform challenges. It starts with a challenge, goes on with rounds whose messages have fixed lengths, and ends in a claim $(A,v)$ at depth 0 over $K$. Some of its messages are designated as tails. It has errors $\varepsilon_i$ and sizes $S_i$ if every $w$ defines a predicate *live*, on the bare statement and on the prefixes that end in a challenge, with these properties.

- (F1) The statement is live exactly when $w$ is a witness, and the whole transcript is live exactly when $(A,v)$ is true of $w$.
- (F2) If the statement or a prefix is not live, then whatever the next message is, the challenges that give a live prefix lie in a set of density at most $\varepsilon_i$. That set belongs to a family of at most $2^{S_i}$ sets, which depends on the parameters only. (No message follows the bare statement.)
- (F3) If the statement or a prefix is live, the honest message for $w$ is efficiently computable, and gives a live prefix at every challenge.
- (F4) From the statement, the challenges and the tails, one can efficiently compute $A$, and an $`\mathbb{F}_2`$-affine map that gives $v$ from the bits of the other messages.

We already have one front end. For a layered relation, take the challenge $\tau$ followed by steps 3 and 4 of Section C, and let live mean that the current claim is true. The four properties follow from Lemmas 1 to 4, as in the proofs of Theorem 1 and Lemma 6. The first round has $\varepsilon_i=2^{-s}$ and $S_i=M$, and the others are as in Theorem 1.

The *deep layer protocol* puts the deep pin around a front end.

1. **Commit.** The message is the word $S$, honestly the point $`(x,(f_i(x))_i)`$ for each position. The challenge is $(\xi,\varphi)$, uniform in $K_0^{r+1}$.
2. **Pin.** The message is $y_0$. The challenge is the first one of the front end.
3. **Reduce.** Run the other rounds of the front end.
4. **Pack the witness.** Run step 5 of Section C without the additions to its last round, which served to catch poles. It ends in a claim $\langle B,\Omega\rangle=y$.
5. **Open.** Run steps 6 to 8 of the deep pin. The block fold's polynomial $`h_{\star}`$ (there $h$) gets the challenge $\zeta\in K'$, which with $B$ fixes $\psi$. The value $y'$, sent as its $k_2$ coordinates in $K'$, gets the challenge $\gamma$. The response $z$ gets $q$ positions, drawn as in step 6 of Section C.

A challenge is *admissible* unless it has $\xi\in F$, or $\zeta$ of degree below $D'$. The verifier reads one point of $S$ at each drawn position. It accepts if all challenges are admissible, $`\sum_jh_{\star}(\zeta_j)=y`$, $`\mathrm{top}(y')=h_{\star}(\zeta)`$, and $z$ agrees at those points. Let $\mathrm{Pass}$ be the set of positions of the points of $S$ at which $z$ agrees.

The next proposition does for a deep layer what Theorem 1 and Lemma 6 did in Section C. Its condition $`s_0<D`$ rules out poles, and its bound $n'$ leaves room for the larger word that a sorted tree allows.

**Proposition 3 (deep layer).** Let $|S|\le n'$ with $n'\ge n$. Evaluate $`\varepsilon_{\mathrm{pin}}`$, $`\varepsilon_{\mathrm{proj}}`$ and $s_0$ at $n'$ points, and let $`s_0<D`$.

- (a) The honest prover is accepted whenever all challenges are admissible.
- (b) The protocol satisfies Definition 1 with a late extractor and the errors below. For words with one point per position, the sets $`\mathcal{B}_i`$ lie in families as in Theorem 1, with the sizes below.
- (c) The set $`\mathcal{B}_R`$ is empty when $`|\mathrm{Pass}|\ge a_{\star}`$. On an accepted transcript that avoids all the $`\mathcal{B}_i`$, the fraction $`\pi^{*}`$ exists and has norm at most $s_0$, and the first $W$ bits $`w^{*}`$ of $`\Omega(\pi^{*})`$ are a witness. If the word has one point per position, $`\pi^{*}`$ then fits all but at most $t_0-1$ of the points in $\mathrm{Pass}$.
- (d) Fix the statement, admissible challenges and the tails. The decision is a system of $q\eta L+\kappa+D'L$ affine equations over $`\mathbb{F}_2`$ in the bits of the other messages and of the $q$ columns, and the verifier can compute the system without them.

| Round | $\varepsilon_i$ | $S_i$ |
| --- | --- | --- |
| 1 | $`\varepsilon_{\mathrm{pin}}`$ | $nrL$ |
| Steps 2 and 3 | those of the front end | those of the front end |
| Step 4, arity $a$ | $2^{-\kappa}$ | $a\kappa$ |
| $R-2$, for $\zeta$ | $(2k_1-2+s_0)/\vert K'\vert$ | $(2k_1-1+s_0)L$ |
| $R-1$, for $\gamma$ | $`\varepsilon_{\mathrm{proj}}`$ | $`(nr+(r+2)t_{\star}+D'+(r+1)D'k_2)L`$ |
| $R$ | $`\Gamma(a_{\star}-1)`$ | $`\log_2\binom{n}{a_{\star}-1}`$ |

*Proof.* (a) By (F1), (F3) and Lemma 2, the claim $\langle B,\Omega\rangle=y$ is true. The fold lemma for the honest rows gives both checks on $`h_{\star}`$. Both quotients are polynomials, so $z$ agrees at every point.

For (b) and (c), we first name the bad sets. Any that we do not name are empty. If the challenges are admissible and $`|\mathrm{Pass}|<a_{\star}`$, let $`\mathcal{B}_R`$ be the set of challenges inside $\mathrm{Pass}$, which has density at most $`\Gamma(a_{\star}-1)`$. If $`|S|<a_{\star}`$, no accepted transcript avoids this set, and we are done.

Otherwise apply the pin theorem to $S$. Its two errors and $s_0$ are non-decreasing in the number of points, term by term, so their values at $n'$ serve. Put $`\mathcal{B}_1=\mathcal{B}_{\mathrm{pin}}`$, and suppose that $\chi_1$ avoids it. If $\zeta$ is admissible, put $`\mathcal{B}_{R-1}=\mathcal{B}_{\mathrm{proj}}`$.

The remaining sets are needed only if a heavy candidate survives $y_0$. Then $`\pi^{*}`$ and $`w^{*}`$ are fixed before $\chi_2$. The fold lemma measures the error in $`h_{\star}`$ by a polynomial $\Psi$, and if $\Psi\ne 0$ we let $`\mathcal{B}_{R-2}`$ be its set of roots in $K'$. In step 4, let live mean that the state's claim is true of the bits of $`\Omega(\pi^{*})`$. Unread bits have coefficient zero, so by Lemma 2(1) and (F1) this continues the front end's predicate for $`w^{*}`$. For $2\le i\le R-3$, if the previous prefix (for $i=2$, the statement) is not live, let $`\mathcal{B}_i`$ be the set of challenges that give a live one. Property (F2) and Lemma 2(2) bound these sets.

Now take an accepted transcript that avoids all the $`\mathcal{B}_i`$, and work backward. Every drawn position is in $\mathrm{Pass}$, so $`|\mathrm{Pass}|\ge a_{\star}`$. Choose one agreeing point at each of $`a_{\star}`$ positions. By the pin theorem, $`\pi^{*}`$ exists, has norm at most $s_0$ and satisfies the second evaluation, and the deep pin's extractor finds $`w^{*}`$ from these points. Part (c) of the fold lemma gives $\Psi(\zeta)=0$, so $\Psi=0$, and its part (b) gives $`\langle B,\Omega(\pi^{*})\rangle=y`$. The prefix after step 4 is therefore live. If $`w^{*}`$ were not a witness, the first live prefix would end in a challenge $`\chi_i\in\mathcal{B}_i`$.

For the last sentence of (c), suppose that $`\pi^{*}`$ misses $t_0$ points in $\mathrm{Pass}$, and extend them to a set of $`a_{\star}`$ points in $\mathrm{Pass}$. The *rank* of this set is the number of independent conditions that agreement on it imposes on a projection, and by the pin theorem it is below $t_0$. The deep pin's extractor picks a subset of the same rank, and gets a pair $(p_x,g_x)$ from each further point $x$. By the pin theorem again, all these pairs are multiples of $`\pi^{*}`$. So the subset meets the hypothesis of the rank lemma, which calls it a "whole base", and the lemma's fraction is $`\pi^{*}`$. By its part (b), the number of points of the set that $`\pi^{*}`$ misses is at most the rank, a contradiction.

For the families, the word names $`\mathcal{B}_1`$, and the $a$ coefficients of an affine form name a set of step 4. The coefficients of $\Psi$, which lie in $F$, name $`\mathcal{B}_{R-2}`$. The word and $(\xi,\varphi,y_0,\zeta,\psi,y')$ name $`\mathcal{B}_{R-1}`$. A set of $`a_{\star}-1`$ positions that contains $\mathrm{Pass}$ serves for $`\mathcal{B}_R`$.

(d) By (F4) and the proof of Lemma 6, $B$ is fixed and $y$ is $`\mathbb{F}_2`$-affine in the messages. So $\psi$ is fixed too. The checks on $`h_{\star}`$ are one equation in $K$ and one in $K'$, with terms that are $F$-linear in $`h_{\star}`$ and $y'$. The denominators of $\mathrm{qu}(x,v)$ are fixed units, so each of the $q\eta$ row equations is $F$-linear in $(z,v,y_0,y')$. ∎

### Deep layers in the tower

A deep layer is hidden like any other, with three conventions.

1. The tails stay clear, and Proposition 3(d) takes the place of Lemma 6.
2. An inadmissible challenge counts everywhere as a failed node bound. Every verifier rejects it, and the next relation gets the equation $0=1$.
3. If the base layer is deep, $`\mathcal{R}_0`$ may be any oracle-free relation with a front end. The front end's sizes, including the number and lengths of its messages, are fixed by $\mathsf{id}$. Its other data are fixed by $\mathsf{id}$, or are output by $\mathsf{gen}(\mathsf{id},x)$ under the generation rule, and they play the part of the equations of $`\mathcal{R}_0`$.

**Proposition 4 (deep tower).** Let any of the layers be deep, with these conventions, and with the hypotheses, errors and sizes of Proposition 3 at $n'=n$.

- (a) Lemmas 9 and 11, Theorems 2, 3, 4, 6 and 7, and Proposition 1(b) hold. The extractors of Theorems 2, 3, 6 and 7 take $\tilde{O}(t+n)$ steps, one run of the verifier, and the time of the deep pin's extractor. Proposition 1(a) holds for the front end of Section C.
- (b) Corollary 1 holds, if we take for $n'$ the enlarged size of the set.
- (c) Theorem 5 holds unchanged if layer $\ell$ follows Section C. If that layer is deep, the condition on $a'$ becomes $`n\ge a'\ge\max(a_{\star}+e',\,k+2s_0+2e'')`$, where $e''=e'+t_0-1$.
- (d) The last layer may omit what the two checks on $`h_{\star}`$ determine. It then sends and hashes $y'$ without its last coordinate, and $`h_{\star}`$ as its values at the $\zeta_j$ for $j\ge 2$, together with its quotient by the product of the minimal polynomials of all the $\zeta_j$. With full or shortened messages, the nonce chain may cover rounds 2 to $R-1$.

*Proof.* (a) In Lemma 9, the messages have fixed lengths, so the number of calls is constant. The system of Proposition 3(d) depends on the tails, the challenges of layer $\ell$ and the data of $`\mathcal{R}_{\ell}`$. The honest prover skips nonces that give an inadmissible challenge, and rejecting such challenges only removes accepting runs. Theorem 4 uses only Lemma 9.

The formats of trees, digests, seeds and chains have not changed, so neither have the counts of clashes. The proofs of Theorems 2, 3, 6 and 7 and of Proposition 1(b) use the oracle proof in just two ways. First, a prefix that is fixed before a fresh answer names a set $`\mathcal{B}_i`$ of density at most $\varepsilon_i$, which for Theorem 6 and Lemma 11 lies inside a member of the family. Second, outside the excluded events, the verifier of the oracle proof accepts one transcript that avoids all the $`\mathcal{B}_i`$.

The late extractor can be given all of that transcript. The word is read from the log by descent, and the other messages and the challenges are those of the verifier's own run. It also needs $\psi$, and so the data of $`\mathcal{R}_{\ell}`$, which it gets by repeating the verifier's run on the logged answers.

In Proposition 1(a), the messages of rounds 1 and 2 still do not depend on the equations, and $\mathsf{gen}$ takes the first nonces that pass with an admissible challenge.

(b) Proposition 3 covers arbitrary sets of at most $n'$ points. For larger sets, let $`\mathcal{B}_1`$ hold every challenge, since the theorems on [sorted trees](../sets/short-digest-merkle-trees.md) read the errors only within the enlarged size. Definition 2 there gives the extractor the whole transcript, and the data of $`\mathcal{R}_{\Lambda}`$ again come from the verifier's classical queries.

(c) The proof of Theorem 5 reads the other layers only through $\bar{\delta}$ and Lemma 9, which settles the first case. For a deep layer, the forks, tables, luck and reruns do not change. Outside the terms of the bound, at least $`a'-e'\ge a_{\star}`$ stored columns come from runs that follow all the tables. These runs share the tables' transcript up to $m_R$, and the verifier of the oracle proof accepts in each, so their columns are points of the tables' word in $\mathrm{Pass}$. Hence $`\mathcal{B}_R`$ is empty, and Proposition 3(c) applies. The fraction $`\pi^{*}=(p,g)`$ has $\deg p\le s_0$ and $`\deg g_i<s_0+k`$, and it misses at most $e''$ of the $a'$ stored points.

The extractor solves the linear system of Theorem 5, with $e''$ in place of $e'$. One solution is $(p,g)$ times the polynomial that vanishes at the missed positions. Any nonzero solution $(\check{p},\check{g})$ has $\check{p}\ne 0$, since otherwise each $`\check{g}_i`$ would have $a'$ roots and smaller degree. The polynomial $`\check{p}g_i+p\check{g}_i`$ has at least $a'-e''$ roots and degree below $2s_0+e''+k\le a'-e''$, so it is zero. The solution therefore reduces to $`\pi^{*}`$, and the extractor outputs $`w^{*}`$.

(d) Take the shortened strings as the messages, and define $`h_{\star}(\zeta_1)`$ and $\mathrm{top}(y')$ by the two checks. A prefix of shortened messages determines a prefix of full ones, so the bad sets and the extractor carry over. Full or shortened, the messages of rounds 2 to $R-1$ are strings of fixed length that can be read without any challenge, as the chain requires. ∎

The theorems thus carry over, and the random-oracle heuristic of Section F enters just as before. The details that accompany them are particular to the layers of Section C: the extractor's time after Theorem 3, the string after Proposition 1, the bits computed from Theorem 5, and the size formula of Section I.

### A front end for hash calls and products

The base circuit has two sorts of constraints. Most are on bits, and repeat in every *block* of the witness, where they make the block a hash call. The others are sums of products in a large field, which wire the blocks together and do the inner verifier's arithmetic. We prove both with a single sumcheck. Symbols introduced from here on are local to the rest of this section.

Let $`E=\mathbb{F}_{2^s}`$. Let $\mathcal{D}\subset E$ have $\delta\ge 2$ elements and vanishing polynomial $`Z_{\mathcal{D}}`$, and let $1,\varpi,\ldots,\varpi^{\sigma-1}\in E$ be independent over $`\mathbb{F}_2`$. In a *block relation*, $w$ consists of blocks $`w_{\beta}`$ of one length, for $`\beta<N_b`$, each padded with unread bits to a whole number of elements of $K$. It is a witness if it meets all these constraints.

- **Bits.** Three matrices $\mathsf{A},\mathsf{B},\mathsf{C}$ over $`\mathbb{F}_2`$ have rows $(j,\iota)$, for $`j<n_{\mathrm{row}}\le 3\sigma`$ and $\iota\in\mathcal{D}$. Let $`\mathsf{a}_{\beta}`$ be $`\mathsf{A}w_{\beta}`$ plus a public offset, and likewise $`\mathsf{b}_{\beta}`$ and $`\mathsf{c}_{\beta}`$. Every block must have $`\mathsf{a}_{\beta}\mathsf{b}_{\beta}=\mathsf{c}_{\beta}`$, entry by entry.
- **Products.** Each product $`p<N_p`$ belongs to a *group* $`g(p)<N_g`$, and there are public $E$-linear forms $a_p,b_p,c_g$ in $x^{(0)}=(1,w)$. Every group must have $`\sum_{g(p)=g}a_pb_p=c_g`$. A group without products is a linear equation.

Picture the bit constraints as a grid, in which the *cell* $(\beta,j)$ holds $\delta$ constraints of block $\beta$. Some cells have no multiplication to do, and we put the field products there. Powers of one challenge $\varrho$, together with those of $\varpi$, keep all the errors apart. The univariate skip of [Gruen](https://eprint.iacr.org/2024/108) then removes the index $\iota$, and a sumcheck removes $j$ and $\beta$. A hidden layer sends one digest for a round however long its message is, so it pays to use large arities. [Our code](../../code/recursion/keccak-layer-tower/base-layer) clears a grid of 196 by 1,331 cells in five rounds, of arities 14, 14, 11, 11 and 11.

In general, fix arities of at least 2: *inner* ones with product $`n_c\ge n_{\mathrm{row}}`$, and *outer* ones with product $N_c\ge N_b$. The cells have $`j<n_c`$ and $`\beta<N_c`$, written in digits of these arities, lowest first. Put $\mathsf{a},\mathsf{b},\mathsf{c}$ to zero for $\beta\ge N_b$ or $`j\ge n_{\mathrm{row}}`$. An index $j$ is a *slot* if $`j\ge n_{\mathrm{row}}`$, or if the rows $(j,\cdot)$ of $\mathsf{A}$, of $\mathsf{B}$ and of their offsets are zero. Each product gets a cell of its own whose $j$ is a slot.

The *block front end* uses fixed, distinct points $d_0,d_1,\ldots\in E$, and draws the challenges of its first three steps uniformly from a set $\mathcal{C}\subseteq E$.

**Step 1 (weigh the constraints).** The challenge is $\varrho$. Put $\omega_j=\varrho^{\lfloor j/\sigma\rfloor}\varpi^{j\bmod\sigma}$. We fill three tables $a',b',c'$, with an entry in $`E[Z]_{<\delta}`$ for each cell. At $(\beta,j)$, the entries interpolate the rows $(j,\iota)$ of $`\mathsf{a}_{\beta}`$, $`\omega_j\mathsf{b}_{\beta}`$ and $`\omega_j\mathsf{c}_{\beta}`$ over $\iota\in\mathcal{D}$. At the cell of product $p$, add the constant $a_p$ to $a'$, and $\varrho^{3(N_c-\beta)+g(p)}b_p$ to $b'$. At the cell $(0,0)$, add $\sum_g\varrho^{3N_c+g}c_g$ to $c'$. It remains to prove that this sum vanishes on $\mathcal{D}$:

```math
\Sigma(Z)=\sum_{\beta,j}\varrho^{3\beta}(a'b'+c').
```

**Step 2 (skip).** The message is $`\hat{Q}\in E[Z]_{<\delta-1}`$, honestly $`\Sigma/Z_{\mathcal{D}}`$, and the challenge is $\vartheta$. Put $`v=Z_{\mathcal{D}}(\vartheta)\hat{Q}(\vartheta)`$, and evaluate the three tables at $Z=\vartheta$.

**Step 3 (sum over the grid).** There is one round for each digit, taking the inner digits first and the lowest first. A digit's value $u$ has a *weight* $\tau_u$. This is 1 for an inner digit and $\varrho^{3u\Pi}$ for an outer one, where $\Pi$ is the product of the earlier outer arities.

In a round of arity $a$, for each value of the later digits, interpolate the three tables as polynomials in $T$, with the digit $`u<a`$ at $T=d_u$. Let $H(T)$ be the sum of $a'b'+c'$ over the later digits, with each term multiplied by their weights. The message is $`\hat{m}_1,\ldots,\hat{m}_{2a-2}`$, where honestly $`\hat{m}_u=H(d_u)`$. The verifier puts $`\hat{m}_0=v+\sum_{0<u<a}\tau_u\hat{m}_u`$, and lets $\hat{H}$ be the polynomial of degree at most $2a-2$ with $`\hat{H}(d_u)=\hat{m}_u`$. The challenge is a fresh $\vartheta$. Put $v=\hat{H}(\vartheta)$, and evaluate the tables at $T=\vartheta$.

**Step 4 (tail).** One cell is left, with entries $`a^{*},b^{*},c^{*}`$. The prover sends the tail $\hat{y}\in E$, honestly $`a^{*}`$. The challenge is a uniform $\vartheta\in E$ and a uniform $`\mathbb{F}_2`$-linear map $\Theta:E\to K$. Let $A^{\circ}$ be the coefficient vector of $`\vartheta a^{*}+\hat{y}b^{*}+c^{*}`$, as a form in $x^{(0)}$. The final claim is $(\Theta A^{\circ},\Theta(v+\vartheta\hat{y}))$.

**Lemma 12 (block front end).** This is a front end for the block relation. In steps 1 to 3, each set of (F2) consists of the roots of a nonzero polynomial over $E$ of degree at most $\Delta$, so that $\varepsilon_i=\Delta/|\mathcal{C}|$ and $S_i=(\Delta+1)s$. Here $\Delta$ is $3N_c+N_g-1$ in step 1, $2\delta-2$ in step 2, and $2a-2$ in a round of arity $a$. Step 4 has $\varepsilon_i=2^{-s}+2^{-\kappa}$ and $S_i=2s$.

*Proof.* Fix $w$. After step 1, live means that $\Sigma$ vanishes on $\mathcal{D}$. After step 2 and after each round of step 3, it means that $v$ is the weighted sum of $a'b'+c'$ over the remaining digits. After step 4, it means that the claim is true.

*Step 1.* Let $e(\beta,j,\iota)$ be the error bit $`\mathsf{a}_{\beta}\mathsf{b}_{\beta}+\mathsf{c}_{\beta}`$ at row $(j,\iota)$, which is zero for $j\ge 3\sigma$, and let $`e_g=c_g+\sum_{g(p)=g}a_pb_p`$. At a product's cell, the interpolants in $a'$ and $b'$ are zero. So

```math
\Sigma(\iota)=\sum_{\beta<N_c,\ l<3}\varrho^{3\beta+l}\sum_{i<\sigma}\varpi^ie(\beta,l\sigma+i,\iota)+\sum_g\varrho^{3N_c+g}e_g.
```

The exponents of $\varrho$ are distinct and below $3N_c+N_g$, and a sum over $i$ is zero only if all its bits are. So every $\Sigma(\iota)$ is zero for a witness, and otherwise one of them is a nonzero polynomial in $\varrho$.

*Step 2.* The weights of a cell's digits multiply to $\varrho^{3\beta}$, so the new prefix is live when $v=\Sigma(\vartheta)$. The polynomial $`Z_{\mathcal{D}}\hat{Q}+\Sigma`$ has degree at most $2\delta-2$, and equals $\Sigma$ on $\mathcal{D}$. It is therefore nonzero if the old prefix is not live. If that prefix is live, the honest message makes it zero.

*Step 3.* Live means $`v=\sum_{u<a}\tau_uH(d_u)`$ before the round, and $\hat{H}(\vartheta)=H(\vartheta)$ after it. Since $\tau_0=1$, we always have $`\sum_{u<a}\tau_u\hat{H}(d_u)=v`$. So $\hat{H}\ne H$ if the old prefix is not live, and $\hat{H}=H$ for the honest message if it is. Both have degree at most $2a-2$.

*Step 4.* Put $`e_1=\hat{y}b^{*}+c^{*}+v`$ and $`e_2=\hat{y}+a^{*}`$. On bit vectors, the claim's discrepancy is $\Theta(e_1+\vartheta e_2)$. If $e_2=0$, then $e_1$ is the old discrepancy, so $(e_1,e_2)\ne 0$ when the old prefix is not live. Then at most one $\vartheta$ has $e_1+\vartheta e_2=0$, and $\Theta$ sends a nonzero value to zero with probability $2^{-\kappa}$. The pair $(e_1,e_2)$ names the bad set.

For (F4), the tables' entries are $E$-linear forms in $x^{(0)}$ whose coefficients depend only on the statement and the challenges. The value $v$ is $E$-linear in the messages of steps 2 and 3, and $\Theta$ is additive. ∎

Since the bad sets of steps 1 to 3 are roots of polynomials, a seeded layer may use raw seeds of at most $s$ bits as those challenges, with $U_i=\Delta+1$ in Theorem 6. Section G's rules on $\mathsf{gen}$ still apply.

The final claim has a coefficient for each of the $W$ bits, but the verifier need not write them all out. Because the blocks share their matrices, the parts of $A^{\circ}$ for different blocks are multiples of one vector, apart from what the field constraints contribute. The field change and the packing are linear over bits, so one element per block still describes the matrices' share.

**Lemma 13 (low rank).** Let the read part of a block have a multiple of $\sigma$ bits, and let $a_p,b_p,c_g$ be $E$-affine in the $\sigma$-bit words $`\sum_{i<\sigma}\varpi^iw_{\beta,l\sigma+i}`$. Then there are elements $`\alpha_{\beta},\varsigma_i,\alpha'_{\beta,l}`$ of $E$ such that the entry of $A^{\circ}$ at read bit $i$ of block $\beta$ is

```math
\alpha_{\beta}\varsigma_i+\alpha'_{\beta,\lfloor i/\sigma\rfloor}\varpi^{i\bmod\sigma}.
```

In the packed claim, the entry of $B$ at element $j$ of block $\beta$ is $`\Phi_j(\alpha_{\beta})+\sum_l\Phi_{j,l}(\alpha'_{\beta,l})`$, where $l$ runs over the $\sigma$-bit words that meet this element. The maps $`\Phi_j,\Phi_{j,l}:E\to K`$ are $`\mathbb{F}_2`$-linear and do not depend on $\beta$.

*Proof.* Evaluating the tables multiplies the entry at $(\beta,j,\iota)$ by a product $`\alpha_{\beta}\lambda_j\lambda'_{\iota}`$ of Lagrange coefficients, for the outer digits, the inner digits and $\mathcal{D}$. So the matrices give the first term, where $\varsigma$ is the sum of $`\lambda_j\lambda'_{\iota}`$ times row $(j,\iota)$ of $\vartheta\mathsf{A}+\omega_j(\hat{y}\mathsf{B}+\mathsf{C})$. The forms give the second term, and the offsets go to the constant wire.

By Lemma 2(3), the entry of $B$ is $`\sum_{c<\kappa}b_c^{*}\phi_0\Theta(A_{\beta,j\kappa+c}^{\circ})`$, where $`b^{*}`$ is the dual of the packing basis and $\phi_0\Theta$ is additive. Put $`\Phi_j(\alpha)=\sum_cb_c^{*}\phi_0\Theta(\alpha\varsigma_{j\kappa+c})`$, summed over the read bits. Define $`\Phi_{j,l}`$ with $\varpi^{(j\kappa+c)\bmod\sigma}$ in place of $`\varsigma_{j\kappa+c}`$, summed over the bits that lie in word $l$. ∎

### Table rounds

The inner proof comes from [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), and we use the terms of Sections A to C and F there. The matrices of all its circuits form one public table, the *registry*, which is too large for a circuit to read. So a circuit runs only the *succinct* part of a child proof's verifier, and takes two evaluations of the registry as *hints*. It *accumulates* these claims, with the child's own deferred claim, into a single claim about the registry's multilinear extension. This *accumulator* must in the end be checked outside the circuit, and sending it takes about 1.2 kB, because every coordinate of its point has 192 bits.

So we first move the claim to a point with a short description, in which a whole run of coordinates is $p,p^2,p^4,\ldots$ for one challenge $p$. Take a run of two. The prover gives a table of four values, which fixes a polynomial $c_0+c_1X+c_2Y+c_3XY$ in those coordinates. At $(p,p^2)$ this is $c_0+c_1p+c_2p^2+c_3p^3$, so a false table agrees with the true one for at most three values of $p$. These rounds run inside the base circuit. The tables are then part of the witness, and only the challenges are sent.

In general, let $`\mathcal{T}_b`$ be public tables over $E$, whose variables are split into $m$ runs of lengths $k^{(1)},\ldots,k^{(m)}$. A tilde now denotes a multilinear extension. The *table rounds* start from weights $\upsilon_b$, a point $(r^{(1)},\ldots,r^{(m)})$, and the claim

```math
y^{(0)}=\sum_b\upsilon_b\tilde{\mathcal{T}}_b(r^{(1)},\ldots,r^{(m)}).
```

In round $i$ the message is a table $`\mathsf{t}_i`$ on $k^{(i)}$ variables, and the check is $`\tilde{\mathsf{t}}_i(r^{(i)})=y^{(i-1)}`$. The challenge $p_i$ is uniform in a set of $2^{\lambda+k^{(i)}}$ elements of $E$. Put $`P_i=(p_i^{2^l})_{l<k^{(i)}}`$ and $`y^{(i)}=\tilde{\mathsf{t}}_i(P_i)`$. The last check is $y^{(m)}=\sum_b\upsilon_bT_b$, where $`T_b=\tilde{\mathcal{T}}_b(P_1,\ldots,P_m)`$.

**Lemma 14 (table rounds).** A true claim passes all checks with honest tables. If a false claim passes them all, then some $p_i$ lies in a set of at most $2^{k^{(i)}}-1$ values that is fixed by the weights, the point, $`p_1,\ldots,p_{i-1}`$ and $`\mathsf{t}_i`$. So each round errs with probability below $2^{-\lambda}$.

*Proof.* Let $`Y_i=\sum_b\upsilon_b\tilde{\mathcal{T}}_b(P_1,\ldots,P_i,r^{(i+1)},\ldots,r^{(m)})`$. The honest table $`\mathsf{t}_i^{*}`$ is the same sum, with run $i$ ranging over the Boolean cube. It has $`\tilde{\mathsf{t}}_i^{*}(r^{(i)})=Y_{i-1}`$ and $`\tilde{\mathsf{t}}_i^{*}(P_i)=Y_i`$, so a true claim passes.

A false claim that passes has $y^{(0)}\ne Y_0$ and $y^{(m)}=Y_m$. At the first $i$ with $y^{(i)}=Y_i$, the check shows that $`\mathsf{t}_i\ne\mathsf{t}_i^{*}`$, and $P_i$ is a zero of the extension of $`\mathsf{t}_i+\mathsf{t}_i^{*}`$. Substituting the powers $p^{2^l}$ sends distinct monomials to distinct powers of $p$, so $p_i$ is a root of a nonzero polynomial of degree below $2^{k^{(i)}}$. ∎

### The base circuit

Fix a registry, the id of the merge circuit that makes the inner proof, and a bound on that proof's height in the tree of merges. The tower's $\mathsf{id}$ names all three. Its statement is $x=(\kappa_0,\mathrm{stmt},p_1,\ldots,p_m)$, where $\mathrm{stmt}$ is the statement of the inner proof, and $\kappa_0$ is the registry's key, a constant that the verifier supplies. The field $E$ is now the inner proof's, with $2^{192}$ elements.

The *base checks* read a height, an accumulator, a proof, two hints, the messages of an accumulation, tables and nonces. They do four things.

1. They bound the height.
2. They run the succinct verifier on the proof, under $\kappa_0$, as a wrap does for a child with this id, $\mathrm{stmt}$, accumulator and height.
3. They run the wrap's accumulation on three *input claims*, the two hints and the accumulator. The tweak of its hash calls has an id that no registered circuit and no other tower has, and this id determines the child's shape and the runs of the table rounds.
4. They run the table rounds on the output claim, continuing the accumulation's transcript. Round $i$ absorbs $`\mathsf{t}_i`$ and a nonce, and $\lambda+k^{(i)}$ bits of its last call, embedded injectively in $E$, must equal $p_i$.

For the last of these, we split the output claim's point as $(r^{(1)},\ldots,r^{(m)},r')$, and leave the coordinates $r'$ inside the circuit. The table $`\mathcal{T}_b`$ is the registry with those variables set to the point $b$ of the cube, and its weight is the Lagrange coefficient $\upsilon_b=\mathrm{eq}(r',b)$. Tables that are all zero are dropped.

The *base circuit* writes these checks as a block relation. It has one block for the public values and one for each hash call, with the block matrices of [the BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), less their zero rows and unused 64-bit words. Its $\varpi$ is the class of $X$ in that system's 64-bit subfield of $E$. There is one group for each product constraint, dot gate (a sum of up to eight products), linear constraint and public value, and one for the last check of the table rounds. The values $T_b$ are coefficients of that group's forms, and $\mathsf{gen}$ computes them from $x$ in one pass over the registry, with no hash call.

**Proposition 5 (base checks).** (a) Let the base checks pass, and let their three input claims be true. Then the height is within the bound, the accumulator is true, and the full verifier of [the BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md) accepts the proof under $\kappa_0$. So the conclusion of Proposition 3 there holds, under its hypotheses.

(b) Model the transcript, header and accumulation calls as a random oracle, including those of the table rounds, and run the base checks outside the circuit on an adversary's output. The probability that they pass with a false input claim obeys the bounds of Lemma 9(b) there, with

```math
\varepsilon=\max\Big(2^{-191},\ \max_i\,(2^{k^{(i)}}-1)\,2^{-\lambda-k^{(i)}}\Big).
```

*Proof.* (a) With true hints, the succinct verifier is the full verifier. Check 2 computes the public words as a wrap does, and the child's id fixes the accumulator's length. With these, the three facts are what the proof of that proposition uses at the root.

(b) The proof of that lemma reads a transcript from the log by following pointers, and its rule extends to the table rounds. Each of their calls has its step in the tweak, and points through its key input to its predecessor. A complete reading of the last call of round $i$ gives the input claims, the output point and hence the weights, the earlier challenges, and $`\mathsf{t}_i`$. Take the bad sets of Lemma 9(a) there, which have density $2/2^{192}$ for three claims, and those of our Lemma 14. If no challenge is bad and an input claim is false, then the output claim is false, and a check of the table rounds fails. ∎

The base circuit computes the very calls that part (b) idealizes. So using (b) for the real BLAKE3 is one more step of the random-oracle heuristic, which Section F counts as a level. Going further down, from the inner proof to the transactions' witnesses, takes the same heuristic for the inner proof's own recursion.

### The prototypes' base layer

[The block relation](../../code/recursion/keccak-layer-tower/base-layer/size.out) of the aggregate prototypes has $s=192$, $\sigma=\delta=64$ and $`n_{\mathrm{row}}=187`$. There are 1,283 blocks of 202 words of 64 bits, and 9,897 products in 9,752 groups. The grid has $n_c=196$, with 14 slots, and in the four towers $N_c=1{,}331$, with arities of at most 14. In steps 1, 2 and 3 of the front end, $\Delta$ is therefore at most 13,744, 126 and 26. A layer with digests has $|\mathcal{C}|=2^{191}$, so these rounds give at least 177 bits without grinding. Step 4 and the rounds over $K$ are ground.

The table rounds have runs of lengths 6, 6, 5, 5, 5 and 5, and $r'$ has at most 20 coordinates. With $\lambda=132$, each round gives at least 132.02 bits. To shorten the challenges, the prover picks nonces that make 22 bits of each $p_i$ zero, and requiring this only removes accepting runs. The other 692 bits are the 87 bytes that replace the accumulator.

Applying our theorems to these prototypes takes an assumption about the programs: that they do what this section describes.

**Assumption 1 (the aggregate prototypes).** (a) The inner proof is a merge proof as in Section F of [the BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), and the base relation is the base circuit above. An efficient map takes each of its witnesses to inputs on which the base checks pass.

(b) The base layer, with the block front end, and every other layer with the deep pin, run the deep layer protocol inside the tower of Sections E, G and H, under the generation rule and up to the encodings of Section J.

Part (b) supplies the hypotheses of Proposition 4. In the tower with seeds, the base layer takes raw seeds in steps 1 to 3 of its front end, and neither its circuit nor $\mathsf{gen}$ evaluates Keccak, as Section G requires. [A script](../../code/recursion/keccak-layer-tower/certify.py) checks the conditions of this section on the parameter files, and finds at least 132.09 bits in every round of the layers. [A test](../../code/recursion/keccak-layer-tower/runs/rounds.out) confirms that the programs run and grind the rounds that it counts. Part (a) connects a witness of the base layer to Proposition 5. [Our code for the base layer](../../code/recursion/keccak-layer-tower) builds the circuit for a real aggregate and runs the block front end on it. In its tests with honest messages, altering the inner proof, its statement or a challenge $p_i$ always makes the final claim false, and flipping a witness bit does so exactly when the result is no longer a witness. [A whole tower](../../code/recursion/keccak-layer-tower/runs/tests.out) over 128 transactions refuses another list, an altered inner proof and each of the more than 500 flipped bits that we tried.
