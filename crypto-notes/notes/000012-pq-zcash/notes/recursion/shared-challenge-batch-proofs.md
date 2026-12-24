# Many wallets, one proof: batching with shared challenges

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, merges the proofs of many wallets by folding their curve commitments. Merkle roots cannot be added in that way. The usual way to [merge hash-based proofs](../../07-recursion.md) is to prove every wallet's verifier in a circuit, and to pay for each of its hash calls. None of that hashing is shared, because each proof has its own tree and its own challenges.

What if the wallets stay online, and all answer the same challenges? [Ambrona, Beunardeau, Schmitt and Toledo](https://eprint.iacr.org/2022/1352) do this with pairings, and here we do it with hashes. Wallets that distrust each other talk to an untrusted *aggregator* for ten round trips, and it outputs one proof of all their statements. In a batch of 128 in which nobody drops out, the verifier makes 364 to 399 hash calls per wallet, against 1,263 for a separate proof.

## The idea

Start from a proof in the style of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The wallet writes its witness as the rows of a matrix, extends each row to a long Reed–Solomon codeword, and builds a Merkle tree whose leaves are the columns. It answers some challenges, the last of them with a random combination of the rows, its *folded row*. Then it opens the columns at a few random *positions*, and the verifier checks the answers against them. Shared challenges help in three ways.

**One tree.** Suppose that Alice and Bob will open the same positions. Their Merkle paths then run side by side in two trees, and the upper parts may as well be one path. So each wallet builds only the bottom five levels of its tree, and uploads the digests at that height, its *caps*. The aggregator hashes Alice's first cap with Bob's first cap, and so on, and builds one tree over the results. [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) hash across parties in this way at the leaves.

**Answers that the verifier never reads.** The answers are masked, so the aggregator may see them. It commits to them all, and proves in one argument that they pass their checks. Since the checks have the same coefficients, it can even add the folded rows of several wallets, with random weights, and treat them as one. We call such a set of wallets a *group*.

**Fewer positions.** A wallet's own cost to the verifier is now mostly its opened columns, so we want few of them. The usual analysis stops at the Johnson radius, the standard bound for list decoding. For our code, it allows that a cheating wallet may pass at about one position in 8. But long answers have become cheap, and we can ask for one more. In the *polynomial-multiplier test*, the wallet combines its rows with random polynomials in place of random scalars, and the bound falls below one position in 46. A position is then worth 5.5 bits against 2.96, and 20 positions do the work of 38. They give about 111 bits, and a proof of work by the aggregator adds 17 or 18 to reach 128.

The extra answer takes 150 kB, about twice a whole separate proof. Its multipliers come in two kinds. *Full* multipliers have independent coefficients. *Seeded* multipliers are built from far fewer random values, which saves the verifier hashing, but our proof for them needs groups of one.

## What we prove

The figures are for the parameters of Section G, which give each wallet $N=996{,}300$ leaves. They allow up to 2,048 wallets in at most 128 groups, so a proof with seeded multipliers accepts at most 128. The first two results cover classical attackers in the programmable random-oracle model. Soundness against quantum attackers is open.

- **Knowledge soundness (Theorem 2).** The aggregator and all wallets may collude. If they and the verifier make $T$ queries, an extractor that reads those queries finds a witness for every accepted statement, except with probability $T\varepsilon+2T^2/2^{256}$, where $\varepsilon\le 2^{-128.1}$. A weaker bound holds when the attacker also talks to simulated wallets, for each statement on which none of them has opened a position. With $Q$ such sessions its main term is $(Q+1)T\varepsilon$, which gives 97 bits at $Q=2^{30}$.
- **Zero knowledge (Theorem 3).** A malicious aggregator that makes $T$ queries and runs $Q$ wallet sessions can be simulated with error at most $(2QT+NQ^2)/2^{256}$.
- **Unbounded aggregators (Theorem 4).** Let wallets use true randomness, not expanded from a seed, with 704 bits of salt per leaf. Then, for almost every hash function, any aggregator can be simulated to within $2^{-189}$ per session, by a simulator that is efficient except in sampling salts. A weaker statement follows for seeded wallets and bounded quantum queries (Section E.3).
- **Completeness (Proposition 1).** Take at most 128 wallets, and an honest aggregator that runs the optional retry whenever an admitted slot is dead, in the terms of Section B.4. An honest wallet that answers every message without aborting is accepted, at once or after one retry, unless another wallet passes the aggregator's checks with the same statement. The rate at which honest wallets abort is bounded for two of their three tests, and measured for the third.

## What it costs

Our [prototype](../../code/recursion/shared-challenge-batch-proofs) proves a Merkle path of about 2,000 BLAKE3 compressions, as a stand-in for a spend. Its wallets expand their masks and salts from a short seed, so Theorem 4 does not apply to it. The table compares a batch of 128, in which every wallet answers to the end, with [separate zero-knowledge proofs](../zero-knowledge/hiding-binary-iop.md) of a relation of about that size, tuned for a similar time at the wallet.

| Per wallet | Separate proofs | Groups of 8, full multipliers | Groups of 1, seeded multipliers |
|-|-|-|-|
| Verifier's hash calls | 1,263 | 399 | 364 |
| Verifier's time | 2.4 ms | 0.9 ms | 1.4 ms |
| Proof | 76 kB | 19.4 kB | 21.5 kB |
| Round trips | 0 | 10 | 10 |
| Upload | 76 kB | 713 kB | 714 kB |
| Wallet's time | 0.6 s | 0.7 s | 0.7 s |
| Aggregator's time | 2.4 ms | 6.2 ms | 14 ms |

The prototype counts the hash calls and uploads, and we [compute](../../code/recursion/shared-challenge-batch-proofs/params.py) the proof sizes. The batch's times are from runs at the parameters of the theorems (Section G). Those of the separate proofs come from their own page and another processor.

The gain goes to the verifiers, who hash less than a third as much and read about a quarter of the bytes. One late drop-out raises the 399 calls to 434 or 599, depending on how the aggregator retries (Section F.1). The batch proof is still linear in the number of wallets, and the aggregator spends more time on a wallet than it would need to check a separate proof. The separate proofs also have a soundness bound against quantum queries, which the batch lacks. Our theorems concern a verifier that queries the random oracle, and say nothing about one inside a circuit.

## The price of interaction

Tachyon's folding needs no round trips. A batch needs the wallets' help, so nobody can make one alone from finished proofs, and the wallets end with no proofs of their own. A wallet must also keep state while the session runs: one that is cloned or resumed, and answers a step twice, can leak thousands of linear equations on its witness (Section B.4). And if a chain accepts batches beside separate proofs, everyone can see which payments used which.

Wallets can also hurt each other. One that falls silent at the last moment sends its whole group to a retry. With groups of 8, sixteen such *defectors* among 128 do this to 62% of the others on average; with groups of one, to nobody. A participant with no witness at all still costs about 28 hash calls and 1.8 kB, and can displace wallets and stall rounds. Deterring this needs an entry cost, which we have not designed (Section F).

## A. Definitions

### A.1 Fields, points and codes

Witnesses live in $K=\mathrm{GF}(2^{64})$, whose elements are 64-bit *words*. Most challenges live in the extension $F=K[\eta]/(\eta^3+\eta+1)=\mathrm{GF}(2^{192})$. The characteristic is 2, so all signs are plus signs and squaring is an automorphism of $F$. We write $z^{2^{-\nu}}$ for the inverse of $\nu$ squarings.

Fix an $`\mathbb{F}_2`$-basis $`\beta_0,\ldots,\beta_{63}`$ of $K$, with trace-dual basis $`\beta_0^{*},\ldots,\beta_{63}^{*}`$, so that bit $\iota$ of a word $z$ is $`\mathrm{Tr}(\beta_{\iota}^{*}z)`$. For $y\in F^{64}$ put $`\mathrm{fs}(y)=\sum_{\nu<64}y_{\nu}^{2^{\nu}}`$. This map is additive, and it will turn claims about words into claims about bits.

Fix distinct points $w_0=0,w_1,w_2,\ldots\in K$. Put $`[w]_d=\{w_0,\ldots,w_{d-1}\}`$, and let $`L_0^d,\ldots,L_{d-1}^d`$ be the Lagrange basis on that set. Fix also polynomials $\chi_0,\chi_1,\ldots\in K[X]$ with $\deg\chi_c=c$. We identify a vector $u$ of length $d$ with the polynomial $\sum_cu_c\chi_c$, so that both the value $u(a)$ and the inner product $\langle u,\Omega\rangle$ make sense. Any choice serves for the proofs; the prototype uses Cantor's points and the basis of the additive FFT.

To combine $2^d$ equations using only $d$ challenges $\xi\in F^d$, we weight equation $i$, whose bits are $i_b$, by

```math
\mathrm{eq}(\xi,i)=\prod_b\big(i_b\xi_b+(1+i_b)(1+\xi_b)\big).
```

These $2^d$ polynomials in $\xi$ are linearly independent and have total degree $d$. So by the Schwartz–Zippel lemma, a nonzero combination of them vanishes at a uniform $\xi$ with probability at most $d/|F|$.

A function $g:E\to F$ is *within $s$* of a polynomial if they differ on at most $s$ points of $E$. A tuple of functions is within $s$ of a tuple of polynomials if at most $s$ points have a difference in any row.

### A.2 The relation

The relation is many copies of one Boolean circuit, tied together by linear equations. In the prototype each copy computes a BLAKE3 compression, and the equations pass its output to the next.

There are $2^{11}$ *blocks*, numbered $b=b_3+64b_4$ with $`b_3<64`$ and $`b_4<32`$. The blocks $b\ge 32$ are *real*, and the others make room for masks. A statement is $x\in K^4$, and a witness gives 200 words $`W_{b,j}`$ to each real block. The circuit consists of binary matrices $A,B,C$. Their rows are indexed by gates $(g,\iota)$, with $`g<256`$ and $`\iota<64`$, and their columns by the bits $(j,\iota)$ of a block. A witness is *valid* if the bit vector $z_b$ of every real block satisfies $Az_b\circ Bz_b=Cz_b$, where $\circ$ multiplies entry by entry, and if $`n_{\mathrm{g}}`$ fixed *glue equations* hold, each $K$-affine in the words and in $x$.

For zero knowledge, three words of each block are *dummies*. They have indices $j_A,j_B,j_C$, and gates of their own with indices $g_A,g_B,g_C$.

- Word $j_A$ occurs only in $A$, as the identity on the rows $(g_A,\cdot)$, where $B$ and $C$ are zero.
- Word $j_B$ occurs only in $B$, in the same way on the rows $(g_B,\cdot)$.
- Word $j_C$ occurs only in $A$ and $C$, as the identity on the rows $(g_C,\cdot)$, where $B$ selects a bit that is 1 in every valid witness.

For a dummy bit $d$, these gates say that $d\cdot 0=0$, $0\cdot d=0$ and $d\cdot 1=d$. No dummy occurs in the glue, so a valid witness stays valid under any change of its dummies.

A batch serves one relation, whose identifier is among the parameters. If several relations are in use, $x$ must also bind the identifier, because a wallet's leaves carry $x$ and not the parameters.

### A.3 The random oracle

For each 58-bit *tweak* $\mathsf{t}$ there is a random oracle $`\mathsf{H}_{\mathsf{t}}:\{0,1\}^{768}\to\{0,1\}^{512}`$. It takes three 256-bit *arguments*: a *key* and two halves of a message. The *digest* $`\mathsf{h}_{\mathsf{t}}`$ is the first 256 bits of its output. One evaluation is a *query*, or a *hash call* when we count costs.

A tweak names a role, a tree, a step below 1,024 and an index. The *roles* are transcript absorb, transcript squeeze, leaf, node, column chain, root chain, wallet randomness and multiplier expansion. Only the last two use all 512 bits of the output.

In the prototype, $`\mathsf{H}_{\mathsf{t}}`$ is one keyed BLAKE3 compression, with the tweak as its block counter. The relation computes the same compression, under a separate role. Nodes, chains and the transcript put values that the adversary chooses into the key. So we assume that these calls act as a random oracle even under chosen keys, which is [stronger than idealizing the unkeyed hash](../systems/hash-modes.md). Section G.2 prices trees under a fixed key.

### A.4 Syntax and games

A wallet with statement $x$ and witness $W$ talks only to the aggregator, and one such conversation is a *session*. The aggregator outputs a proof $\pi$, and alone decides whether and when to publish it. The verifier $\mathsf{V}^{\mathsf{H}}(\pi)$ either rejects or outputs a set of statements. In the games, the adversary $\mathcal{A}$ is unbounded except in its number of queries.

**Knowledge soundness.** $\mathcal{A}^{\mathsf{H}}$ outputs any number of proofs, and $\mathsf{V}$ is run on each. The extractor $\mathcal{E}$ gets the proofs, and the queries and answers of $\mathcal{A}$ and of these runs of $\mathsf{V}$. The adversary wins if some run outputs an $x$ for which $\mathcal{E}$ returns no valid witness.

**Zero knowledge.** $\mathcal{A}$ starts up to $Q$ sessions by choosing valid pairs $(x,W)$, sends them arbitrary messages in any order, and outputs a bit. In the real world each session is an honest wallet. In the ideal world it is a simulator, which gets only $x$ and may program $\mathsf{H}$. The advantage is the difference between the probabilities of output 1.

**True-simulation extractability.** This asks whether honest sessions help the adversary to prove something else. $\mathcal{A}$ plays in the ideal world above, and then outputs proofs. $\mathcal{E}$ gets the same inputs as before, so it does not see the simulator's queries. $\mathcal{A}$ wins the *weak* game if $\mathsf{V}$ outputs an $x$ for which $\mathcal{E}$ fails and on which no session was started. It wins the *strong* game if $\mathsf{V}$ outputs an $x$ for which $\mathcal{E}$ fails and on which no session has opened a position.

Neither game covers $x$ after its first opening, even one made only for the aggregator's private checks (*admission*, in Section B.4). So a wallet must treat that opening as its authorization to publish, and $x$ must bind all that it authorizes. Nor does *strong* mean that proofs are non-malleable. The last two steps of the protocol, 9 and 10, need no wallet, so from one set of openings the aggregator can make many proofs of $x$, for example by declaring other groups dead.

**Statistical simulation.** This is the zero-knowledge game for a fixed function $\mathsf{H}$, known to all. $\mathcal{A}$ is any strategy that exchanges classical messages with the sessions. Its queries are not bounded, so quantum strategies are included. The simulator gets only $x$, programs nothing and may be inefficient.

## B. The protocol

Each wallet has a *slot* $`i<n`$ in the batch, where $n\le 2048$, and we put $\bar{n}=\lceil\log_2n\rceil$. Rows are evaluated on a domain that is cut into *strata*, equal runs of consecutive points, and one position is opened in each stratum. The parameters are these.

- A wallet's rows have length $k=2^{14}$ and are evaluated on $`D=[w]_N`$. There are $t$ strata, each with $`n_{\mathrm{c}}`$ caps over $3^e$ leaves apiece, so $`N=t\,n_{\mathrm{c}}3^e`$.
- The multipliers have degree at most $`s<k`$, and a flag says whether they are full or seeded.
- The number $G$ of groups is at most $`G_{\mathrm{max}}\le 128`$.
- The aggregator's rows have length $\kappa$ and are evaluated on $`D'=[w]_{N'}`$, which has $t'$ strata and $N'=t'3^{e'}$ points.
- Before drawing positions, the aggregator does a proof of work, or *grinds*. It grinds $`\mathsf{g}_0(G)=\mathsf{g}_{*}+\lceil\log_2G\rceil`$ bits for $D$, and $`\mathsf{g}_1`$ bits for $D'$.

Section G takes $t=20$, $`n_{\mathrm{c}}=205`$ and $e=5$, with $s=2350$ for full multipliers and $s=2530$ for seeded ones.

### B.1 The wallet's matrix

The wallet draws its dummies uniformly, and lays its witness out as a matrix $W\in K^{25\times k}$ with rows $`W_0,\ldots,W_{24}`$. Word $j$ of block $b$ sits in row $\lfloor j/8\rfloor$ and column $8b+(j\bmod 8)$. The 32 blocks that are not real leave columns 0 to 255 free, and the wallet fills them uniformly, subject to one condition below. It also draws four more uniform rows, $`W_{25},W_{26},W_{27}\in K^k`$ and $`W_{28}\in K^{k+s}`$. Each kind of answer has its own mask.

| Mask | What it hides |
|-|-|
| The *test mask* $`W_{28}`$ | The answer $z$ to the multiplier test |
| The *pads*, in columns 70 to 255 | The sumcheck messages $`\mathsf{m}_1,\ldots,\mathsf{m}_4`$ |
| The dummies | The values $y$ that end the sumcheck |
| Columns 64 to 69 | The *row polynomial* $h$, which checks the linear equations |
| The *fold mask* $`M=W_{25}+\eta W_{26}+\eta^2W_{27}\in F^k`$ | The folded row $u$ |
| Columns 0 to 63 | The openings, at up to 64 positions |

There are 768 pads, each an element $z_0+\eta z_1+\eta^2z_2\in F$ made from three entries of its own. They form vectors $`\mathrm{pad}_1,\ldots,\mathrm{pad}_4`$ of lengths 64, 512, 128 and 64.

The one condition keeps the mask of $h$ from changing a sum that will be checked:

```math
\mathrm{off}(W):=\sum_{l<25}\sum_{j<3}\eta^j\,(W_{l,64+j}+w_l^{25}W_{l,67+j})=0.
```

The wallet meets it by solving for $`W_{0,64},W_{0,65},W_{0,66}`$.

To fold the rows, we pass a curve through them and the fold mask. Put

```math
W(X)=\sum_{l<25}L_l^{26}(X)W_l+L_{25}^{26}(X)M,
```

a vector of $k$ polynomials of degree at most 25. The folded row for a challenge $r\in F$ is $`W(r)=\sum_{l<28}\rho_l(r)W_l`$, where

```math
\rho(r)=\big(L_0^{26}(r),\ldots,L_{24}^{26}(r),\ L_{25}^{26}(r),\ \eta L_{25}^{26}(r),\ \eta^2L_{25}^{26}(r)\big)\in F^{28}.
```

What the wallet commits to and opens are the values of its 29 rows, read as polynomials. The *column at* $a\in D$ is $`\mathrm{col}(a)=(W_l(a))_{l\le 28}\in K^{29}`$.

### B.2 Commitments and transcript

**The wallet's tree.** The leaf digest at $a$ is a chain of five hash calls, with tweaks (leaf, step, $a$). The first key is a 256-bit salt $`\mathrm{salt}_1`$, and each later key is the previous digest. The 40 message words are $`x\Vert\mathrm{col}(a)\Vert 0^3\Vert\mathrm{salt}_2`$, with a second 256-bit salt. In the *long-salt variant*, $`\mathrm{salt}_2`$ has 448 bits and replaces the zeros. Then $e$ levels of ternary nodes, with tweaks (node, level, index), give the caps $`\mathrm{cap}_{i,j}`$ of slot $i$, for $`j<t\,n_{\mathrm{c}}`$.

All of a wallet's randomness, salts included, is expanded from a fresh 256-bit seed, used as the key under the role "wallet randomness". We call this *seeded randomness*. Theorem 4 uses true randomness instead.

**Transposition.** The aggregator hashes across wallets, two slots at a time. For each $j$, the *column chain* starts from $d=0$ and sets $`d\gets\mathsf{h}(d,\mathrm{cap}_{i,j},\mathrm{cap}_{i+1,j})`$ for $i=0,2,4,\ldots$, with tweak (column, $i/2$, $j$) and a zero digest for a missing last slot. The $`n_{\mathrm{c}}`$ results in a stratum, padded with zero digests, are the leaves of a ternary tree. A *root chain* then hashes the roots of the $t$ strata, two at a time, into the root $R$. These trees and the root chain have a tree name of their own, so wallets query no tweak above the caps. In a tweak, a point is named by its number in the list $w_0,w_1,\ldots$.

**The aggregator's oracles.** The aggregator commits to the wallets' answers in the same style. It pads a vector with zeros, cuts it into rows of length $\kappa$, and evaluates each row on $D'$. It hashes each column by an unsalted chain of fewer than 1,024 calls, and builds one ternary tree per stratum and a root chain. There are eight such *oracles* $O_0,\ldots,O_7$, each with its own tree name in the tweak. $O_0$ is over $K$ and the others are over $F$.

A committed oracle may be close to several tuples of polynomials (Section C.3). Where one must be singled out, the aggregator is asked for a value at a random point $\theta\in F^2$. For a matrix $o$ with rows $o_l$, that value is $`o[\theta]=\sum_l\theta_1^{\,l}\,o_l(\theta_2)`$.

**The transcript.** The shared challenges come from one Fiat–Shamir transcript, which the aggregator keeps. Its state and counter start at 0. *Absorbing* a 512-bit block sets the state to $\mathsf{h}(\text{state},\text{block})$ under the tweak (absorb, counter), and increments the counter. Every absorbed item is padded with zeros to whole blocks, has a length fixed by the parameters, $n$ and $G$, and holds each root in an argument of its own.

To *draw* a challenge is to squeeze, and something is absorbed between any two draws. The $i$-th squeeze is $\mathsf{h}(\text{state},0,0)$ under the tweak (squeeze, $i$, counter), whose index holds the whole counter. An element of $F$ is 192 bits of one squeeze. A position is a 64-bit piece of a squeeze, reduced modulo the size of a stratum. To grind $g$ bits is to absorb a nonce that makes $g$ fixed bits of the new state zero.

### B.3 What one wallet proves

A wallet's proof is a chain of reductions. A sumcheck reduces all the gates to three values of polynomials. Those values, and the glue, become linear equations on $W$. The linear equations become one equation on the folded row, and the folded row is checked against the opened columns.

**From gates to three values.** Index the gates of all blocks by a four-dimensional grid $D_1\times\cdots\times D_4$, where $`D_v=[w]_{d_v}`$ and $d_1,\ldots,d_4=64,256,64,32$. Four large coordinates give a sumcheck of only four rounds, which matters when each round is a trip across the network.

For $`\mathsf{M}\in\{A,B,C\}`$ and any matrix $W$, let $\hat{\mathsf{M}}(X_1,\ldots,X_4)$ have degree below $d_v$ in $X_v$. At $`(w_{\iota},w_g,w_{b_3},w_{b_4})`$ it takes the bit $`(\mathsf{M}z_b)_{g,\iota}`$ if $b$ is real, and 0 otherwise. All gates hold exactly when $\Phi=\hat{A}\hat{B}+\hat{C}$ vanishes on the grid.

A challenge $\tau\in F^{19}$ splits into parts of lengths 8, 6 and 5, whose $\mathrm{eq}$ weights form tables $\tau_2,\tau_3,\tau_4$ on $D_2,D_3,D_4$. For challenges $\zeta_1,\ldots,\zeta_4\in F$, the polynomial of round $v$ is

```math
P_v(X)=\sum_{a_{v+1}\in D_{v+1},\ldots,a_4\in D_4}\Big(\prod_{v'>v}\tau_{v'}(a_{v'})\Big)\,\Phi(\zeta_1,\ldots,\zeta_{v-1},X,a_{v+1},\ldots,a_4).
```

It has degree below $2d_v$. The rounds are linked by $`\sum_{a\in D_v}\tau_v(a)P_v(a)=P_{v-1}(\zeta_{v-1})`$ for $v\ge 2$. They end in $P_4(\zeta_4)=\Phi(\zeta)$, which needs only $\hat{A}(\zeta)$, $\hat{B}(\zeta)$ and $\hat{C}(\zeta)$.

Each $P_v$ travels as a *value vector*, and the message $`\mathsf{m}_v`$ is that vector plus $`\mathrm{pad}_v`$. For $v\ge 2$, a vector of length $2d_v$ is read as values on $`[w]_{2d_v}`$. For $v=1$, a vector of length 64 is read as values on $`w_{64},\ldots,w_{127}`$, with zeros on $D_1$. Those zeros are the wallet's assertion that the gates hold. In both cases, $\lambda_v$ is the vector of Lagrange weights that evaluates the interpolant at $\zeta_v$. We extend $\tau_v$ by zeros to the same length.

**From bits to words.** The value $\hat{\mathsf{M}}(\zeta)$ is a weighted sum of the witness's bits, but the wallet has committed to words. Lemma 4 bridges the gap: $\hat{\mathsf{M}}(\zeta)=\mathrm{fs}(\tilde{y}^{\mathsf{M}}(W))$, for 64 values $`\tilde{y}_{\nu}^{\mathsf{M}}(W)`$ that are linear in the words. To define them, give a real block $b$ the weight $`\mathrm{wt}_b=L_{b_3}^{64}(\zeta_3)L_{b_4}^{32}(\zeta_4)`$, and put

```math
\alpha_{j,\iota}^{\mathsf{M}}=\sum_{g,\iota'}L_{\iota'}^{64}(\zeta_1)L_g^{256}(\zeta_2)\mathsf{M}_{(g,\iota'),(j,\iota)},\qquad c_{j,\nu}^{\mathsf{M}}=\sum_{\iota}\alpha_{j,\iota}^{\mathsf{M}}(\beta_{\iota}^{*})^{2^{\nu}},
```

```math
\tilde{y}_{\nu}^{\mathsf{M}}(W)=\sum_{b\ge 32}\sum_j(\mathrm{wt}_b\,c_{j,\nu}^{\mathsf{M}})^{2^{-\nu}}W_{b,j}.
```

The wallet reports these values in a message $y=(y^A,y^B,y^C)\in F^{192}$.

**The linear claims.** The pads hide the links between the sumcheck's rounds. But the pads are entries of $W$, so each link is a linear equation on $W$. Given the messages $\mathsf{m}$ and $y$, here are all the *linear claims*, each with a coefficient in two challenges $\sigma,\tau'$.

- $\mathrm{off}(W)=0$ has coefficient 1.
- Glue equation number $`q<n_{\mathrm{g}}`$ has coefficient $`\sigma\tau^{\prime\,q}`$.
- For $v=2,3,4$, the link $`\mathrm{C}_v`$ says that $`\langle\tau_v,\mathrm{pad}_v\rangle+\langle\lambda_{v-1},\mathrm{pad}_{v-1}\rangle=\langle\tau_v,\mathsf{m}_v\rangle+\langle\lambda_{v-1},\mathsf{m}_{v-1}\rangle`$. It has coefficient $\sigma^v$.
- The 192 claims $`\tilde{y}_{\nu}^{\mathsf{M}}(W)=y_{\nu}^{\mathsf{M}}`$ have coefficients $\sigma^5,\ldots,\sigma^{196}$. The one for $(C,0)$ also carries the last pad, and reads $`\tilde{y}_0^C(W)+\langle\lambda_4,\mathrm{pad}_4\rangle=y_0^C`$.

Their weighted sum has the form $`\sum_{l<25}\langle W_l,\Omega_l\rangle+\mathrm{off}(W)=\mathsf{s}`$. The value $\mathsf{s}$ is affine in $(x,\mathsf{m},y)$. The matrix $\Omega\in F^{25\times k}$ is zero on columns 0 to 69 and depends only on challenges, so all wallets share it.

**From 25 rows to one.** We pass a curve through the rows of $\Omega$ too. Let $`\Omega'(X)=\sum_{l<25}L_l^{25}(X)\Omega_l`$, with entries $64+j$ and $67+j$ replaced by $\eta^j$ and $\eta^jX^{25}$ for $`j<3`$. The row polynomial is $h_W(X)=\langle W(X),\Omega'(X)\rangle$. It has degree at most 50, and

```math
\sum_{l<25}h_W(w_l)=\sum_{l<25}\langle W_l,\Omega_l\rangle+\mathrm{off}(W).
```

So its values at 25 points add up to the weighted sum, while its value at a random $r$ can be checked from the folded row $u=W(r)$ alone.

**The five equations.** Together with the multiplier test, whose multipliers are polynomials $c_l$, this leaves five equations on the messages $(z,\mathsf{m},y,h,u)$ and an opened column at $a$.

- (E1) The sumcheck ends correctly: $`\mathrm{fs}(y^A)\,\mathrm{fs}(y^B)+\mathrm{fs}(y^C)=\langle\lambda_4,\mathsf{m}_4\rangle`$.
- (E2) The row polynomial has the right sum: $`\sum_{l<25}h(w_l)=\mathsf{s}`$.
- (E3) It matches the folded row: $h(r)=\langle u,\Omega'(r)\rangle$.
- (E4) The folded row matches the column: $`u(a)=\sum_{l<28}\rho_l(r)\,\mathrm{col}(a)_l`$.
- (E5) So does the answer to the multiplier test: $`z(a)=\mathrm{col}(a)_{28}+\sum_{l<28}c_l(a)\,\mathrm{col}(a)_l`$.

### B.4 The steps

**Collecting the answers.** In each of steps 0 to 6, the aggregator commits to the concatenation of all slots' messages and absorbs the root. A slot that is silent, or sends the wrong length, contributes zeros. In steps 1 to 6 a free counter is absorbed in the same block as the root, so that the aggregator can redraw a challenge on which wallets would abort.

- **Start.** Each wallet sends $x_i$ and its caps. A slot with the wrong number of caps counts as silent, with zero digests. Absorb the parameters (including $`G_{\mathrm{max}}`$ and the relation's identifier), $n$, $`x_0,\ldots,x_{n-1}`$ and $R$.
- **Step 0 (the multiplier test).** Draw a seed. Using it as the key, under the role "multiplier expansion", expand it to $`c_0,\ldots,c_{27}\in K[X]`$ of degree at most $s$. For full multipliers, expand all $28(s+1)$ coefficients. For seeded multipliers, expand $2(s+1)$ words $\upsilon_j,\vartheta_j$ and put $`c_l=\sum_{j\le s}\upsilon_j\vartheta_j^{\,l}\chi_j`$, with $0^0=1$. The wallet sends $`z=W_{28}+\sum_{l<28}c_lW_l\in K^{k+s}`$. Commit $O_0$, draw $\theta^0\in F^2$ and absorb $\phi^0=O_0[\theta^0]$.
- **Steps 1 to 4 (the sumcheck).** Draw $\tau$ in step 1, and $`\zeta_{v-1}`$ in each later step $v$. The wallet sends $`\mathsf{m}_v`$. Commit $O_v$.
- **Step 5 (the three values).** Draw $\zeta_4$. The wallet now makes two tests, which ensure that its dummies will hide $y$. The *span test* asks that the weights $`\mathrm{wt}_b`$ span $F$ over $`\mathbb{F}_2`$, and the *coefficient test* that $`c_{j_{\mathsf{M}},\nu}^{\mathsf{M}}\ne 0`$ for all $\mathsf{M}$ and $\nu$. The wallet aborts if either fails, and otherwise sends the $y$ that makes the 192 claims true. Commit $O_5$.
- **Step 6 (the row polynomial).** Draw $\sigma,\tau'$. The wallet sends the values of $h=h_W$ on $`[w]_{51}`$. Commit $O_6$.
- **Step 7 (the folded row).** Draw $r$. The wallet aborts if $`r\in[w]_{25}`$, since $W(r)$ would then be a bare row of its witness. Otherwise it sends $u=W(r)\in F^k$.

**Choosing the slots and opening.** One false answer could spoil a group, or the whole batch, so the aggregator first checks each wallet for itself.

- **Admission** (optional, and not part of the proof). After step 7 has closed for all slots, the aggregator picks three uniform positions with private randomness and asks for openings. It *admits* a slot if all lengths are right, the paths lead to its caps, and (E1) to (E5) hold. It keeps one such slot per statement. If it skips these openings, it still checks the lengths and (E1) to (E3).
- **Step 8 (groups and positions).** Absorb $G$, with $`1\le G\le G_{\mathrm{max}}`$, and an assignment of admitted slots to groups $`\Gamma_0,\ldots,\Gamma_{G-1}`$. Absorb the values $`\mathsf{a}_i=\mathrm{fs}(y_i^A)`$ and $`\mathsf{b}_i=\mathrm{fs}(y_i^B)`$. Draw $\xi\in F^{\bar{n}}$, put $\gamma_i=\mathrm{eq}(\xi,i)$, and add each group's folded rows into $`U_g=\sum_{i\in\Gamma_g}\gamma_iu_i`$. Commit $`O_7=(U_g)_{g<G}`$, draw $\theta^7$ and absorb $\phi^7=O_7[\theta^7]$. Grind $`\mathsf{g}_0(G)`$ bits, and draw one position $a_q$ in each stratum of $D$. For each position, each wallet sends its column, its salts and the path to its cap.

With seeded multipliers, a group may hold at most one slot. An honest aggregator assigns every admitted slot, if the limits on groups allow. It chooses groups of equal size uniformly, with private randomness, and does not tell the wallets.

**Proving the checks.** The aggregator finishes alone. Of the five equations only (E1) is not linear in the messages, and this is why its two factors $`\mathsf{a}_i`$ and $`\mathsf{b}_i`$ are in the proof: the verifier can multiply them itself. What remains is linear in the oracles, once $\mathrm{fs}$ is handled as in Lemma 4, and one more sumcheck proves it.

- **Step 9 (the batch claims).** A group is *live* if every member's openings have the right lengths and paths and satisfy (E4) and (E5). A slot is live if its group is, and *dead* otherwise. Absorb the set of live groups. Draw $\mu$ and $\xi'$, and put $`\gamma'_i=\mathrm{eq}(\xi',i)`$ and $(\mu_A,\mu_B,\mu_C)=(1,\mu,\mu^2)$. Absorb the vector $V\in F^{64}$ that (K1) defines below. Draw $\delta_0,\delta_1$.
- **Step 10 (folding the oracles).** Let $o$ stack the rows of all eight oracles, with zero rows up to a power of two $2^J$. The claims below, weighted as shown, add up to one claim $`\langle o,\Psi^0\rangle=\mathrm{val}_0`$. Each round $j=1,\ldots,J$ halves both matrices. Absorb two elements that define $H_j$, of degree at most 2, with $`H_j(0)+H_j(1)=\mathrm{val}_{j-1}`$. Draw $r_j$, set $`\mathrm{val}_j=H_j(r_j)`$, and replace rows $2l$ and $2l+1$ of each matrix by $`(1+r_j)\cdot\text{row}_{2l}+r_j\cdot\text{row}_{2l+1}`$, which turns $\Psi^{j-1}$ into $\Psi^j$. The honest $H_j(X)$ is the inner product of the two matrices folded at $X$. Finally absorb the one remaining row $f\in F^{\kappa}$ of $o$, grind $`\mathsf{g}_1`$ bits, draw one position in each stratum of $D'$, and open all eight oracles there.

In the claims, sums run over the live slots $i$, and $`\mathrm{col}_i`$ is the opened column of slot $i$. Each claim is an $F$-linear equation in the entries of $o$, with public coefficients.

| Claim | What it checks | Equation | Weight |
|-|-|-|-|
| (K1), for $`\nu<64`$ | (E1), with the verifier's check on $V$ | $`V_{\nu}=\sum_i\sum_{\mathsf{M}}(\gamma'_i\mu_{\mathsf{M}})^{2^{-\nu}}y_{i,\nu}^{\mathsf{M}}`$, plus $`\sum_i\gamma'_i\mu^2\langle\lambda_4,\mathsf{m}_{4,i}\rangle`$ when $\nu=0$ | $\delta_0^{\nu}$ |
| (K2) | (E2) | The $\gamma'$-weighted sum of (E2) | $\delta_0^{64}$ |
| (K3) | The values that single out $O_7$ and $O_0$ | $O_7[\theta^7]=\phi^7$ and $O_0[\theta^0]=\phi^0$ | $\delta_0^{65}$ and $\delta_0^{66}$ |
| (K4), for $`q<t`$ | (E5) | The $\gamma'$-weighted sum of (E5) at $a_q$ | $\delta_0^{67+q}$ |
| (K5), for live $g$ | (E3), by group | $`\langle U_g,\Omega'(r)\rangle=\sum_{i\in\Gamma_g}\gamma_ih_i(r)`$ | $\delta_1^{g+1}\delta_0^{66}$ |
| (K6), for live $g$ and $`q<t`$ | (E4), by group | $`U_g(a_q)=\sum_{i\in\Gamma_g}\gamma_i\sum_{l<28}\rho_l(r)\,\mathrm{col}_i(a_q)_l`$ | $\delta_1^{g+1}\delta_0^{67+q}$ |

**Retry** (optional). If some admitted slots were not live, the aggregator returns to its state before step 8. It runs steps 8 to 10 again for all of them, or for $`G_{\mathrm{max}}`$ of them if there are more, each in a group of its own. The result is a second proof.

**The verifier** outputs the $x_i$ of the live slots if all of these checks pass.

1. All lengths are right, $1\le n\le 2048$ and $`1\le G\le G_{\mathrm{max}}`$. With seeded multipliers, no group has more than one slot.
2. When the transcript is replayed, both grinding nonces pass.
3. The openings lead to $R$. At each $a_q$ the verifier recomputes every live slot's leaf and $e$ nodes, takes every other slot's cap from the proof, and recomputes the column chain and the shared path.
4. $`\mathrm{fs}(V)=\sum_i\gamma'_i(\mathsf{a}_i+\mu\mathsf{b}_i+\mu^2\mathsf{a}_i\mathsf{b}_i)`$, summed over the live slots.
5. $`\langle f,\Psi^J\rangle=\mathrm{val}_J`$.
6. The oracles' openings lead to their eight roots, and at each position drawn in $D'$, the value of $f$ equals the fold of the opened columns.

**The wallet's rules.** The masks can be used only once. So the wallet answers steps 0 to 7 once each, in order, and only for challenges of exactly the right length. A refused message changes no state, and an abort is final. The wallet opens only after step 7, and at no more than 64 positions in total. A restart uses a fresh seed.

To see what a second answer would cost our protocol, suppose that a wallet answers step 0 for two random seeds, and also sends $u$. In the sum $z+z'$ the test mask cancels, and $u$ eliminates the fold mask. This leaves $k+s$ linear equations over $K$ on rows 0 to 24. The only masks in those rows are 6,400 free entries and 6,048 dummies, so more than 6,000 equations remain on the witness itself.

## C. Algebraic lemmas

A malicious prover may commit to any functions at all, and soundness depends on finding polynomials behind them. We do this with the multiplier test for the wallets' rows, where every position is paid for once per wallet. For the aggregator's oracles we use the usual analysis at the Johnson radius, which handles any agreement somewhat above $\sqrt{N'\kappa}$ points.

### C.1 Two results on correlated agreement

*Correlated agreement* says that if a random combination of functions is close to a low-degree polynomial with more than tiny probability, then all of them are close to such polynomials, on one common set of points. The first form, for the unique-decoding radius, is Theorem 6.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654)

**Fact 1 (unique decoding).** Let $E\subseteq F$, $2s\le|E|-k$ and $v_0,\ldots,v_d:E\to F$. If $\sum_lr^lv_l$ is within $s$ of a polynomial of degree below $k$ for more than $d|E|$ values of $r$, then $(v_0,\ldots,v_d)$ is within $s$ of a tuple of such polynomials.

The same holds for our combination $\sum_lL_l^{d+1}(r)v_l$, because the change between the two bases is invertible and acts column by column.

The second form, for the Johnson radius, is Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). Part 2 of the theorem in our [short proof of mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md) gives the same bound.

**Fact 2 (the Johnson radius).** Let $2\le\kappa\le N'-1$ and $\varrho=(\kappa-1)/N'$, and let $\Theta$ be an integer with $\varsigma=\Theta/N'-\sqrt{\varrho}>0$. Put $m_0=\max(\lceil\sqrt{\varrho}/(2\varsigma)\rceil,3)$ and $\mathcal{N}=\frac{8}{3}N'(m_0+\frac{1}{2})^3/\varrho$. For all $v,v':D'\to F$, at most $\mathcal{N}$ values of $r$ admit a set $S$ of at least $\Theta$ points on which $v+rv'$ equals a polynomial of degree below $\kappa$ while $v$ or $v'$ does not.

### C.2 The polynomial-multiplier test

Consider scalar multipliers first. Fix $k+1$ points on which some row is not a polynomial of degree below $k$. A random combination of the rows is such a polynomial there with probability at most $1/|K|$, since that is one linear condition on the multipliers. But the prover can choose among $\binom{N}{k+1}$ sets of points, far too many for a union bound.

Now let the multipliers be polynomials of degree at most $s$. The answer grows only from $k$ coefficients to $k+s$, while a set of $k+2s+1$ points can impose $s+1$ independent conditions. With $s=2350$, all of them hold with probability $2^{-150{,}464}$. There are fewer than $2^{147{,}400}$ such sets, so the union bound goes through.

The conditions are not always independent. Suppose that a row is a polynomial except at one point $a$. Any multiplier that vanishes at $a$ hides the error, and that is a single condition. More generally, a row may be a fraction, with a numerator of degree below $k+s$ and a denominator $p$ of degree at most $s$, which the multiplier $p$ clears.

Lemma 1 says that, except with tiny probability at our parameters, nothing worse happens. If the test passes on more than $k+2s$ points, then every scalar combination of the rows is such a fraction there. If the combination also agrees with a polynomial of degree below $k$ on $k+s$ of those points, then the two agree wherever the test passes, with at most $s$ exceptions. That is close enough for Fact 1.

The test comes from [Ligero with polynomial challenges](../short-proofs/ligero-polynomial-challenges.md), and we [study it in general](../short-proofs/reed-solomon-polynomial-multipliers.md) elsewhere. A batch needs one thing more. To add the folded rows of a group, we need the same denominator for all its wallets. In the lemma, $`v_{i,l}`$ is whatever slot $i$ has committed to as row $l$, and $E_i$ is the set where it would pass (E5).

**Lemma 1 (a common denominator).** Fix functions $`v_{i,l}:D\to K`$ for $`i<n`$ and $l\le 28$. Let $c$ be uniform in $`\mathcal{C}=(K[X]_{\le s})^{28}`$. For $z_i\in K[X]$ of degree below $k+s$ and a set $\Gamma$ of slots, put

```math
E_i=\Big\{a\in D:z_i(a)=v_{i,28}(a)+\sum_{l<28}c_l(a)v_{i,l}(a)\Big\},\qquad E_{\Gamma}=\bigcap_{i\in\Gamma}E_i.
```

Except with probability

```math
\varepsilon_{\mathrm{pin}}=2^n\binom{N}{k+2s+1}|K|^{-(s+1)},
```

the following holds for every $\Gamma$, every $(z_i)$ with $`|E_{\Gamma}|>k+2s`$ and every nonzero $\rho\in F^{28}$, where $`g_i=\sum_{l<28}\rho_lv_{i,l}`$.

- (a) In $F[X]$ there are $p\ne 0$ of degree at most $s$, and $`\tilde{g}_i`$ of degree below $k+s$, with $`pg_i=\tilde{g}_i`$ on $`E_{\Gamma}`$ for all $i\in\Gamma$.
- (b) Take any such $p$ and $`\tilde{g}_i`$, any $\gamma\in F^{\Gamma}$, and any $U$ of degree below $k$ that agrees with $g=\sum_i\gamma_ig_i$ on at least $k+s$ points of $`E_{\Gamma}`$. Then $`pU=\sum_i\gamma_i\tilde{g}_i`$, and $U$ is within $s$ of $g$ on $`E_{\Gamma}`$.

*Proof.* For $S\subseteq D$, let $`\mathcal{V}_{\Gamma}(S)`$ be the $K$-space of those $c'\in\mathcal{C}$ for which every $`\sum_lc'_lv_{i,l}`$ with $i\in\Gamma$ equals a polynomial of degree below $k+s$ on $S$. It shrinks as $S$ grows, and its codimension counts the independent conditions that $S$ imposes.

*Step 1: except with probability $`\varepsilon_{\mathrm{pin}}`$, every $`E=E_{\Gamma}`$ as above has $`\mathrm{codim}\,\mathcal{V}_{\Gamma}(E)\le s`$.* Suppose that the codimension exceeds $s$. We look for a small subset that shows this, starting from any $S_0\subset E$ with $k+s$ points. If $S_0\subseteq S\subseteq E$ and $S$ has codimension at most $s$, then some $c'$ lies in $`\mathcal{V}_{\Gamma}(S)`$ and not in $`\mathcal{V}_{\Gamma}(E)`$. Its polynomials are determined by $S_0$, and one of them fails at some $a\in E$. So $`c'\notin\mathcal{V}_{\Gamma}(S\cup\{a\})`$, and adding $a$ raises the codimension. After at most $s+1$ additions it exceeds $s$. Pad $S$ inside $E$ to exactly $k+2s+1$ points.

Now $c$ lies in the set of $c'$ for which every $`v_{i,28}+\sum_lc'_lv_{i,l}`$ with $i\in\Gamma$ has degree below $k+s$ on $S$. This set depends only on $(\Gamma,S)$ and is a coset of $`\mathcal{V}_{\Gamma}(S)`$, so it has density at most $|K|^{-(s+1)}$. A union bound over $(\Gamma,S)$ ends the step.

*Step 2: part (a).* A $K$-basis of $`\mathcal{V}_{\Gamma}(E)`$ stays independent over $F$. So its $F$-span has codimension at most $s$ in $`(F[X]_{\le s})^{28}`$, and each element of the span has the defining property, with polynomials over $F$. The space $`\{(p\rho_l)_l:\deg p\le s\}`$ has dimension $s+1$, so it meets the span in a nonzero element. That element gives $p$.

*Step 3: part (b).* The polynomial $`pU+\sum_i\gamma_i\tilde{g}_i`$ has degree below $k+s$ and equals $p\cdot(U+g)$ on $E$. It has $k+s$ zeros, so it is zero. Hence $U=g$ on $E$ outside the at most $s$ roots of $p$. ∎

Step 2 uses one $\rho$ for the whole group, so its wallets must fold with the same challenge $r$.

With groups of one, the multipliers can be made from 2 random words per degree in place of 28. Passing the test is no longer a linear condition on those words, so the proof follows the rank of a matrix as they are drawn.

**Lemma 2 (seeded multipliers).** Let $`c_l=\sum_{j\le s}\upsilon_j\vartheta_j^{\,l}\chi_j`$, with $\upsilon_j,\vartheta_j$ uniform in $K$. Except with probability

```math
\varepsilon'_{\mathrm{pin}}=n\binom{N}{k+2s+1}(28/|K|)^{s+1},
```

statements (a) and (b) of Lemma 1 hold for all $`\Gamma=\{i\}`$.

*Proof.* Part (b) follows from (a) by Step 3, so we prove (a). Put $d=k+2s+1$, and fix $i$ and a set $S\subseteq D$ of $d$ points. For a function $g$, let

```math
\mathrm{lc}(g)=\sum_{a\in S}g(a)\Big/\prod_{a'\in S\setminus\{a\}}(a+a')
```

be the coefficient of $X^{d-1}$ in its interpolant on $S$. Then $g$ has degree below $k+s$ on $S$ exactly when $\mathrm{lc}(X^{j'}g)=0$ for all $j'\le s$, since an interpolant of degree $d-1-j'$ has that value as its leading coefficient.

Let $`\mathsf{Z}_l`$ be the square matrix over $K$ with entries $`\mathrm{lc}(\chi_jX^{j'}v_{i,l})`$, for $j,j'\le s$. For $p=\sum_jp_j\chi_j$, the function $pg_i$ has degree below $k+s$ on $S$ exactly when the row vector $(p_j)$ times $`\sum_l\rho_l\mathsf{Z}_l`$ is zero. Call $(i,S)$ *rigid* if this matrix is invertible for some $\rho\in F^{28}$, that is, if some combination of the rows has no denominator on $S$.

*A failure of (a) gives a rigid set inside $E_i$.* The equations $p(a)g_i(a)=\tilde{g}(a)$, for $a\in E_i$, are linear in the $d$ coefficients of $p$ and $\tilde{g}$, and $p=0$ forces $\tilde{g}=0$. If (a) fails, only zero solves them, so some $d$ of the equations have rank $d$. Their points form a set $S\subseteq E_i$ with no nonzero $p$, so $(i,S)$ is rigid.

*A rigid set is rarely inside $E_i$.* For vectors $\rho^0,\ldots,\rho^s\in F^{28}$, let $\mathsf{Z}(\rho^0,\ldots,\rho^s)$ be the matrix whose row $j$ is row $j$ of $`\sum_l\rho_l^j\mathsf{Z}_l`$. Put $\hat{\vartheta}=(1,\vartheta,\ldots,\vartheta^{27})$. If $S\subseteq E_i$ for some $z_i$, then $`\upsilon\cdot\mathsf{Z}(\hat{\vartheta}_0,\ldots,\hat{\vartheta}_s)`$ equals the fixed vector $`(\mathrm{lc}(X^{j'}v_{i,28}))_{j'}`$. Given the $\vartheta_j$, this has probability at most $|K|^{-\mathrm{rank}}$, where the rank of the matrix is the same over $K$ and over $F$.

To bound the rank, draw the $\vartheta_j$ one at a time. Let $`\mathrm{rk}_j`$ be the largest rank of $`\mathsf{Z}(\hat{\vartheta}_0,\ldots,\hat{\vartheta}_{j-1},\rho^j,\ldots,\rho^s)`$ over the vectors that are still free. Then $`\mathrm{rk}_0=s+1`$ by rigidity, and $`\mathrm{rk}_{s+1}`$ is the rank that we want. Fix vectors that attain $`\mathrm{rk}_j`$, and a nonzero minor of that size. As a function of $\rho^j$, the minor is a nonzero constant or a nonzero linear form, so at $`\hat{\vartheta}_j`$ it is a nonzero polynomial of degree at most 27 in $\vartheta_j$. Hence $`\mathrm{rk}_{j+1}=\mathrm{rk}_j`$ for all but 27 values of $\vartheta_j$. At those values the rank falls by at most 1, since only one row changes.

Given $`\vartheta_0,\ldots,\vartheta_{j-1}`$, the mean of $`|K|^{\mathrm{rk}_j-\mathrm{rk}_{j+1}}`$ is therefore at most 28. So the mean of $`|K|^{-\mathrm{rk}_{s+1}}`$ is at most $(28/|K|)^{s+1}$, and a union bound over $(i,S)$ ends the proof. ∎

These seeds come from [the seeded form of the test](../short-proofs/seeded-polynomial-pin.md). When the multipliers are seeded, "Lemma 1" below means Lemma 2. It is then needed only for single slots, because the verifier rejects the larger groups that Lemma 2 does not cover.

### C.3 Lists and folds of the aggregator's oracles

At the Johnson radius an oracle may be close to several tuples of polynomials. But there are few of them, and folding rarely creates a new one.

For a stack $Y$ of functions on $D'$, the *list* $\Lambda(Y)$ is the set of tuples of polynomials over $F$, of degree below $\kappa$, that equal $Y$ in all rows on at least $\Theta$ points. Take $\kappa$ and $\Theta$ as in Fact 2, so that $\Theta^2>N'(\kappa-1)$ and hence $\Theta\ge\kappa$. Dropping rows maps lists into lists. By interpolation, a zero row of $Y$ is zero in every member, and a $K$-valued row is over $K$ in every member.

**Lemma 3 (lists and folds).**

- (a) $|\Lambda(Y)|\le\ell:=\lfloor N'(\Theta-\kappa+1)/(\Theta^2-N'(\kappa-1))\rfloor$.
- (b) Let $Y$ and $Y'$ have the same number of rows. For all but $\mathcal{N}$ values of $r$, every member of $\Lambda((1+r)Y+rY')$ equals $(1+r)o+ro'$ for some $(o,o')\in\Lambda(Y,Y')$.

*Proof.* (a) This is the Johnson bound. Take $\ell'$ members, and an agreement set of exactly $\Theta$ points for each. Two members differ in some row, so their sets meet in at most $\kappa-1$ points. If $n_a$ of the sets contain $a$, Cauchy–Schwarz gives $(\ell'\Theta)^2\le N'\sum_an_a^2\le N'\ell'(\Theta+(\ell'-1)(\kappa-1))$. Rearranging gives $\ell'\le\ell$.

(b) We follow Lemma 7.6 of Dao, Kominers and Thaler, which finds one combination of the rows that keeps every bad challenge bad. Let there be $d$ rows, and write the fold as $Y+rY''$ with $Y''=Y+Y'$. Call $r$ *bad* if, on some set $S_r$ of at least $\Theta$ points, all rows of the fold are polynomials of degree below $\kappa$ and some row of $Y$ or $Y''$ is not. For bad $r$, the $\psi\in F^d$ for which both $\psi\cdot Y$ and $\psi\cdot Y''$ are such polynomials on $S_r$ form a proper subspace. At most $|F|$ proper subspaces cover at most $`1+|F|(|F|^{d-1}-1)<|F|^d`$ vectors, so one $\psi$ avoids them all. Fact 2, applied to $(\psi\cdot Y,\psi\cdot Y'')$, then counts every bad $r$.

Suppose that $r$ is not bad, and that a member has agreement set $S$. Then all rows of $Y$ and $Y'$ are polynomials of degree below $\kappa$ on $S$, which gives $(o,o')$. Its fold equals the member on $\Theta\ge\kappa$ points, and so everywhere. ∎

### C.4 From bits to words

A bit of a word is not $K$-linear in the word, but it is a sum of terms that become linear when we undo some squarings. In $\mathrm{GF}(4)$, for example, a bit of $z$ is $\beta z+(\beta z)^2$. A weighted sum of the bits of many elements $z_j$ therefore has the form $`\sum_jc_jz_j+\sum_jc'_jz_j^2`$. The first sum is linear, and the second is the square of the linear sum $`\sum_j\sqrt{c'_j}\,z_j`$. With 64-bit words there are 64 such sums. This is a form of the *ring switching* of [Diamond and Posen](https://eprint.iacr.org/2024/504).

**Lemma 4 (ring switch).** For every $W\in K^{25\times k}$ and $`\mathsf{M}\in\{A,B,C\}`$, we have $\hat{\mathsf{M}}(\zeta)=\mathrm{fs}(\tilde{y}^{\mathsf{M}}(W))$.

*Proof.* By Lagrange interpolation and linearity, $`\hat{\mathsf{M}}(\zeta)=\sum_{b\ge 32}\mathrm{wt}_b\sum_{j,\iota}\alpha_{j,\iota}^{\mathsf{M}}\mathrm{Tr}(\beta_{\iota}^{*}W_{b,j})`$. Expanding $`\mathrm{Tr}(z)=\sum_{\nu<64}z^{2^{\nu}}`$ gives $`\sum_{\nu}\sum_{b,j}\mathrm{wt}_b\,c_{j,\nu}^{\mathsf{M}}W_{b,j}^{2^{\nu}}`$. The inner sum is $`(\tilde{y}_{\nu}^{\mathsf{M}})^{2^{\nu}}`$, because squaring is additive and multiplicative. ∎

**Lemma 5 (honest messages).** For all challenges, an honest wallet's messages make all linear claims true and satisfy (E1) to (E5).

*Proof.* $\Phi$ vanishes on the grid, so $P_1$ vanishes on $D_1$ and is the interpolant of its value vector. The link $`\mathrm{C}_v`$ says that $`\langle\tau_v,P_v\rangle=P_{v-1}(\zeta_{v-1})`$, which holds. The claims on $\mathrm{off}(W)$, the glue and $y$ hold by construction, so (E2) follows from the formula for the sum of $h_W$. By Lemma 4, the left side of (E1) is $`\Phi(\zeta)+\langle\lambda_4,\mathrm{pad}_4\rangle`$, which is the right side. (E3), (E4) and (E5) restate the definitions of $h$, $u$ and $z$. ∎

### C.5 What Lean checks

The [Lean file](../../lean/recursion/shared-challenge-batch-proofs) proves Lemma 1, as `common_denominator` for part (a) and `den_agreement` for part (b), and Lemma 7 for a fixed number of messages and a deterministic challenger. It also proves the bound of Lemma 3(a) for the agreement sets, the values $\ell=59$ and $`\varepsilon_{\mathrm{pin}}<2^{-1048}`$ at our parameters, the trace expansion in Lemma 4, the inequality of means in item 8 of Theorem 1, and the decomposition of the mask in Lemma 6(iii). (In its names, and in the code, "pin" means the multiplier test.) The rest, including Lemma 2 and the four theorems, is proved on paper.

## D. Knowledge soundness

The extractor has little to do. It reads a wallet's columns off the queries that built its tree, keeps the points where they pass the multiplier test, and decodes. The work is in showing that, for an accepted slot, what comes out is a valid witness.

We do this one challenge at a time. Each challenge has a small *exceptional set* of values that could let a false claim slip through. If none is hit, we can start at the verifier's last check and reason backward, from the aggregator's claims to each group, from the group to each wallet, and through the wallet's sumcheck to its gates. Section D.1 does this with ideal commitments. Section D.2 restores the hashes, and there each query gives the adversary one more try at an exceptional challenge.

### D.1 The protocol with ideal oracles

In the *ideal protocol*, the prover first fixes $n$, the statements $x_i$, and arbitrary functions $`v_{i,l}:D\to K`$ that stand for the wallets' rows. Each $O_j$ is an arbitrary stack of functions on $D'$. The verifier reads columns directly, and makes its challenges from uniform bits. The outcome of grinding and the positions after it form one challenge.

A malicious prover need not have any messages or matrices in mind, so we define them from what it has committed to.

- **The messages.** Put $\Lambda_j=\Lambda(O_0,\ldots,O_j)$. We read a member $o$ as the messages $`z_i,\mathsf{m}_{v,i},y_i,h_i,U_g`$, as far as its rows go. By Lemma 3(a) there are at most $\ell$ such readings.
- **Where the multiplier test passes.** If exactly one member of $\Lambda_0$ has $o[\theta^0]=\phi^0$, call its messages $`z_i^{*}`$, and use them to define $E_i$ as in Lemma 1. Otherwise put $E_i=\emptyset$.
- **The wallet's matrix.** If $|E_i|>k+2s$, and $`(v_{i,0},\ldots,v_{i,27})`$ is within $s$ of a tuple of polynomials of degree below $k$ on $E_i$, call this tuple $`W_i^{*}`$. It is unique, because two such tuples agree on more than $k$ points, and it is over $K$ by interpolation.
- **What the wallet should have sent.** When $`W_i^{*}`$ is defined, let $`P_v^{*}`$ and $`h^{*}`$ be its polynomials from Section B.3. What the wallet did send in the sumcheck, according to $o$, is the interpolant $P_v^o$ of $`\mathsf{m}_{v,i}+\mathrm{pad}_v(W_i^{*})`$.
- **Where a group passes.** Put $`g_i=\sum_{l<28}\rho_l(r)v_{i,l}`$. Here $\rho(r)\ne 0$, because the Lagrange values sum to 1. If exactly one of the $O_7$-parts of members of $\Lambda_7$ has the value $\phi^7$ at $\theta^7$, call it $`(U_g^{*})`$ and put $`S_g=\{a\in E_{\Gamma_g}:U_g^{*}(a)=\sum_{i\in\Gamma_g}\gamma_ig_i(a)\}`$.

Slot $i$ is *bad* if $`W_i^{*}`$ is undefined, or if its real blocks are not a valid witness for $x_i$.

**Theorem 1 (round-by-round soundness).** Take $\Theta$ and $\mathcal{N}$ as in Fact 2, and let $`n_{\mathrm{r}}`$ be the larger of the row counts of $O_0$ and $O_7$. Let every stratum have fewer than $2^{16}$ points, so that $\omega=1+2^{-48}$ bounds the bias of a position. In the ideal protocol, each challenge has an exceptional set that depends only on the transcript before it, and that it hits with at most the probability in the table. If no challenge is exceptional and the verifier accepts, then no live slot is bad.

| Item | Challenge | Probability | Bits, at the parameters of Section G |
|-|-|-|-|
| 1 | The multipliers | $`\varepsilon_{\mathrm{pin}}`$, or $`\varepsilon'_{\mathrm{pin}}`$ if seeded | 1,048, or 451 if seeded |
| 2 | $\theta^0$; $\theta^7$ | $`\binom{\ell}{2}(n_{\mathrm{r}}+\kappa)/\vert F\vert`$ | 167.0 |
| 3 | $\tau$ | $19n/\vert F\vert$ | 176.7 |
| 4 | Each $\zeta_v$ | $2d_vn\ell/\vert F\vert$ | 166.1 |
| 5 | $(\sigma,\tau')$ | $`\max(196,n_{\mathrm{g}})\,n\ell/\vert F\vert`$ | 161.5 |
| 6 | $r$ | $n(50\ell+25N)/\vert F\vert$ | 156.4 |
| 7 | $\xi$ | $`G_{\mathrm{max}}\bar{n}\ell/\vert F\vert`$ | 175.6 |
| 8 | Positions in $D$ | $`2^{-\mathsf{g}_{*}}(\omega(k+2s)/N)^t`$ | 128.2, or 128.7 if seeded |
| 9 | $(\mu,\xi')$ | $(\bar{n}+2)\ell/\vert F\vert$ | 182.4 |
| 10 | $(\delta_0,\delta_1)$ | $`(66+t+G_{\mathrm{max}})\ell/\vert F\vert`$ | 178.3 |
| 11 | Each $r_j$ | $(\mathcal{N}+2\ell)/\vert F\vert$ | 155.0 |
| 12 | Positions in $D'$ | $`2^{-\mathsf{g}_1}(\omega\Theta/N')^{t'}`$ | 128.1 |

*Proof.* We first define the exceptional sets. Most of them say that a nonzero polynomial vanishes at the challenge. Their bounds then come from the Schwartz–Zippel lemma, with a union over slots and readings.

1. The multipliers are exceptional if Lemma 1 fails.
2. $\theta^0$ is exceptional if two different members of $\Lambda_0$ have the same value there, and $\theta^7$ if two different $O_7$-parts of $\Lambda_7$ do. The difference is a nonzero polynomial in $\theta$ of degree below $`n_{\mathrm{r}}+\kappa`$.
3. $\tau$ is exceptional if some $`W_i^{*}`$ violates a gate, yet $`P_1^{*}`$ vanishes on $D_1$. At the first coordinate of a violated gate, $`P_1^{*}`$ is a nonzero combination of $\mathrm{eq}$ polynomials in $\tau$.
4. $\zeta_v$ is exceptional if, for some $i$ and $o\in\Lambda_v$, the polynomials $P_v^o$ and $`P_v^{*}`$ differ but agree at $\zeta_v$.
5. $(\sigma,\tau')$ is exceptional if, for some $i$ and $o\in\Lambda_5$, a linear claim on $`W_i^{*}`$ is false but the weighted sum is true. The coefficients are distinct monomials.
6. $r$ is exceptional if, for some $i$ and $o\in\Lambda_6$, the polynomials $h_i$ and $`h^{*}`$ differ but agree at $r$. It is also exceptional if some slot has $|E_i|>k+2s$ and no $`W_i^{*}`$, yet $g_i$ is within $s$ of a polynomial of degree below $k$ on $E_i$. Now $g_i$ is the Lagrange combination of the 26 functions $`v_{i,0},\ldots,v_{i,24}`$ and $`v_{i,25}+\eta v_{i,26}+\eta^2v_{i,27}`$. If there were more than $25|E_i|$ such $r$, Fact 1 would give 26 polynomials, and splitting the last into its coordinates over $K$ would define $`W_i^{*}`$.
7. $\xi$ is exceptional if it lets the members of a group cancel each other's faults. For each nonempty group $\Gamma$ with $`|E_{\Gamma}|>k+2s`$, fix the first $p$ and $`\tilde{g}_i`$ as in Lemma 1(a), if any exist. Let $`\mathcal{P}=\{pU:\deg U<k\}`$, the numerators for which the fraction is really a polynomial of degree below $k$. There are two cases.
   - (i) Some $`\tilde{g}_i`$ is outside $\mathcal{P}$. Then $\xi$ is exceptional if $`\sum_i\gamma_i\tilde{g}_i\in\mathcal{P}`$. A linear functional that vanishes on $\mathcal{P}$, and not on that $`\tilde{g}_i`$, turns this into a zero of a nonzero polynomial of degree at most $\bar{n}$.
   - (ii) $`\tilde{g}_i=pu'_i`$ with $`\deg u'_i<k`$, for all $i\in\Gamma$. Then $`u'_i`$ serves as the wallet's folded row, and $`\Delta_i=\langle u'_i,\Omega'(r)\rangle+h_i(r)`$ is its error in (E3). Here $\xi$ is exceptional if, for some $o\in\Lambda_6$, the $\Delta_i$ are not all zero but $\sum_i\gamma_i\Delta_i=0$.
8. The positions in $D$ are exceptional if the grinding passes and all $a_q$ lie in one $S_g$ with $|S_g|\le k+2s$. If $S_g$ has $n_q$ points in stratum $q$, this has probability at most $`2^{-\mathsf{g}_0(G)}\prod_q(\omega\,n_qt/N)`$. By the inequality of arithmetic and geometric means, the product is at most $(\omega\sum_qn_q/N)^t$. The extra grinding pays for the union over groups, since $G$ is fixed before this challenge and $`G\,2^{-\mathsf{g}_0(G)}\le 2^{-\mathsf{g}_{*}}`$.
9. For $o\in\Lambda_7$, form the sum over live slots $`\Xi=\sum_i\gamma'_i\big((\mathsf{a}_i+\mathrm{fs}(y_i^A))+\mu(\mathsf{b}_i+\mathrm{fs}(y_i^B))+\mu^2(\mathsf{a}_i\mathsf{b}_i+\mathrm{fs}(y_i^C)+\langle\lambda_4,\mathsf{m}_{4,i}\rangle)\big)`$. It and the errors in (K2) and (K4) are polynomials in $(\mu,\xi')$ of degree at most $\bar{n}+2$. The challenge is exceptional if, for some $o$, the first nonzero one among them vanishes there.
10. $(\delta_0,\delta_1)$ is exceptional if, for some $o\in\Lambda_7$, one of (K1) to (K6) is false but the weighted sum is true. The weights are distinct monomials.
11. Let $Y^j$ be the stack of committed functions after $j$ folds. Then $r_j$ is exceptional if it is among the exceptions of Lemma 3(b) for the even and odd rows of $Y^{j-1}$. It is also exceptional if, for some $o\in\Lambda(Y^{j-1})$, the honest round polynomial $H^o$ differs from $H_j$ but agrees with it at $r_j$.
12. The positions in $D'$ are exceptional if the grinding passes and $f=Y^J$ at all of them, although $f\notin\Lambda(Y^J)$. The bound follows as in item 8.

Now suppose that no challenge is exceptional and that the verifier accepts.

*Step 1: one reading of the oracles satisfies all the claims.* By item 12, $f\in\Lambda(Y^J)$, and the verifier has checked that $`\langle f,\Psi^J\rangle=\mathrm{val}_J`$. We undo the folds one at a time. Suppose that $o'\in\Lambda(Y^j)$ has $`\langle o',\Psi^j\rangle=\mathrm{val}_j`$. By item 11 it is the fold of some $o\in\Lambda(Y^{j-1})$, so $H^o(r_j)=\langle o',\Psi^j\rangle=H_j(r_j)$. By item 11 again $H^o=H_j$, and so $`\langle o,\Psi^{j-1}\rangle=H^o(0)+H^o(1)=\mathrm{val}_{j-1}`$.

We end with an $o\in\Lambda_7$ that satisfies the weighted sum, and by item 10 all of (K1) to (K6). Fix this $o$. Its prefixes lie in $\Lambda_0,\ldots,\Lambda_6$. By (K3) and item 2, $`z^{*}`$ and $`U^{*}`$ are defined and are parts of $o$.

*Step 2: each live slot satisfies (E1), (E2) and (E5).* Applying $\mathrm{fs}$ to (K1) gives

```math
\mathrm{fs}(V)=\sum_i\gamma'_i\Big(\mathrm{fs}(y_i^A)+\mu\,\mathrm{fs}(y_i^B)+\mu^2\big(\mathrm{fs}(y_i^C)+\langle\lambda_4,\mathsf{m}_{4,i}\rangle\big)\Big).
```

With the verifier's check on $V$, this says that $\Xi$ vanishes at the challenge. So do the errors in (K2) and (K4), and by item 9 all of them are zero as polynomials. The polynomials $\mathrm{eq}(\xi',i)\mu^j$ are independent, so every live slot satisfies (E1) and (E2), and (E5) at every $a_q$.

*Step 3: each member of a live group has a folded row that satisfies (E3).* Let slot $i$ be live, in the group $\Gamma=\Gamma_g$. Claim (K6), with (E5) for all members, puts every $a_q$ in $S_g$. So $|S_g|>k+2s$ by item 8, and Lemma 1(b) gives $`\sum_j\gamma_j\tilde{g}_j=pU_g^{*}\in\mathcal{P}`$. This rules out case (i) of item 7, and in case (ii) it says that $`U_g^{*}=\sum_j\gamma_ju'_j`$. Claim (K5) now reads $\sum_j\gamma_j\Delta_j=0$, so $\Delta_i=0$ by item 7. Also $`u'_i=g_i`$ on $`E_{\Gamma}`$ outside the roots of $p$, which is more than $k+s$ points of $E_i$.

*Step 4: that row is the fold of a matrix.* Lemma 1(b), for the set $`\{i\}`$, puts $`u'_i`$ within $s$ of $g_i$ on all of $E_i$. So $`W_i^{*}`$ is defined, by item 6. Its fold $`W_i^{*}(r)`$ is also within $s$ of $g_i$ there. The two agree on more than $k$ points, so $`u'_i=W_i^{*}(r)`$.

*Step 5: the matrix holds a valid witness.* Now (E3) says that $`h_i(r)=\langle W_i^{*}(r),\Omega'(r)\rangle=h^{*}(r)`$, so $`h_i=h^{*}`$ by item 6. With (E2), the weighted sum of the linear claims holds for $`W_i^{*}`$. By item 5 every claim holds, the glue included.

For the gates, the claims on $y$, Lemma 4 and (E1) give $`P_4^{*}(\zeta_4)=\langle\lambda_4,\mathsf{m}_{4,i}+\mathrm{pad}_4\rangle=P_4^o(\zeta_4)`$. Whenever $`P_v^o(\zeta_v)=P_v^{*}(\zeta_v)`$, item 4 gives $`P_v^o=P_v^{*}`$. For $v\ge 2$ the link $`\mathrm{C}_v`$ then takes us one round back, to $`P_{v-1}^o(\zeta_{v-1})=\langle\tau_v,P_v^{*}\rangle=P_{v-1}^{*}(\zeta_{v-1})`$. So $`P_1^{*}=P_1^o`$, which vanishes on $D_1$. By item 3 no gate is violated, and slot $i$ is not bad. ∎

**Extraction.** The matrix $`W_i^{*}`$ depends only on $v_i$, $c$, $O_0$, $\theta^0$ and $\phi^0$, and can be found in polynomial time. List-decode each row of $O_0$ by the Guruswami–Sudan algorithm, which applies because $\Theta>\sqrt{N'(\kappa-1)}$. Join the rows one at a time; by Lemma 3(a), at most $\ell$ tuples survive at each stage. The value $\phi^0$ selects one, which gives $E_i$. Then decode each row of $v_i$ on $E_i$ from $s$ errors, by the Berlekamp–Welch algorithm.

### D.2 With the random oracle

**Theorem 2 (knowledge soundness).** Let $\varepsilon$ be the largest probability in Theorem 1, over all $n\le 2048$ and $`G\le G_{\mathrm{max}}`$. Let $\mathcal{A}$ and $\mathsf{V}$ make $T$ queries together. For (b) and (c), let there be at most $Q$ sessions, and put $T'=T+7NQ$. Assume that an honest wallet makes fewer than $7N$ queries, as it does at our parameters.

- (a) $\mathcal{A}$ wins the knowledge-soundness game with probability at most $T\varepsilon+2T^2/2^{256}$.
- (b) It wins the weak game of true-simulation extractability with probability at most $T\varepsilon+2T^{\prime 2}/2^{256}+(2QT+NQ^2)/2^{256}$.
- (c) It wins the strong game with probability at most $(Q+1)T\varepsilon+3T^{\prime 2}/2^{256}$.

With $\varepsilon\le 2^{-128.1}$, the bound in (a) stays below 1/2 up to $2^{126}$ queries. Part (b) works because every leaf carries its statement, so an honest wallet's tree is of no use for any other. In (c) the adversary may take a session's statement and its caps too. We then have to treat that session's leaves as missing, and the factor $Q+1$ pays for not knowing in advance which session it will be. Here $Q$ counts all sessions under one hash function, not those of one batch. At $Q=2^{30}$ the bound in (b) still stays below 1/2 up to $2^{126}$ queries, and the bound in (c) [only up to](../../code/recursion/shared-challenge-batch-proofs/dropouts.py) $2^{97}$.

*Proof of (a).* Number the queries on new inputs, with those of $\mathsf{V}$ last. Query $j$ is a *flaw* if its digest equals the digest, or one of the three arguments, of an earlier query. This has probability at most $4(j-1)/2^{256}$, so some flaw occurs with probability at most $2T^2/2^{256}$.

*Without flaws, a query fixes everything behind it.* In a set of queries with distinct digests, a value has at most one preimage under a given tweak. In each structure of Section B.2, once $n$ and $G$ are known, an argument that holds a digest must come from one definite tweak, which differs from the tweak of its own query. A *walk* follows preimages under these expected tweaks.

From an absorb query, a walk recovers all earlier blocks of the transcript, provided that it reaches counter 0 with state 0. From $R$, a walk goes through the root chain, a stratum's tree, a column chain, slot $i$'s cap and $e$ nodes, to the five queries of the leaf at $a$. It is *complete* if all these queries exist and the leaf begins with $x_i$. Then $v_i(a)$ is the column in the leaf, and otherwise $v_i(a)=0$. The oracles $O_j$ are defined from their roots in the same way.

If no flaw occurs, the preimage of an argument of query $j$ is never a later query. Nor is it query $j$ itself, which has the wrong tweak. By induction, walks are *stable*: a walk from query $j$ gives the same result in the first $j$ queries as in all of them.

*Each query is one try at an exceptional challenge.* Say that query $j$ *closes a round* if no flaw came before it, it is an absorb query, and its walk parses, under the verifier's parameters, as the blocks up to a draw, with $n$, $G$ and the groups within the limits of check 1. Its *prefix* consists of these blocks, the functions given by walks, and the earlier challenges, read from $\mathsf{H}$ whether queried or not. Its *challenge* consists of its digest $d$, the squeezes of $d$, and in step 0 the expansion of the squeezed seed. The challenge is *fresh* if neither $d$ nor that seed is an argument of an earlier query. Let $`\mathrm{Bad}_j`$ be the event that query $j$ closes a round, with a fresh challenge that is exceptional for its prefix.

Condition on the first $j-1$ queries, the input of query $j$, and the values of $\mathsf{H}$ that give the earlier challenges. Those values lie under squeeze and expansion tweaks, so the digest $d$ is then uniform. The squeeze and expansion inputs of the new challenge have $d$ or the new seed as their key, so if the challenge is fresh no earlier query has touched them. They also differ from the inputs behind the earlier challenges of the prefix: those squeezes have smaller counters in their tweaks, and only step 0, the first draw, expands a seed. The challenge can therefore be coupled with a challenge of the ideal protocol, and $`\Pr[\mathrm{Bad}_j]\le\varepsilon`$. Redraw counters, nonces and repeated attempts at steps 8 to 10 are just further queries.

*An accepted proof is an accepted ideal transcript.* Suppose that no flaw and no $`\mathrm{Bad}_j`$ occurs; neither event refers to a particular proof. Take any proof that $\mathsf{V}$ accepts. $\mathsf{V}$ makes every absorb query of its transcript, so each draw has a query that closes its round. It also squeezes the seed, after the absorb query that leads to it, so without flaws each challenge is fresh. By stability, all the prefixes are prefixes of one ideal transcript, in which no challenge is exceptional. Every column that $\mathsf{V}$ uses is linked to its root by queries that $\mathsf{V}$ makes, so it is the value of the walk. The ideal verifier therefore accepts. By Theorem 1, the extractor, walking in its list of queries, returns a witness for every live slot.

*Proof of (b).* First let the sessions be real wallets, and count their queries too. None is an absorb query. So by the proof of (a), except with probability $T\varepsilon+2T^{\prime 2}/2^{256}$, walks in the list of all queries give a witness for each live slot. The extractor's list is smaller, and we must show that it gives the same $v_i$ and $O_0$ when $x_i$ is no session's statement. It gets $c$ and $\theta^0$ from the queries of $\mathsf{V}$, and wallets make no query under the tweaks of the transcript, of $O_0$ or of anything above the caps.

Take a complete walk to $v_i(a)$. If a wallet made one of its queries, then the argument that the walk follows is the digest of that wallet's own query under the expected tweak. By uniqueness, the wallet made the next lower query too, and so on down to the lowest. But the lowest query's message begins with $x_i$, so no wallet made it. The whole walk is therefore in the extractor's list. An incomplete walk stays incomplete in a smaller list.

Finally, whether $\mathcal{A}$ wins is decided by a machine that runs $\mathcal{A}$, $\mathsf{V}$ and $\mathcal{E}$ with $T$ queries. So Theorem 3 below carries the bound from real wallets to simulated ones.

*Proof of (c).* Again use real wallets, numbered in the order in which they start. Let $`\mathcal{D}_0`$ be the list of all queries. For $1\le Q'\le Q$, let $`\mathcal{D}_{Q'}`$ omit the leaf queries first made by session $Q'$, or by a later session with the same statement. Whether a query is omitted is settled when it is made. So walks inside each of these $Q+1$ lists are stable, and the argument of (a) bounds their events $`\mathrm{Bad}_j`$ by $T\varepsilon$ per list. Flaws and freshness still refer to all queries.

Let $\mathrm{Guess}$ be the event that $\mathcal{A}$ or $\mathsf{V}$ ever queries the input of one of a session's five leaf queries, at a point that the session never opens. To bound it, use the games in the proof of Theorem 3, for the machine that runs $\mathcal{A}$ and $\mathsf{V}$. Their two bad events cost $(2QT+NQ^2)/2^{256}$, and cover the fifth query of each leaf. Outside them the real game is Game 2, where the first four queries of unopened leaves can be made at the very end, leaf by leaf.

The first key, $`\mathrm{salt}_1`$, is then uniform. A uniform key equals the key of an earlier query under its tweak $\mathsf{t}$ with probability at most $`(T_{\mathsf{t}}+Q)/2^{256}`$, where $`T_{\mathsf{t}}`$ counts the machine's queries under $\mathsf{t}$. Otherwise the input is new, and the next key is uniform too. Summing over sessions, points and steps gives $(QT+4NQ^2)/2^{256}$.

Suppose that none of these events occurs, that slot $i$ is live in an accepted proof, and that no session on $x_i$ has opened a position. If there is no session on $x_i$, the argument of (b) applies. Otherwise let $Q'$ be the first. Without $\mathrm{Guess}$, all queries of $\mathcal{A}$ and $\mathsf{V}$ lie in $`\mathcal{D}_{Q'}`$. So walks in that list give a witness, as in (a), and the extractor's list is a subset of it.

Take a complete walk to $v_i(a)$ in $`\mathcal{D}_{Q'}`$. If a wallet made one of its queries, it made the lowest one, as in (b), so its statement is $x_i$. Yet that query is not omitted, so $\mathcal{A}$ or $\mathsf{V}$ made it first, which is $\mathrm{Guess}$. Hence the whole walk is in the extractor's list, and extraction succeeds. Theorem 3 again carries the bound to simulated wallets. Its term and the two for $\mathrm{Guess}$ sum to $(5QT+6NQ^2)/2^{256}\le T^{\prime 2}/2^{256}$. ∎

**Quantum queries.** All three bounds count classical queries. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) carry round-by-round soundness over to quantum queries, and Theorem 2 of [our separate proof](../zero-knowledge/hiding-binary-iop.md) does so with a main term $10T^2\varepsilon$. At our $\varepsilon$, such a term would reach 1 near $T=2^{62.4}$. But that argument needs all bits of a challenge to come from one oracle input. Here the bits fixed by grinding come from an absorb query, and the positions from later squeezes. Once a nonce has passed, the squeezes give exceptional positions with probability far above $\varepsilon$, so the argument does not apply as it stands.

## E. Zero knowledge

A wallet's answers and opened columns are uniformly random, subject to five equations that the aggregator can check for itself. So a simulator can draw them at random and solve the equations. Lemma 6 proves this for fixed challenges, by spending the masks of Section B.1 one at a time. Lemma 7 extends it to challenges that a malicious aggregator picks as it goes. The unopened columns are hidden by their salts. Theorem 3 shows this for an aggregator with bounded queries, and Theorem 4 for an unbounded one.

### E.1 Simulating the answers

The *message simulator* knows only $x$. It refuses and aborts exactly as the wallet does, since those tests are public. It draws $z$ and $`\mathsf{m}_1,\ldots,\mathsf{m}_4`$ uniformly. It draws $y$ uniformly, except that it solves (E1) for $y_0^C$. It draws $h$ uniformly subject to (E2), and $u$ uniformly subject to (E3). At a new position it draws entries 0 to 24 of the column uniformly, and solves (E4) for entries 25 to 27 and (E5) for entry 28. At a repeated position it repeats its answer.

**Lemma 6 (fixed challenges).** Fix $x$, a valid witness, any challenges $c,\tau,\zeta,\sigma,\tau',r$ and at most 64 positions. If the wallet uses true randomness, its messages and opened columns have the message simulator's distribution.

*Proof.* First suppose that the wallet does not abort.

*(i) The dummies hide $y$.* Fix $\mathsf{M}$, and let $`Z_b=W_{b,j_{\mathsf{M}}}`$ be its dummy in block $b$. The share of these dummies in $`\tilde{y}_{\nu}^{\mathsf{M}}`$, raised to the power $2^{\nu}$, is

```math
c_{j_{\mathsf{M}},\nu}^{\mathsf{M}}\sum_{\iota}\psi_{\iota}\beta_{\iota}^{2^{\nu}},\qquad\text{where }\psi_{\iota}=\sum_b\mathrm{wt}_b\,\mathrm{Tr}(\beta_{\iota}^{*}Z_b).
```

By the span test, the $`\psi_{\iota}`$ are independent and uniform in $F$. By the coefficient test, the factor in front is nonzero. The matrix $`(\beta_{\iota}^{2^{\nu}})`$ is invertible, since a relation among its rows would be a nonzero additive polynomial of degree at most $2^{63}$ that vanishes on all of $K$. So the share is uniform in $F^{64}$. Among the dummies, $\tilde{y}^C$ depends only on $j_C$, $\tilde{y}^B$ only on $j_B$, and $\tilde{y}^A$ on $j_A$ and $j_C$. Hence $(\tilde{y}^A,\tilde{y}^B,\tilde{y}^C)$ is uniform.

*(ii) The pads hide the sumcheck.* Given the dummies, the $P_v$ are fixed, and the pads make $`\mathsf{m}_1,\ldots,\mathsf{m}_4`$ uniform. So $\mathsf{m}$ and the 191 entries of $y$ other than $y_0^C$ are jointly uniform. Equation (E1), which holds by Lemma 5, determines $y_0^C$.

*(iii) The fold mask hides $u$, and columns 64 to 69 hide $h$.* Condition on all entries of rows 0 to 24 outside columns 0 to 69. Since $`L_{25}^{26}(r)\ne 0`$, the map $M\mapsto u$ is a bijection for fixed $W$, so $u$ is uniform and independent of $W$. Fix $u$. Eliminating $M$, entry $c'$ of $W(X)$ becomes

```math
u_{c'}\frac{L_{25}^{26}(X)}{L_{25}^{26}(r)}+\sum_{l<25}W_{l,c'}\,\varphi_l(X),\qquad\text{where }\varphi_l=L_l^{26}+\frac{L_l^{26}(r)}{L_{25}^{26}(r)}L_{25}^{26}.
```

Each $\varphi_l$ vanishes at $r$, is 1 at $w_l$, and is 0 at the other points of $`[w]_{25}`$. So the $\varphi_l$ are a basis of the polynomials of degree at most 25 that vanish at $r$.

Columns 0 to 63 have weight zero in $h$. Columns 64 to 69 add to it a polynomial $\varpi=(X+r)(\varpi_1+X^{25}\varpi_2)$. Their 150 words correspond linearly and bijectively to the pairs $\varpi_1,\varpi_2\in F[X]$ of degree below 25, and hence to all $\varpi$ of degree at most 50 with $\varpi(r)=0$. The wallet's one condition on those words is $\mathrm{off}(W)=0$, and $`\mathrm{off}(W)=\sum_{l<25}\varpi(w_l)`$.

So $h$ is uniform on a coset of the space where $\varpi(r)=0$ and $`\sum_{l<25}\varpi(w_l)=0`$. By Lemma 5, this coset is the set given by (E2) and (E3). Its size does not depend on $u$, so $(h,u)$ is uniform on the solutions of those two equations. The simulator draws $h$ first, and gets the same distribution: $\Omega'(r)$ has a 1 in column 64, so every $h$ that satisfies (E2) has equally many $u$.

*(iv) Columns 0 to 63 hide the openings.* Given $u$ and all other entries of $W$, these columns are still uniform. They add an independent uniform polynomial of degree below 64 to each row $`l<25`$, so the values of those rows at up to 64 distinct positions are uniform. Then (E4) determines $M(a)\in F$, whose coordinates over $K$ are entries 25 to 27 of the column.

*(v) The test mask hides $z$.* Given rows 0 to 27, the map $`W_{28}\mapsto z`$ is a bijection of $K^{k+s}$. So $z$ is uniform and independent of all the above, and (E5) determines entry 28 of each opened column.

If the wallet aborts at step 5, it has sent only $z$ and $\mathsf{m}$, which are uniform by (ii) and (v). If it aborts at step 7, what it has sent does not depend on $r$. So it is distributed as it would be for $`r=w_{25}`$, for wallet and simulator alike. ∎

Choosing the challenges adaptively gains nothing, because the answers determine which challenges were chosen.

**Lemma 7 (adaptive challenges).** Treat refusals and aborts as messages. Let two responders each compute message $j$ from their own randomness and challenges $1,\ldots,j$, and let their vectors of messages have equal distributions for every fixed vector of challenges. Then their transcripts have equal distributions against every adaptive challenger whose randomness is independent of theirs.

*Proof.* Fix the challenger's randomness. For a vector $\mathbf{m}$ of messages, of any length, let $\mathbf{c}(\mathbf{m})$ be the challenges that it makes on the proper prefixes of $\mathbf{m}$, where stopping counts as a challenge with an empty answer. By induction on the length, the run begins with $\mathbf{m}$ exactly when the responder answers the fixed vector $\mathbf{c}(\mathbf{m})$ with $\mathbf{m}$. That has the same probability for both responders. ∎

### E.2 Aggregators with bounded queries

**Theorem 3 (zero knowledge).** An adversary that makes $T$ queries and starts $Q$ sessions has advantage at most $(2QT+NQ^2)/2^{256}$ in the zero-knowledge game.

*Proof.* The simulator draws uniform leaf digests and hashes the nodes honestly. It expands the multipliers through $\mathsf{H}$ and runs the message simulator. To open a new position, it draws salts and evaluates the first four queries of the leaf. It programs the fifth to return the leaf's digest, followed by 256 uniform bits. We reach this world from the real one, Game 0, in three moves.

Game 1 gives the wallets true randomness in place of their seeds' expansions. It agrees with Game 0 unless two seeds coincide, or $\mathcal{A}$ makes a query whose key is a seed. In Game 1 the seeds are independent of everything, so this has probability at most $(\binom{Q}{2}+QT)/2^{256}$.

Game 2 draws the answer to each leaf's fifth query in advance, uses its digest in the tree, and writes it into $\mathsf{H}$ only when the leaf is opened. The first four queries are ordinary evaluations, and can wait until then too. Games 1 and 2 can differ in two ways. Two sessions may share $`\mathrm{salt}_2`$ at one point. Or $\mathcal{A}$ may query under the fifth tweak of a point $a$, with the last argument equal to $`\mathrm{salt}_2`$ at $a$ of a session, started or not, that has not yet opened $a$. In Game 2 an unopened salt is independent of the view, so these have probability at most $(N\binom{Q}{2}+QT)/2^{256}$.

In Game 2, a session's witness and masks enter only through its messages and opened columns. Replace the sessions by the message simulator, one at a time. The challenger of Lemma 7 consists of $\mathcal{A}$, $\mathsf{H}$, the digests, the salts and the other sessions, and fixing its randomness fixes the session's $(x,W)$. Its challenge in step 0 is the expanded multipliers $c$. By Lemmas 6 and 7 nothing changes, and the last game is the ideal world. Adding the two errors, with $(N+1)\binom{Q}{2}\le NQ^2$, gives the bound. ∎

### E.3 Unbounded aggregators

Theorem 3 counts on the adversary never guessing a seed or a salt. An unbounded one can try them all. So the wallet needs true randomness, and enough salt that a leaf's digest is nearly uniform whatever the column.

**Theorem 4 (statistical simulation).** Fix any function $\mathsf{H}$, and let wallets use true randomness. Let $`\Delta_{\mathsf{h}}`$ bound, for all $(a,x,\mathrm{col})$, the statistical distance from uniform of the leaf digest under uniform salts.

- (a) The advantage in statistical simulation is at most $`QN\Delta_{\mathsf{h}}`$. The simulator evaluates $\mathsf{H}$ only in the roles leaf, node and multiplier expansion. It is efficient, except that it samples the salts of an opened leaf given its digest, point, statement and column. In particular, any two choices of witnesses give views within $`2QN\Delta_{\mathsf{h}}`$.
- (b) In the long-salt variant, $`\Delta_{\mathsf{h}}\le 2^{-209}`$ for all but a fraction $2^{-270}$ of functions $\mathsf{H}$. For $N\le 2^{20}$, this gives $`N\Delta_{\mathsf{h}}\le 2^{-189}`$.

*Proof.* (a) A strategy that exchanges classical messages and outputs a bit is a mixture of deterministic ones, so fix one of those. Consider an experiment in which each leaf digest is uniform. The salts are drawn at the leaf's first opening, from their real distribution given the digest, $a$, $x$ and the column, or are zero if none fit. For each leaf and every column, the pair of digest and salts moves by at most $`\Delta_{\mathsf{h}}`$, since only the distribution of the digest has changed. So the real world is within $`QN\Delta_{\mathsf{h}}`$ of this experiment.

In the experiment, the digests are independent of the matrix, and the view is a randomized function of the messages and opened columns. By Lemmas 6 and 7, the message simulator can produce these, session by session. The result uses only $x$, and is our simulator.

(b) We first show that little of $`\mathrm{salt}_1`$ is lost in the first four calls. For a fixed tweak, message and target, some 181 keys map to the target with probability at most $`1/181!<2^{-1101}`$. A union over the $2^{58+512+256}$ triples leaves $2^{-275}$. Exclude this event for the tweaks of the first four calls. Then the fifth key takes each value with probability at most $`180^4\,2^{-256}<2^{-226}`$. With 448 bits of $`\mathrm{salt}_2`$, each input to the fifth call has probability at most $2^{-674}$, and so these inputs have collision probability $\mathrm{cp}\le 2^{-674}$.

The fifth function is independent of the first four, so its digest has expected collision probability at most $\mathrm{cp}+2^{-256}$. By Cauchy–Schwarz and Jensen, the expected distance from uniform is at most $\frac{1}{2}\sqrt{2^{256}\mathrm{cp}}\le 2^{-210}$. Changing the function at one input moves the distance by at most that input's probability, and the squares of these sum to $\mathrm{cp}$. So by McDiarmid's inequality, the distance exceeds its mean by $2^{-210}$ with probability at most $\exp(-2^{255})$. That survives a union over the fewer than $2^{2200}$ triples $(a,x,\mathrm{col})$. ∎

The content of (a) is in the form of its simulator. The game alone says no more than witness indistinguishability, since an unbounded simulator could search for a witness. When $x$ fixes the witness, it says nothing. Our simulator only inverts the leaf hash. So the witness stays private if $x$ hides it from an adversary who can sample leaf salts, which asks more than ordinary computational hiding.

There is a heuristic reason to expect that much. Treat the relation's role of $\mathsf{H}$ as an independent random oracle too. Then an adversary with classical or quantum queries can sample the other roles for itself and run the simulator. It becomes an adversary that sees only $x$, and makes no more queries to the relation's role than before. This is only heuristic because the relation is a circuit for that role.

To use (b) with BLAKE3, we must assume that it is among the good functions. The wallet must also keep its salts until it opens, which at 88 bytes per leaf takes 88 MB more memory. Their length is needed for this bound: with the ordinary 512 bits of salt, the same proof has $\mathrm{cp}\le 2^{-482}$ and gives only $2^{-93}$ per session. Theorem 4 does not apply to seeded randomness, whether the prototype's or that of an operating system's generator.

**Seeded wallets and quantum queries.** Theorem 3 counts classical queries. For bounded quantum queries, a weaker statement follows from Theorem 4. Let $\mathsf{H}$ be random, and let $\mathcal{A}$ make $T$ quantum queries and exchange classical messages with $Q$ sessions of seeded wallets. Fix $\mathsf{H}$ on all roles but wallet randomness. A seed is used only as a key in that role, so [Lemma K5 of the toolkit](../quantum-proofs/quantum-oracle-kit.md#k5-a-quadratic-bound-for-static-keys) replaces the expansions by true randomness, at a cost of $4T^2/\lfloor 2^{256}/Q\rfloor+Q^2/2^{257}$. Then (a) applies to each $\mathsf{H}$, and the bound on $`\Delta_{\mathsf{h}}`$ from the proof of (b) fails for a fraction $2^{-270}$ of them. So the simulator of (a) errs by at most the sum of these three terms and $`QN\Delta_{\mathsf{h}}`$, and two choices of witnesses give views within twice that. With ordinary salts, $Q=2^{30}$ and $T=2^{64}$, the seeds [cost](../../code/recursion/shared-challenge-batch-proofs/dropouts.py) $2^{-96}$ and the salts $2^{-63}$. This simulator is not efficient, so the remarks on (a) above apply.

## F. Completeness and drop-outs

One false answer among the live slots would sink the whole batch. So the aggregator checks each wallet before it forms the groups, and names the live slots only after the last opening. A wallet that fails admission, or leaves before it, is simply left out. The awkward case is step 8. The wallet's folded row has already been added into its group's, and without its columns the sum cannot be checked.

**Proposition 1 (completeness).** Let the aggregator be honest and run the retry whenever an admitted slot is dead. Let the other wallets be arbitrary.

- (a) The verifier accepts the proof, and outputs the statements of the live slots.
- (b) An honest wallet that answers every message without aborting is admitted, unless another slot passes with the same statement. If assigned to a group, it is live unless another member fails at step 8. If it is admitted, $`n\le G_{\mathrm{max}}`$ and $3+2t\le 64$, then it is live at once with groups of one, and at the latest in the retry with larger groups. Let $G$ divide the number $n'$ of admitted slots, and let $d$ others among them be chosen independently of the groups. The wallet shares a group with none of them with probability $\binom{n'-1-d}{n'/G-1}\big/\binom{n'-1}{n'/G-1}$.
- (c) Let $`p_{\mathrm{span}}`$ be the fraction of pairs $(\zeta_3,\zeta_4)$ that fail the span test. For uniform challenges, an honest wallet aborts at step 5 with probability at most $`p_{\mathrm{span}}+4{,}288/|F|`$, and at step 7 with probability at most $25/|F|$.
- (d) Let all parties make $T$ queries together, and let $N\le 2^{20}$, so that $\omega'=1+2^{-44}$ bounds the bias of a point of $D$ drawn from 64 bits. If admission includes its three openings, then a given slot is bad and admitted with probability at most $(\omega'(k+2s)/N)^3+T\varepsilon+2T^2/2^{256}$.

*Proof.* (a) Live slots satisfy (E1) to (E3) by admission, with or without its openings. They satisfy (E4) and (E5) at the $a_q$ by step 9, and their paths lead to the caps that were hashed into $R$. So (K1) to (K6) and the check on $\mathrm{fs}(V)$ hold for the committed matrix. The honest $H_j$ have the right sums, and encoding commutes with folding. The retry is a proof of the same form.

(b) The wallet passes every check, by Lemma 5. Admission and two attempts open $3+2t$ positions, which must be within its limit of 64. A group of one has no other member, and the other members of a random group are a uniform subset.

(c) A dummy's coefficient is $`c_{j_{\mathsf{M}},\nu}^{\mathsf{M}}=L_{g_{\mathsf{M}}}^{256}(\zeta_2)\sum_{\iota}L_{\iota}^{64}(\zeta_1)(\beta_{\iota}^{*})^{2^{\nu}}`$. The first factor vanishes only on $D_2$. For each $\nu$, the second is a nonzero polynomial of degree at most 63. So the coefficient test fails for at most 256 values of $\zeta_2$ and $64\cdot 63$ values of $\zeta_1$. The span test reads only $\zeta_3$ and $\zeta_4$. Step 7 excludes 25 values of $r$.

(d) Except with the probability of the last two terms, no flaw occurs and no challenge up to $r$ is exceptional. The committed messages lie in the lists and have the value $\phi^0$, so $`z_i^{*}=z_i`$. Let $S$ be the set of points of $E_i$ where $u_i=g_i$. If $|S|>k+2s$ and (E1) to (E3) hold, then Steps 4 and 5 in the proof of Theorem 1, with $u_i$ in place of $`u'_i`$, show that slot $i$ is not bad. So a bad slot passes only if $|S|\le k+2s$, and three points drawn after $u_i$ all fall in $S$. ∎

The number $`p_{\mathrm{span}}`$ depends only on the points $w_j$, and we measure it. With the prototype's points, the test [passed for each of $10^6$ pseudorandom pairs](../../code/recursion/shared-challenge-batch-proofs/prover/span.out), which a rate of $2^{-16}$ or more would allow with probability below $2^{-22}$. A proved bound is open. The test does fail when $\zeta_3\in D_3$ or $\zeta_4\in D_4$, since at most 64 weights are then nonzero. The rate affects only completeness, and the aggregator's counters can redraw both challenges.

Part (d) is why admission is worth a round trip. Without its openings, anyone can be admitted with any statement, by sending random caps and running the message simulator. With them, the first term is about $2^{-16.6}$. So bad slots that copy an honest wallet's statement displace it with probability at most $(n-1)2^{-16.6}$, plus the other terms of (d).

Admission does not stop one note (a shielded coin) from backing several statements. So before the protocol starts, the aggregator must also check the fees, and that the nullifiers, which mark notes as spent, are distinct.

### F.1 Defectors

A wallet with a valid witness can pass admission and then fall silent. Its statement is not accepted, so it pays no fee, and it takes its whole group out of this attempt. With $n=128$ and groups of 8, an honest wallet survives 8 defectors with probability 63%, and 16 with probability 38%. If each other wallet independently loses its connection at that moment with probability 1%, the figure is 93%.

The others wait for the retry, a second proof that pays again for the shared parts and for all dead slots. When we put one defector in each of 16 groups, the prototype accepts no slot at first, and all 112 honest ones in the retry. With groups of one it accepts the 112 at once. Proposition 1 gives acceptance only for $`n\le G_{\mathrm{max}}`$, since a retry has room for only that many wallets.

The aggregator can instead discard the first proof and rerun steps 8 to 10 for all admitted slots, in groups of one, if there are at most $`G_{\mathrm{max}}`$ of them. Only one proof is then published, but every wallet must open 20 more positions. Theorems 2 and 3 cover both the retry and this *full rerun*. We [compute](../../code/recursion/shared-challenge-batch-proofs/dropouts.py) their costs per accepted wallet, for 128 wallets in groups of 8. At the rate of 1% above, 72% of batches lose a wallet at step 8. The last row averages over all batches at that rate, assuming that the lost wallets stay away and nobody else leaves.

| Wallets lost at step 8 | Retry | Full rerun |
|-|-|-|
| None | 399 calls, 19.4 kB | 399 calls, 19.4 kB |
| One | 599 calls, 27.1 kB | 434 calls, 21.6 kB |
| Each with probability 1% | 547 calls, 25.1 kB | 426 calls, 21.0 kB |

With groups of one and seeded multipliers, a defector moves 364 calls only to 365, as long as a retry that accepts nobody is not published.

### F.2 Flooding and stalling

A participant needs no witness, and no hashing, to occupy a slot. Even if it is never admitted, its statement is published, and its caps and its rows of $O_0,\ldots,O_6$ stay in the commitments. Such a dead slot costs the verifier about 28 hash calls and 1.8 kB, and the aggregator about 4 ms (Section G.3).

An attacker who fills all 2,048 slots around 128 honest wallets raises the cost per live slot from 399 hash calls to 818, and from 19.4 kB to 46 kB. If the aggregator limits $n$, the attacker displaces honest wallets instead. Ten slots that fall silent in different rounds also make everyone wait for ten deadlines, and nine of them need no witness.

Dropping silent slots from later oracles would not help against slots that send zeros. The protocol needs a cost for entering at the start, and we leave its design open.

## G. Parameters and costs

### G.1 Parameters

We take the values below, for $n\le 2048$ slots, $`G_{\mathrm{max}}=128`$ and $`n_{\mathrm{g}}\le 12{,}096`$ glue equations. [One script](../../code/recursion/shared-challenge-batch-proofs/params.py) computes the bounds and counts that follow from them.

| Part | Chosen | Derived |
|-|-|-|
| The wallets' code | $t=20$, $`n_{\mathrm{c}}=205`$, $e=5$ | $N=996{,}300$ |
| Full multipliers | $s=2350$, $`\mathsf{g}_{*}=17`$ | 5.562 bits per position |
| Seeded multipliers | $s=2530$, $`\mathsf{g}_{*}=18`$ | 5.538 bits per position |
| The aggregator's code | $\kappa=2^{14}$, $t'=101$, $e'=6$, $`\mathsf{g}_1=20`$ | $N'=73{,}629$ |
| Its lists | $\Theta=35{,}063$ | $\varsigma=0.0045$, $m_0=53$, $`\mathcal{N}<2^{37}`$, $\ell=59$ |

A position is worth $\log_2(N/(k+2s))$ bits, against $\frac{1}{2}\log_2(N/k)=2.963$ at the Johnson radius. In the table of Theorem 1, the two draws of positions are by far the weakest rounds, and they give $\varepsilon\le 2^{-128.1}$ for both kinds of multipliers. The tweaks suffice at $n=2048$: a column chain has 1,024 steps, and the longest column of an oracle, at 2,365 words, needs fewer.

### G.2 Hash calls and bytes

At each of the 20 positions, a live slot costs the verifier five hash calls for its leaf, five for its path, and half of one in the column chain. Absorbing its statement, its group and $`\mathsf{a}_i,\mathsf{b}_i`$ brings this to 211.3. Here is the whole count for 128 wallets.

| Verifier's hash calls | Groups of 8, full multipliers | Groups of 1, seeded multipliers |
|-|-|-|
| The 128 live slots | 27,042 | 27,042 |
| Opening the eight oracles | 8,278 | 12,520 |
| Absorbing $f$ | 6,144 | 6,144 |
| Expanding the multipliers | 9,404 | 633 |
| Shared paths and the rest of the transcript | about 246 | about 246 |
| Total per wallet | 399 | 364 |

Expanding full multipliers takes $4(s+1)$ calls of eight words each, because the prototype uses only 28 of every 32 words. The oracles' cost is only partly shared: at fixed $\kappa$ it grows by about 17 hash calls per slot and 38 per group. The verifier also builds the weights $\Psi^0$, about 20,000 field elements per slot and 16,384 per group, and its times below include this.

A wallet uploads 713 kB, or 714 kB with seeded multipliers, about nine times a separate proof. Of this, 393 kB is the folded row, 150 kB the answer to the multiplier test and 131 kB the caps. The other answers take 24 kB, and the 23 openings 14 kB.

With groups of 8, the proof takes 12.4 kB per slot and 894 kB shared, of which $f$ is 393 kB. For 128 wallets that is 2.48 MB, against 9.8 MB of separate proofs. The batch makes fewer hash calls than separate proofs from $n=21$, or from $n=13$ with seeded multipliers, and is shorter from $n=12$.

**Trees under a fixed key.** Our ternary trees put data in the key, which is one reason for the assumption of Section A.3. Binary trees under a fixed key would need $e=8$, and a whole call of the column chain per slot and position. That is 3.5 more hash calls at each of the 20 positions, or at least 70 per slot. The oracles' trees would have 10 levels in place of 6, which over 8 oracles and 101 positions is about 3,200 more calls per batch.

### G.3 Times

The prototype proves a ternary Merkle path of 2,016 compressions, with the path's turns kept private. [Its own counts](../../code/recursion/shared-challenge-batch-proofs/prover/calls.out) confirm the hash calls, and the proof sizes are computed. [The times](../../code/recursion/shared-challenge-batch-proofs/times.out) are for one core of a Xeon 8375C, and leave out the network. They are medians of two or three runs, with each verification timed as the fastest of three.

| Wallets | Group size | Multipliers | Aggregator, per wallet | Verifier, whole batch | Verifier's hash calls per wallet | Proof per wallet |
|-|-|-|-|-|-|-|
| 128 | 8 | full | 6.2 ms | 116 ms | 399 | 19.4 kB |
| 128 | 1 | full | 12 ms | 153 ms | 432 | 21.5 kB |
| 128 | 1 | seeded | 14 ms | 180 ms | 364 | 21.5 kB |
| 16 | 1 | seeded | 19 ms | 44 ms | 1,066 | 61 kB |
| 256, on a shorter code | 8 | full | 6.9 ms | 403 ms | 379 | 20.8 kB |

In the rows for 128 wallets, the aggregator's time has three parts: 5 to 6 ms for each slot, work done once per batch, and grinding. The second is 0.13 s with groups of 8 and 0.7 to 0.8 s with groups of one. Grinding is counted at its mean, at 6.7 ns per try, and took from 2 ms to 0.4 s in single runs. The first two rows show what groups of 8 buy: half the aggregator's time, but only 8% of the hash calls. Adding 32 slots that are silent from the start to the first row costs the aggregator 4 ms for each.

The wallet takes 0.7 s with either kind of multipliers, and a run with a single wallet needs 136 MB of memory. A shorter code nearly halves that time. The last row has $t=30$, $e=4$, $N=262{,}440$, $s=1605$ and $`\mathsf{g}_{*}=17`$, which gives 3.74 bits per position and the same $\varepsilon$. Its wallet takes 0.38 s and uploads 683 kB.

Over Tor, waiting would probably take longer than computing. We estimate 5 to 10 s for the ten round trips, and each round waits for its slowest member, up to a deadline. To gather 128 wallets in 10 s, one aggregator needs 13 payments per second, all for the same relation.

The prototype is not constant-time, which matters here because the aggregator can time every round. It also takes two shortcuts that affect completeness. At step 9 it checks (E4) by group and (E5) in a private random combination, which errs with probability about $nt/|F|$. And it redraws only $\zeta_4$ and $r$, so it would loop if the coefficient test failed.

### G.4 The separate proof

Our [separate zero-knowledge proof](../zero-knowledge/hiding-binary-iop.md) covers 1,983 compressions, with the same hash and fields. Tuned to 0.59 s at the wallet, it takes 76 kB, and is verified in 1,263 hash calls and 2.4 ms. A faster tuning takes 0.18 s, for 89 kB and 1,466 hash calls. These times are for one core of a Xeon 8488C. We compare with the slower tuning, which is the shorter and the cheaper to verify.

### G.5 What the multiplier test saves

At $n=128$, the test costs a round trip and 150 kB of upload. It adds 19 hash calls per wallet for opening $O_0$, and 73 for expanding full multipliers or 5 for seeded ones. Without it, the usual analysis at the Johnson radius asks for 38 positions. Theorem 1 does not cover such a variant, so this is a count of cost only: about 500 hash calls per wallet with groups of 8 and 530 with groups of one, against 399 and 364. By that count the test saves the verifier a fifth to a third of its hashing.

## H. Related work

The setting is that of [Ambrona, Beunardeau, Schmitt and Toledo](https://eprint.iacr.org/2022/1352), whose aPlonK shares its Fiat–Shamir challenges across many pairing-based proofs. Their Section 1.1 describes users with separate statements and private witnesses who synchronize with an operator, and observes that the batch can be completed even if some abort. They also have the prover commit to the evaluations of all proofs and prove the verifier's equations on them, which they call *meta-verification* (their Section 4.1). Our steps 9 and 10 play that part. Public inputs apart, their proof and its verification are logarithmic in the number of statements, where ours are linear.

The closest hash-based construction is in Section 6 of [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125). Their parties share one witness. They start by combining the parties' leaf digests point by point under one Merkle tree, which is our transposition with $e=0$, and then use the sharing to cut each party's part of an opening to a seed. All parties answer one challenge that enforces the degree, and their masked answers are summed. We transpose at a cap, in the sense of [Chiesa and Yogev](https://eprint.iacr.org/2021/281), and for our code $e=5$ cuts a wallet's uploaded digests from 32 MB to 131 kB. [Garreta et al.](https://eprint.iacr.org/2024/661) pack several proofs of one prover into the same leaves.

The union bound over sets of points in Lemma 1 is that of Feneuil and Rivain's degree-enforcing commitments, from [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085), which use scalar challenges. The wallet's proof also builds on [Ligero](https://eprint.iacr.org/2022/1608)'s encoded rows and opened columns, on the interpolated zero checks of [Gruen](https://eprint.iacr.org/2024/108), and on the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). It is compiled with a random oracle in the manner of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). On the aggregator's side, singling out one member of a list by a value at a random point is the DEEP technique of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Step 10 uses one challenge for each sumcheck round and its fold, as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) do in WHIR.

Other systems divide one proof among several provers. [Pappas, Papadopoulos and Papamanthou](https://eprint.iacr.org/2026/729) compile collaborative oracle proofs that hide the witness from corrupted provers (their Section 4), and a batch could be posed there as one conjunction. [Dayama et al.](https://eprint.iacr.org/2021/1599) also let distrusting provers prove with a shared witness. To spread the work, [Xu, Gama, Heydari Beni and Kang](https://eprint.iacr.org/2025/1285) fold locally and batch centrally, [Wang and Zhang](https://eprint.iacr.org/2026/266) interleave their workers' Merkle leaves, and [Wang, Shi, Vilardell and Zhang](https://eprint.iacr.org/2024/1873) can identify a worker that cheats.

Could the verifier's hashing be sublinear in the number of wallets? [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) give a reason for doubt. Suppose that $n$ parties hold shares of a witness, and compute a straight-line extractable proof whose prover makes at least $n$ queries. Suppose also that they use the random oracle as a black box, and that a query and the statement are enough to tell which party first made it. By their Theorem 3.20, hiding the witness from $n-1$ parties then requires the verifier to make at least $n$ queries. For threshold signatures, [Carozza and Couteau](https://eprint.iacr.org/2024/1897) confine the resulting growth to one additive term. We have not settled whether our protocol meets the theorem's hypotheses. Even if it does, the theorem leaves plenty of room between one query per wallet and our 211.
