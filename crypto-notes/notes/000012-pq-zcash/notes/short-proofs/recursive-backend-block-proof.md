# A short hash-based block proof that proves its openings

[Tachyon](../../01-tachyon.md) covers up to about 1,800 payments with one proof, of [17.7 kB](../../code/shared/tachyon-sizes) on 1 December 2026. Our [tower design](../systems/tower-specification.md), which stacks hash-based proofs instead, needs 60 to 138 kB for a block of up to 12,288 payments, depending on the block's size and on which of three back ends aggregates its proofs. How much of that gap can hashes close?

Most of a hash-based proof consists of *openings*: long messages, opened columns and their Merkle paths. Our verifier does just two things with them. It hashes them, and it checks some equations, which are affine once the challenges and a few short messages are fixed. So the prover can send only digests, and prove in a second *layer* that it knows openings with those digests that satisfy the equations.

The second layer has much less to prove than the first. In one of our proofs, the first layer proves 22,424 BLAKE3 calls and the second about 590 Keccak calls. A job that small can afford a code of very low rate, and the second layer opens just eight columns.

We call the result the *terminal*. With the design's main back end, it takes the block proof from 95 kB to 17.7 kB for up to 512 payments, and from 138 kB to 23.6 kB for 12,288. We pay in time and in assumptions. On twelve cores, a terminal takes 2.2 to 7 times as long to make as the proof that it replaces (the low end against a prover that runs on one core), for 3 to 19 times the work. It takes 8 to 25 times as long to check, and our analysis uses the random-oracle heuristic once for each layer.

## 1. What we prove

A terminal has two or three layers. We picture each as lying above the one that it verifies.

| Layer | What it proves | Hash of its Merkle trees | Its openings |
|-|-|-|-|
| Last layer | The Keccak calls and affine equations that verify the layer below | BLAKE2b | Sent |
| Hidden Keccak layer (optional) | The same, for the program layer | SHAKE128 | Proved above |
| Program layer (the first) | The BLAKE3 calls and constraints that verify the back end's last proofs | SHAKE128 | Proved above |

All layers draw their challenges from BLAKE2b, which none of the circuits computes. But SHAKE128 is both used by one layer and computed by the next, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that there are no general succinct arguments about calls to a random oracle. So we have no single model in which every layer is ideal. We idealize the last layer's hash and extract its witness, and then do the same one layer down. Each such use of the random-oracle heuristic is a *heuristic step*.

All the proofs on this page are for classical attackers.

**Main theorem.** For (b) to (d), assume that the verifier's fixed circuit files describe the protocols as we state them (they *conform*, in the sense of Section 3.5), and that the other conditions of Theorems 11 and 16 hold.

- (a) Each layer is round-by-round knowledge sound (Theorems 3, 3′, 6, 7, 7′ and 13(a), and Lemma 9). For the parameters of Section 2 and uniform challenges, we compute an error of at most $2^{-132}$ per round.
- (b) Idealize the layers' hashes one layer at a time. Then the terminal can be replaced by an ideal check that accepts only when it is handed a witness for the program layer. Against $C$ queries, each layer loses about $C2^{-132}+C^22^{-257}$ (Theorem 11). If the last layer saves bytes by sorting its tree, its second term grows by a factor of 5/3 (Lemma 11′).
- (c) For the main back end, that witness contains valid proofs from the level below, which cover every payment in the block (Theorem 13).
- (d) If the program layer is *masked* with fresh randomness, as in Section 4.2, and its hashes are ideal, then its openings can be simulated from the statement, its parameters and the few values that the program makes public (Theorem 16; Corollary 17 treats those values).

The counterpart of (c) for the other two back ends assumes more.

- For the ranked merges, the back end that combines batches four levels deep (Lemma 14): their circuits express their relations and their proofs are sound, and the program holds the last merge's constraints, other than those on its pads, and forms no quotient $0/0$.
- For the cycle, the back end that merges proofs to any depth and ends in a proof called the seal (Lemma 15 and Theorem 15′): the program imports the seal's circuit and shares its constants and rules; no other code makes the BLAKE3 calls reserved for the program's own challenges; signing devices send no proof and do not query the terminal's hashes; validators hold no secret and query those hashes only to digest circuits and check terminals; retries of the seal's prover work with the real hash; and our reduction comes within the scope of the cycle's extraction assumption.

Part (d) falls short of simulating the complete proof, for reasons set out in Section 6. We have tested the prototype's circuit files for conformance only in part, and we do not prove that they conform (Section 7).

## 2. Setting and measurements

**The tower design.** Here a payment is one *group* of four actions, which spend and create its notes. It makes two statements, called *items*: one about value and one about signatures. The wallet proves each under SHAKE128. The value proof refers to an *anchor*, a recent state of the chain, and verifies a hidden *history proof* that the inputs have stayed unspent. *Batches* then prove, under BLAKE3, that many wallet proofs pass. There are three back ends for reaching a block proof.

- In the *tower*, the main one, a single proof under BLAKE2b verifies the batches. This *top* hides which of a public table's anchors each group uses, and drops any groups that a rival block has taken.
- The *ranked merges* combine batches four levels deep, and end in a *wrap*. The terminal replaces the last merge and the wrap together, which we call its *merged form*.
- The *cycle*, the design's [recursive module](../recursion/tower-recursive-module.md), has no batches. Its wallets prove the items under BLAKE3, and it merges proofs to any depth and ends in a *seal*. It assumes that witnesses can be extracted through the recursion.

**Sizes and times.** The table gives [measurements](../../code/short-proofs/recursive-backend-block-proof/blocks-times.out) on a Xeon Platinum 8375C, with the figure for the top, the wrap or the seal in parentheses. Capacity counts payments, or transactions for the cycle. To *close* a block is to get from the verified proofs to the block proof. The terminal's prover runs on twelve cores, and we give both its elapsed time and its core-seconds, waits included. The top, and [the last merge with the wrap](../../code/short-proofs/recursive-backend-block-proof/ranked/make.out), have their elapsed times on the same twelve cores and their core-seconds on one. [The seal's prover](../../code/recursion/tower-recursive-module) uses a single core. Checks run on one core.

| Back end | Capacity | Layers | Size, kB | Time to close, s | Core-seconds | Check, ms | Heuristic steps |
|-|-|-|-|-|-|-|-|
| Tower | 512 | 2 | 17.7 (95) | 1.0 (0.14) | 11 (0.9) | 71 (3.4) | 5 (4) |
| Tower | 3,072 | 2 | 20.3 (108) | 1.1 (0.37) | 11 (2.9) | 82 (3.8) | 5 (4) |
| Tower | 12,288 | 2 | 23.6 (138) | 2.3 (0.80) | 24 (6.9) | 110 (4.4) | 5 (4) |
| Ranked merges | 8,192 | 2 | 18.4 (62.4) | 1.0 (0.19) | 11 (0.9) | 56 (7) | 8 (8) |
| Ranked merges | 8,192 | 3 | 15.6 (62.4) | 1.0 (0.19) | 12 (0.9) | 66 (7) | 9 (8) |
| Cycle | 4,095 | 2 | 15.3 (59.6) | 1.0 (0.56) | 10 (0.6) | 55 (5) | 3 more |
| Cycle | 4,095 | 3 | 14.2 (59.6) | 0.9 (0.56) | 10 (0.6) | 74 (5) | 4 more |

The cycle's heuristic steps come on top of its extraction assumption. There is one for each layer, and one for its *suffix*: a few further rounds inside the program, which reduce a claim about large fixed tables to values that the verifier computes itself (Section 5). The merged form has a suffix too, which shares the step of the proofs that it verifies.

The cycle's terminals are the shortest, and they assume the most. Besides their heuristic steps, they need a heuristic about the seal's challenges and a wider form of the extraction assumption (Section 5.3). Their block prover must also rerandomize its input first (Section 6). The seal's time includes that and the terminal's does not; it adds 0.29 s. With it, the cycle's terminals take [2.3 and 2.2 times](../../code/short-proofs/recursive-backend-block-proof/bounds/ratios.out) as long as the seal, for 19 and 18 times the work.

The terminal's figures are means over five proofs, of five blocks for the tower and of one for the others. The blocks of the tower and the ranked merges are drawn from 6,144 payments in six batches, which the largest blocks repeat. The figures are for a verifier and provers that keep their circuit files loaded. The prover is timed from prepared input: slots matched to the list for the tower, and the seal's assignment for the cycle. A check that must first load the files takes 0.11–0.42 s. On AVX2 in place of AVX-512, a check takes 0.18–0.26 s with 256-bit GFNI and carry-less multiplication, and 0.8–1.3 s without them. Provers need 0.3 to 5.5 GB. The [code](../../code/short-proofs/recursive-backend-block-proof) has the prover, the verifier, the *shapes*, or parameter sets, and the scripts that make these blocks.

Giving the top the same time gains much less: with levels of lower rate, it has 78.5 and 73.5 kB at 0.6 and 1.3 times the elapsed time of the 17.7 kB terminal. There is also a middle way: the [commit-first block proof](commit-first-block-proof.md), made for [the recursive design](../systems/recursive-design-specification.md), whose proofs anyone can merge, takes 28–31 kB but adds no hash.

**Whole blocks.** Leaving memos aside, a block with $n$ two-input payments and a $P$-byte proof adds $P+348n$ bytes to the chain. For Tachyon, [the costs we tally](../../conventions.md#costs) are 17.8 kB for a proof and its stamp, plus 755 bytes for every payment, or 947 for one with a third new note. With only one or two payments, leaving them unmerged is shorter, at around 7 kB each. On these figures, our block is the smaller of the two as soon as it holds [the number of payments listed below](../../code/short-proofs/short-hash-proofs/sums.out) or more.

| Tachyon's payment | Tower, 17.7 kB (top) | Ranked merges, 18.4 kB (wrap) | Cycle, 14.2 kB (seal) |
|-|-|-|-|
| Two new notes | 3 (190) | 3 (110) | 3 (103) |
| Three new notes | 3 (130) | 3 (75) | 3 (70) |

Post-quantum memos reverse this. With our eight-key memo, which the payee finds by scanning, a payment takes [2,268 bytes](../wallets/fee-note-channel.md) with ML-KEM-1024, 1,788 with ML-KEM-768 and 1,468 with ML-KEM-512. Tachyon's block is then the smaller in all but the smallest blocks, provided that its own memos average under 1.3, 0.8 and 0.5 kB per payment, respectively.

**Adding up the losses.** As a check on the parameters, we add the losses for supply integrity (that no value is created) over all the heuristic steps. At $C=2^{128}x$ queries by all parties, the terms are:

- $x/16+x^2/2$ for the top or for each layer of the terminal, and for each of the two kinds of wallet proof;
- $x/16+5x^2/6$ instead for a last layer with a sorted tree, which the merged form has;
- $x/16+5x^2/6$ for each level of BLAKE3 proofs, by the Conjecture of Section 3.5. (For the batch, Theorem 5 of [the inner protocols](tower-inner-protocols.md) proves $x^2/2$, and we keep the larger term.) The tower has one such level, the ranked merges with their wrap have six, and the merged form keeps four;
- $x/16+2x^2$ for the merged form's suffix (Lemma 14);
- $x/4096+x^2$ for the history proof, and $x^2/2$ for collisions.

[The sum](../../code/short-proofs/recursive-backend-block-proof/bounds/figures.py) reaches 1 at $\log_2C=126.9$ with the top and 126.8 with the tower's terminal. For the wrap it is 126.4, and for the merged forms 126.3 and 126.2. The cycle's assumption comes with no bound, so it has no sum.

These figures join one ideal model per step, and charge nothing for the heuristic or for the reductions' time. They take the same $C$ at every step, although the simulator of one step, with its log and its extractor, is the attacker of the next. For the tower with its top, Appendix A of [the graded tower](graded-tower-seal.md) charges for this by a sketch, at guessed prices and with $2^{159}$ bits of memory. It leaves 113.3 to 126.9 bits, depending on what a call costs and on whether honest work is capped. We have no such count for a terminal. The tower's sums are for one set of circuit files, and a ledger that accepts several pays the losses below the block proof once for each (Proposition 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)).

## 3. Tools

P and V are the prover and the verifier. P begins by committing to an *oracle*, a matrix whose rows should be codewords and whose columns V can open.

A protocol is *round-by-round knowledge sound* if two things hold. Each prefix of the transcript, oracle included, fixes a set of *bad* values for the next challenge, whose density is at most that round's error. And an efficient extractor, reading the oracle and the transcript, finds a witness in every accepted run that has no bad challenge. Our theorems are about the protocols as written here, and not about their byte layouts. Most letters are local to their subsection.

### 3.1 The projected-quotient test

Each opened column costs a Merkle path, so we want each to count for as much as possible. If a cheat can pass V's check at fewer than $a$ of the $n$ positions, then a column is worth $\log_2(n/a)$ bits. For polynomials of degree below $k$, the usual analysis needs $a$ to exceed the Johnson bound, about $\sqrt{nk}$. The [projected-quotient test](projected-quotient-testing.md) lets $a$ be a small multiple of $k$. The last layer of the 17.7 kB proof has $k=450$ and $n=2^{23}$, and its $a$ is 708 instead of about 61,000. A column is worth 13.5 bits instead of 7.1.

To see how it works, take a single row $f$. V picks a point $\xi$ in a large extension field and asks for $y=f(\xi)$, as in the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). If $y$ is right, then the quotient $(f(x)-y)/(x-\xi)$ is a polynomial in $x$. Its coefficients are long, so P sends only random projections of it to the small field, and V compares those with the opened columns.

At such low agreement, the oracle by itself binds nothing. It is the answer $y$, hundreds of field elements long, that *pins* one candidate. That candidate need not be a polynomial: it may be a fraction $g/p$ whose denominator has small degree. The projections come last, so that they can also test the claim in which the rest of the protocol ends.

**Parameters.** The field $F$ has $Q$ elements. Fix a dimension $k=d+1\ge 2$, a number $w$ of rows, a number $\eta$ of projections, a length $n\le Q^{\eta}$, an agreement $a$ and a bound $s_0$ on denominators. The analysis also uses a cut-off $1\le t_0\le m=a-d$ and two shares of the error, $\alpha,\mu>0$, with $\mu\le\mathsf{e}=\exp(n/Q^{\eta})$. The oracle defines at most $n$ *points* $(x,v)\in F\times F^w$, and an honest one has $v=f(x)$ for rows $f$ of degree below $k$. The points of a set always have distinct $x$.

**Claims.** A claim says that $\sum f_i\psi_i=y$. In our example, $\psi=1$ and $X$ acts as $\xi$. In general, $\psi\in\mathcal{R}^w$ and $y\in\mathcal{R}$ for a finite $F[X]$-module $\mathcal{R}$. The claim has *gap* $D\ge 2$ if the minimal polynomial of $X$ on $\mathcal{R}$ has no factor of degree below $D$. Its *quotient* at a point is $(x-X)^{-1}(\sum v_i\psi_i-y)$. Its *defect* at a pair $(p,g)\in F[X]^{1+w}$ is $\sum g_i\psi_i-py$, which vanishes when $g/p$ satisfies the claim. The pair's *norm* is $\max(\deg p,\deg g-d)$, and the pair is a *fraction* if $p$ is monic and its entries have no common factor.

**The test.** Let $K_0$ be an extension of $F$ of degree $t\ge\max(t_0,2)$, and let $K^{\circ}$ be a set of elements that each generate it.

1. V draws the *sample*: $\xi$ uniform in $K^{\circ}$, and $\varphi$ uniform in $K_0^w$. P answers with $y\in K_0$. This makes a claim $(K_0,\varphi,y)$, in which $X$ acts as $\xi$.
2. Later, any *final claim* $(\mathcal{R},\psi,y')$ of gap $D$ is fixed. Call its defect $\Delta$.
3. V draws a uniform linear map $\gamma:K_0\oplus\mathcal{R}\to F^{\eta}$. P sends $`z\in F[X]_{<d}^{\eta}`$, which *agrees* at a point if $z(x)$ is $\gamma$ of the two quotients there.

For a set $E$ of $a$ points, let $N(E)$ be the space of pairs of norm below $m$ that have $g=pv$ on $E$ and both defects zero. An extractor can compute it by linear algebra. To state the errors, put $\mathsf{b}(\rho)=\binom{n}{d+\rho}/\binom{a-\rho}{d}$ and $\mathsf{w}(s,u)=\min(\mu,\mathsf{e}Q^{-\eta(s+u)}n^u/u!)$. The candidates have the weighted count $`\Lambda_{*}=\sum_{s+u<t_0}\Lambda(s,u)\mathsf{w}(s,u)`$, where

```math
\Lambda(s,u)=\min_{s<j\le\min(2s+1,m-u)}\frac{Q^{2s+2-j}-1}{Q-1}\binom{n}{d+j}\Big/\binom{a-u}{d+j}.
```

**Theorem 1 (projected-quotient test).** Let

```math
\varepsilon_1=\frac{\Lambda_{*}^2}{\mu^2}\Big(\frac{d+2t_0-2}{|K^{\circ}|}+Q^{-t}\Big)+\frac{Q^{2-t}}{\alpha(Q-1)^2}\sum_{\rho<\min(t_0,m-1)}Q^{(2-\eta)\rho}\,\mathsf{b}(\rho+2),
```

```math
\varepsilon_2=Q^{-\eta t_0}\mathsf{b}(t_0)+\alpha+\mu+\mathsf{e}Q^{-\eta\min(s_0+1,D)}.
```

Except with probability $\varepsilon_1$ over the sample, each $y$ pins at most one fraction $`\pi^{*}`$, in the following sense. For every final claim, except with probability $\varepsilon_2$ over $\gamma$: if some $z$ agrees on a set $E$ of $a$ points, then $`\pi^{*}`$ exists, its norm is at most $s_0$, $`\Delta(\pi^{*})=0`$, and $`0\ne N(E)\subset F[X]\pi^{*}`$.

This restates Theorems 1 and 1G of [the page on the test](projected-quotient-testing.md). By Lemma 5 there, V need not divide in $K_0$. Write elements of $K_0$ as polynomials in $\xi$, whose minimal polynomial is $`M_{\xi}`$. For one coordinate $\gamma$ of the projection, define the polynomial $`N_{\gamma}`$ by $`N_{\gamma}/M_{\xi}=\sum_s\gamma(\xi^s)X^{-s-1}`$. Then $`\gamma(u/(x-\xi))=(uN_{\gamma}\bmod M_{\xi})(x)/M_{\xi}(x)`$.

### 3.2 Four kinds of round

From here on, fields have characteristic 2. We write $`K=\text{GF}(2^{128})=\mathbb{F}_2(\varpi)`$, $y^{(t)}$ for the Frobenius power $y^{2^t}$, and $\text{eq}(r,c)=\prod_b(1+r_b+c_b)$.

Between the sample and the final claim, V keeps a running claim: that some expression in the committed data has the value $v$. Each round trades it for a claim about a simpler expression. Four kinds of round do nearly all the work.

- $`\mathsf{D}_e`$ is a sumcheck round on a digit of arity $b$. The claim is $`\sum_{u<b}\tau_up(u)=v`$, where $\tau_0=1$, $\deg p\le e(b-1)$, and $u=0,\ldots,e(b-1)$ stand for fixed distinct field elements. P sends the values of $p$ at all of them but 0, and V derives $p(0)$ from $v$. V draws $r$ and sets $v:=p(r)$. There are at most $e(b-1)$ bad challenges.
- $\mathsf{H}$ halves an inner product $\langle A,B\rangle$. P sends the cross terms $`c_0=\langle A_{lo},B_{hi}\rangle`$ and $`c_2=\langle A_{hi},B_{lo}\rangle`$. V draws $x\ne 0$ and adds $c_0/x+xc_2$ to $v$, and the vectors become $`A_{lo}+xA_{hi}`$ and $`B_{lo}+B_{hi}/x`$. There are at most 2 bad challenges, or $2b-2$ if the vectors are cut into $b$ parts.
- $\mathsf{T}$ finishes an inner product once it is short. P sends the *tail value* $`A^{*}`$, honestly $A$. V draws a vector $\rho$ and adds $`\langle\rho,A^{*}\rangle`$ to $v$. The claim is now about $`\langle A^{*},B\rangle+\langle\rho,A\rangle`$, which is linear in $A$ and $B$. This counts as one bad challenge.
- $`\mathsf{S}_h`$ halves a sum $`\sum_{t<2h}Q_t`$, where $Q_t=0$ past the field's degree. P sends $`\epsilon=(\sum_{t\ge h}Q_t)^{(-h)}`$. V draws $b$ and adds $\epsilon^{(h)}+b\epsilon$ to $v$, and for $`t<h`$ the terms become $`Q_t+bQ_{t+h}^{(-h)}`$. This counts as one bad challenge, also if the sum is cut into more parts with a challenge for each.

A round $\mathsf{D}$ folds the whole claim. In the others, any further terms of the claim pass through with coefficient 1.

The purpose of $\mathsf{S}$ is to turn a claim about bits into a claim about the field elements that hold them. If $e_u$ and $`e_u^{*}`$ are trace-dual bases and $`\Omega=\sum e_u\text{bit}_u`$, then $`\text{bit}_u=\sum_t(e_u^{*}\Omega)^{(t)}`$. So a linear claim about bits is a sum of terms $Q_t$, each linear in $\Omega^{(t)}$. In $\text{GF}(4)$, for example, $Q_0$ is linear in $\Omega$ and $Q_1$ in $\Omega^2$. P sends the square root of $Q_1$, which is linear in $\Omega$ too, and V combines the two claims at random.

A round with $j$ bad challenges has error $j$ over the size of its field. We bring every round down to $2^{-132}$ by *grinding*: the challenge comes with 64 more bits, which V requires to be below a threshold, and P searches for a nonce that puts them there.

**Lemma 2 (the rounds are sound).** For fixed committed data, each of these rounds keeps a false claim false, except with the error given by its count of bad challenges.

*Proof.* Let $\text{err}\ne 0$ be $v$ plus its true value, and let $\delta$ be a sent value plus the true one. In $\mathsf{D}$, the sent and the true $p$ differ. In $\mathsf{H}$, the new error times $x$ is $`\delta_0+x\,\text{err}+x^2\delta_2`$. In $\mathsf{T}$, the new error is $\text{err}+\langle\delta,\rho+B\rangle$, and in $\mathsf{S}$ it is $\text{err}+\delta^{(h)}+b\delta$. ∎

### 3.3 A layer

A layer proves that a *table* of bits satisfies some relation. The part that depends on the relation is its *front*, which reduces the relation to one linear claim about the bits. The rest, described here, commits to the table and proves that claim.

Theorem 1 pins only a fraction, so we need an encoding in which a fraction still means a table. We therefore store the bits as values of the rows at points of an extension field, where a denominator of small degree cannot vanish.

Let $F=\text{GF}(2^L)$, and let $K'=\text{GF}(2^{\mathsf{k}})$ have degree $D$ over $F$, with $D>s_0$ and $D\ge 2$. Take $\eta=2$ and $k=\kappa k_1$ with $D\mid k_1$. Fix non-conjugate generators $\zeta_j$ of $K'$ over $F$, for $`j<k_1/D`$, and let $M$ be the product of their minimal polynomials. Pack the table into *symbols* $`\Omega_{icj}\in K'`$, with $`c<\kappa`$. There is exactly one $`\tilde{\Omega}_{ic}\in F[Y]_{<k_1}`$ with the values $`\Omega_{icj}`$ at the $\zeta_j$. Row $i$ of the oracle interleaves $\kappa$ of these polynomials:

```math
f_i=\sum_cX^c\,\tilde{\Omega}_{ic}(X^{\kappa}).
```

The layer runs as follows.

1. P commits to the rows' values at $n$ fixed points of $F$. V draws the sample, and P sends $y$.
2. The front reduces the relation to a claim $\langle U,\text{bits}\rangle=v$.
3. If the front works in another field, V draws a uniform $`\mathbb{F}_2`$-linear map into $K'$ and applies it to $U$ and $v$. Rounds $\mathsf{S}$ then leave a claim $\langle B,\Omega\rangle=v$.
4. The weights $B$ are interpolated as $\Omega$ was. P sends $`h=\sum\tilde{B}_{ic}\tilde{\Omega}_{ic}`$, of degree below $2k_1-1$. V checks that $\sum_jh(\zeta_j)=v$, and draws a generator $\zeta$ of $K'$.
5. The final claim lies in $\mathcal{R}=K'[X]/(X^{\kappa}+\zeta)$ and has $`\psi_i=\sum_c\tilde{B}_{ic}(\zeta)X^{\kappa-1-c}`$. P sends $y'=\sum f_i\psi_i$. V checks that its top coefficient is $h(\zeta)$, and draws $\gamma$.
6. P sends $z$. V opens $q$ distinct random positions, and checks that $z$ agrees at each.

We call the tail values and a few other short messages *clear*, because they will be sent even when the openings are not.

**Theorem 3 (one layer).** Suppose that for every fixed table outside the relation, the front ends in a false claim unless one of its challenges is bad.

- (a) The layer is round-by-round knowledge sound. The errors are $\varepsilon_1$ for the sample, the front's own, $2^{-\mathsf{k}}$ for each round of step 3, $2k_1-2+s_0$ bad values of $\zeta$, $\varepsilon_2$ for $\gamma$, and $\binom{a-1}{q}/\binom{n}{q}$ for the positions.
- (b) Let the front consist of the rounds of Section 3.2, with weights that depend only on the statement, the challenges and the clear values. Given those, V's decision is a system of $`\mathbb{F}_2`$-affine equations in the other messages and the opened columns.

*Proof.* (a) Suppose that V accepts and no challenge is bad. The positions are bad if they all agree although fewer than $a$ points do. So $a$ points agree, and Theorem 1 gives a fraction $`\pi^{*}=(p,g)`$ of norm at most $s_0$, fixed by $y$, with $`\Delta(\pi^{*})=0`$. The extractor finds it by reducing a nonzero element of $N(E)$.

To read a table from $`\pi^{*}`$, we make its denominator a polynomial in $X^{\kappa}$. Let $\bar{p}$ be the characteristic polynomial of $X^{\kappa}$ on $F[X]/p$. Then $p$ divides $\bar{p}(X^{\kappa})$, and we can write $`g_i\,\bar{p}(X^{\kappa})/p=\sum_cX^c\Gamma_{ic}(X^{\kappa})`$ with $`\deg\Gamma_{ic}<k_1+s_0`$. As $`\deg\bar{p}<D`$, the symbols $`\Omega^{*}_{icj}=\Gamma_{ic}(\zeta_j)/\bar{p}(\zeta_j)`$ are defined. Every array of symbols is a table of bits, so $y$ has fixed a table before the front begins.

Suppose that this table is outside the relation. Then the front's claim is false. The map of step 3 commutes with multiplication by bits, and kills the error with probability $2^{-\mathsf{k}}$, so by Lemma 2 we reach $`\langle B,\Omega^{*}\rangle\ne v`$. Hence $`\Psi=h\bar{p}+\sum\tilde{B}_{ic}\Gamma_{ic}`$ is nonzero, since otherwise $`\sum h(\zeta_j)=\langle B,\Omega^{*}\rangle`$. Its roots are the bad $\zeta$. But multiply $`\Delta(\pi^{*})=0`$, an equation in $\mathcal{R}$, which has gap $D$, by $\bar{p}(X^{\kappa})/p$. The top coefficient says that $\Psi(\zeta)=0$, a contradiction.

(b) V updates $v$ by sums, products with known values, Frobenius powers and the map of step 3, all of which are $`\mathbb{F}_2`$-linear. Its other checks are linear too. ∎

The proof shows more. If V accepts and no challenge is bad, then the linear claim that enters step 3 is true of $`\Omega^{*}`$, however it was produced. So is a claim that joins a round of step 3, provided that it is fixed before the fresh challenge that adds it, at the cost of one more bad value. In Theorem 3′ below, the same holds of $`g^{*}`$.

An honest P is accepted unless V refuses a challenge, such as $x=0$, or the search for a nonce fails. The prototype expands $\varphi$ and $\gamma$ in full from the hash. Its verifier takes shortcuts that our proofs do not cover, such as computing $B$ block by block without visiting the bits, and the checking times rely on them.

The proofs of Section 2 leave out the low 12 bits of each round's nonce, and the whole nonce if at most $2^{11}$ tries are expected. In each round V searches for the first value that passes, and stops after about $2^{17}$ calls at most. Over at most 220 rounds, this [saves](../../code/short-proofs/recursive-backend-block-proof/bounds/ratios.out) at most about 0.33 kB and costs V under $2^{19}$ calls on average. These calls count among the queries $C$ of Theorem 4.

**The staggered form.** An unmasked layer can shorten $y$ by sending one of the two projections early, and all our timed Keccak layers do. After $y$, V draws the first coordinate of $\gamma$, on $K_0$ alone, and P sends $z_1$. Now $y$ and $z_1$ together pin $`\pi^{*}`$. The front follows, after the empty round calls of Section 4.5, and step 5 draws the second coordinate, on $K_0\oplus\mathcal{R}$. Theorems 5 and 6 of [the staggered test](projected-quotient-staggered.md) give the conclusion of Theorem 1 when $n\ge 2a$, the sample is uniform as in step 1 of the test, and $t>\max(r,1)$ for the cut-off $r$ of Theorem 5 there, which replaces $t_0$. Its errors depend on $\dim\mathcal{R}=\kappa D$, and are vacuous unless $\kappa D<m$. So with $s_0=D-1$, the proof of Theorem 3 holds with $(y,z_1)$ in place of $y$. That test's three errors replace $\varepsilon_1$ and $\varepsilon_2$, and the last of them is at least $Q^{-D}$.

### 3.4 Two levels for a large table

For a large table, we put a more conventional commitment first, at the Johnson radius, and fold its rows into one. Only that one row goes to the layer of Section 3.3, which becomes the *second level*. In the 17.7 kB proof, three folds of arity 3 leave one row of 42,700 words.

The table is now an array $D_0$ of words in $K$, with $k$ columns. Its rows are indexed by digits $v_1,\ldots,v_R$ of arities $w_1,\ldots,w_R$, and $D^u$ is the part of an array whose lowest digit is $u$. A row is read as the polynomial $`\sum_I\text{entry}_IX_I`$, in any basis with $\deg X_I=I$, and is encoded at $n$ points from a fixed set of $2^{32}$.

A short list of arrays may lie near this oracle, and *probes* pin one of them. A probe $(\xi,\eta_2,\ldots,\eta_R)$ maps an array with the digits $`v_{i+1},\ldots,v_R`$ to $`\sum_v\prod_j\eta_j^{v_j}\,\text{row}_v(\xi)`$.

1. P commits to the oracle. V draws $\ell$ probes, whose $\xi$ are distinct and outside the fixed set. P sends the value $`\alpha_{pu}`$ of each probe $p$ on each part $D_0^u$.
2. The front runs. With its last challenge V draws $\omega$, which multiplies the claim. Rounds $\mathsf{S}$ over $K$ leave $\langle A_0,D_0\rangle=v$.
3. For $i=1,\ldots,R$, a round $\mathsf{H}$ with $w_i$ parts and challenge $x_i$ folds the array to $`D_i=\sum_ux_i^uD_{i-1}^u`$, whose probe values V computes as $`\alpha_p=\sum_ux_i^u\alpha_{pu}`$. For $i>1$, P's message also holds the new values $`\alpha_{pu}`$ on the parts $`D_{i-1}^u`$ with $u\ge 1$. V derives $`\alpha_{p0}`$ from the previous $\alpha_p$, which must be $`\sum_u\eta_i^u\alpha_{pu}`$.
4. The remaining row $g=D_R$ is the table of the second level. P commits to it, V draws the sample, and P sends $y$.
5. V opens $q$ distinct random columns of the first oracle and folds them. With fresh challenges, it adds to the running claim that $g$ takes these folded values at these positions, and that $g(\xi_p)=\alpha_p$. In the same round it draws the map into $K'$, and steps 3 to 6 of Section 3.3 follow.

**Theorem 3′ (two levels).** Choose an agreement $a_0$ with $a_0^2>n(k-1)$, a slack $\delta$ such that $a=a_0+R\delta\ge k+2R\delta$, and a number $\Delta$ above every $w_i$. Put $L=n(a_0-k+1)/(a_0^2-n(k-1))$ and $\nu=k+\sum(w_i-1)$, and define $\theta_i$ by

```math
\theta_i^i=\Big(\frac{|K|L}{\Delta-w_i}\Big)^{w_i+1}\Big(\frac{\nu}{|K|}\Big)^{\ell}.
```

Then Theorem 3 holds for the two levels. Besides the errors of the front and of the second level, step 1 has error $\sum\theta_i$, and $\omega$ adds $1/|K|$ to its round. Fold $i$ has error $`((w_i-1)(n/\delta+2)+\Delta)/|K|+\sum_{j>i}\theta_j`$, and step 5 has $\binom{a-1}{q}/\binom{n}{q}+1/|K|+2^{-\mathsf{k}}$.

*Proof.* We show that an array that is plausible after a fold is almost always the fold of one array, fixed beforehand. Then we undo the folds one by one.

*Survivors.* Consider fold $i$. Write $w=w_i$, and let $O$ be the oracle as folded so far. Call $(x,\mathsf{m})$ a *survivor* if the array $\mathsf{m}$ agrees with $\sum x^uO^u$ at $a_0$ positions and has the probe values $`\sum x^u\alpha_{pu}`$. By the Johnson bound, at most $|K|L$ pairs meet the first condition. Let $B_i$ be the event that, for some answers $`\alpha_{pu}`$, every polynomial $`W(x)=\sum_{u<w}x^uW^u`$ with arrays as coefficients misses survivors at more than $\Delta$ values of $x$.

If $B_i$ holds, there are more than $(\Delta-w)^{w+1}$ ways to pick $w$ survivors at distinct $x$ and one more that is off their interpolant. The interpolant's probe values match $`\sum x^u\alpha_{pu}`$ at $w$ points, and so everywhere. Hence every probe vanishes on the difference between the last survivor and the interpolant. That is a nonzero array, on which a probe is a nonzero polynomial of degree below $\nu$. By Markov's inequality, $`\Pr[B_i]<\theta_i^i`$.

The event $B_i$ depends on $i$ rounds of challenges: the probes, and $`x_1,\ldots,x_{i-1}`$. We spread its probability over them, by calling a challenge bad if it raises the conditional probability of some $B_j$ to or past the next power of $\theta_j$. If none does, then no $B_i$ holds. So for the answers actually sent, some polynomial holds all survivors except at $\Delta$ values of $x$. Let $W_i$ be the first such polynomial, read as one array with parts $W_i^u$. The table is $W_1$, which is fixed in step 1.

*Bad folds.* The $\Delta$ exceptional values of $x_i$ are bad. If some answer $`\alpha_{pu}`$ is false for $W_i$, then at most $w-1$ values hide this, and they are bad too. Otherwise, let $I_i$ be the set of positions where $W_i$ agrees with $O$. Then $x_i$ is also bad if $W_i(x_i)$ agrees with the folded oracle at more than $\delta$ positions outside $I_i$, which at most $(w-1)n/\delta$ values do, or if it is bad in Lemma 2.

*Descent.* The answer $y$ fixes a row $`g^{*}`$ before step 5, and acceptance makes all the added claims true of it. So $`g^{*}`$ agrees with the folded oracle at $a$ positions, and is a survivor. Hence $`g^{*}=W_R(x_R)`$, the set $I_R$ misses at most $\delta$ of those positions, and the claim and the probe values hold for $W_R$. That makes $W_R$ a survivor of the fold before, and we descend to $W_1$. The extractor reads $`g^{*}`$, keeps the columns that fold to it, and decodes $W_1$ from them with at most $R\delta$ errors. All the updates are linear, which gives part (b). ∎

### 3.5 Idealizing one hash at a time

We idealize a layer's hash only after the layers above it, which prove its calls, have been replaced by an ideal check. Even then we cannot idealize the whole function, because the layer's own circuit, or one below it, may compute that function on other inputs. So each layer marks its inputs with a *tag*, and we idealize only those.

**Slices.** A *slice* is a sparse, tagged set of inputs to a primitive, or a union of such sets. We read it as a random function. The primitive on all other inputs, and all other code, is the *background*. Keccak-f and BLAKE3's cipher can be inverted, so their slices also come with an inverse that looks up whole outputs (for the cipher, under a given block).

Let $\nu$ be a slice's density among the primitive's inputs. We assume that it is at most $2^{-268}$ for Keccak, $2^{-204}$ for the history proof, and $2^{-243}$ for a *rank*, one of the BLAKE3 slices that the back ends tell apart by a constant counter. Compare Sections 2 and 5 of [the short tower](../recursion/short-proof-tower.md), whose model we follow. The back ends' BLAKE3 calls are keyed, and that they act as a random oracle is [an assumption of ours](../systems/hash-modes.md).

The layers' challenges come from $\mathrm{G}$, which is BLAKE2b-512 on one 128-byte block: a tag, a 32-byte chain value and 88 bytes of data. The tag divides it into parts $`\mathrm{G}_0`$, $`\mathrm{G}_1`$ and $`\mathrm{G}_2`$, one for each layer. It needs no inverse, since the block holds the whole input.

**Reading a proof from a log of queries.** A call has a *class*, read from its tag, such as a place in a Merkle tree. It *names* some pairs of a class and a 256-bit value, as a node names its children. The *walk* from a call follows its names to the logged calls with those digests, and so on down. A new answer *clashes* if it equals a digest or a name of its class that is already in the log.

Let $j$ bound the number of values that one logged call offers a new answer to clash with. If the classes are ordered, and a call names only lower classes and each at most once, then $j=1$. We also allow a call to name its own class, or one class several times, provided that the walk parses uniquely and holds everything on which the bad set depends. Then $j$ counts the digest and the names that share a class. Lemmas 11′ and 12′ use this form.

**Formats.** A *format* proves a list of statements under a slice. It is described by *circuit files*, whose digest V holds. Its challenges come from a chain of *round calls*, which absorbs the files and the list before the first challenge. We need two things of it.

- (R) It is round-by-round knowledge sound with error $2^{-132}$, and its extractor outputs a table.
- (C) The table decodes to *children*, proofs or witnesses that pass the check one level down. V reads nothing public but the list and the circuit files. The constraints, the lower check and the decoder make no call in the slice.

Circuit files are *conforming* if they describe the protocols of this page, at parameters that meet their bounds, which gives (R), and if their programs meet (C). The format's ideal counterpart is the short tower's *box*, which accepts a list only when it is given children that pass. It hides nothing: it shows all its arguments to the attacker, and may abort.

**Theorem 4 (replacing a format by its box).** Let a classical ledger reach an ideal slice, and the proofs of a format under it, only by making and checking proofs with conforming circuit files, and let distinct files have distinct digests. For every background, a straight-line simulator turns any classical attacker on the format into one on the box. If all parties make $C$ queries to the slice, the probability of each of the ledger's events changes by at most

```math
C2^{-132}(1+2^{-18})+jC^22^{-257}+C\nu+2^{-128}.
```

If calls name their own class, add $jC2^{-256}$. For $j=1$, the bound reaches 1 at $C=2^{128.4}$. The theorem adapts Theorem 1 and Lemma 4(a) of [the short tower](../recursion/short-proof-tower.md).

*Proof.* The simulator logs the queries. Each old entry gives a new answer at most $j$ values to clash with, so the probability of any clash is at most $jC^22^{-257}$. An answer that equals a name in its own input counts as a clash too, which gives the added term. Without clashes, walks reach only older entries, and a new entry changes no walk. So when a round call is first made, its walk already fixes a prefix of the transcript, with the unmatched columns erased. Its challenge is fresh, and is bad with probability at most $2^{-132}$. If no challenge is bad, (R) and (C) turn every accepted proof into children, which the simulator hands to the box.

The simulator and its counts, which go query by query, are those of the short tower's theorem and of Theorem 1 of [graded towers](../recursion/graded-proof-towers.md). The term $C\nu$ pays for the inverse. The factor $1+2^{-18}$ and the last term cover long challenges that are expanded from a 256-bit state, by Lemma Q in Appendix A of the short tower. ∎

The proof uses $j$ only in its two bounds on clashes. So the theorem holds with any $j$ for which these are proved, and the finer count of Lemma 11′ gives $j=5/3$.

**Conjecture.** (i) The back ends' BLAKE3 formats have $j\le 5/3$, so that the bound reaches 1 at $2^{128.1}$. (ii) With quantum queries, beside up to $2^{80}$ classical ones, the corresponding bound reaches 1 at $2^{64.9}$.

As evidence for (i), Lean proves the constant 5/3 for its own model of these formats, with BLAKE3's cipher ideal (Section 3 of [the page on composing terminals](../recursion/terminal-proof-joins.md)). Lemma 4(d) in Appendix A of [the one-proof design](../systems/one-proof-design.md) finds 3/2 for a related layout. The figure in (ii) is the one that the short tower and graded towers find for their own layouts, with one primitive and at most $2^{40}$ accepted lists.

**What a heuristic step is worth.** We apply Theorem 4 from the last layer down. Before each use, a heuristic step says that the real hash on the slice is as good as a random function: whoever can win a given game with the one can win it with the other, perhaps by a different machine in a different run. That is false for some circuits, so we grant it only case by case, for our own fixed circuit files. The steps carry over an event, such as counterfeiting. They do not extract a witness from any given real proof.

For the last layer there is an argument behind the heuristic, since an attacker that uses $\mathrm{G}$ as a black box can simply be run against the oracle. Lower down, the attacker's prover needs the hash's code, and the heuristic assumes about as much as it delivers (Section 5 of [the short tower](../recursion/short-proof-tower.md)).

We label a step *foreign* if no circuit at or below its layer contains the hash's code, *below* if only lower circuits do, and *own* if its own circuit does. An own step assumes the most: [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how Fiat–Shamir can fail for a circuit that computes its own challenge hash. So such a step leans on (C), which keeps the circuit's calls off its own slice. The history proof has an own step, with or without a terminal, and its constraints keep its circuit off its slice (Section 2 of [graded towers](../recursion/graded-proof-towers.md)).

## 4. The terminal

Each layer of the terminal is a layer of Section 3.3, and the program layer may have the two levels of Section 3.4. So it remains to say how a layer withholds its openings, and to give fronts for BLAKE3 and for Keccak. In the proofs of Section 2, the program layer is always masked, and has two levels except for the cycle. The merged form and the cycle sort the last layer's tree (Lemma 11′).

### 4.1 Hidden layers

A *hidden layer* sends only digests of its tree and its long messages. It computes them on a Keccak slice $\mathsf{K}$ of its own, which consists of one-block SHAKE128 inputs. Their tag holds a 4-bit *slice number*, the kind of call, a block number or height, and an index. A column or a message is hashed as a chain of 128-byte blocks, and a node names five digests. The columns may fill several trees, whose roots are named by a *crown*.

The last digest of each crown or message is absorbed by a round call in the layer's part $`\mathrm{G}_y`$ of $\mathrm{G}$, which names it and gives the next challenges. The *clear elements* are the digests, nonces, tail values and short messages. Each is sent, and absorbed before the next challenge. The real verifier can therefore compute every challenge for itself.

The layers follow a *chaining rule*. Each starts a new chain in its own part of $\mathrm{G}$, and before its first root that chain hashes the circuit files, the list and all the earlier bits of the proof, raw.

Let $V_1$ be the layer's verifier when it is given the list, the clear elements and the *openings*: the messages, the columns and the siblings on their paths. The next layer proves that $V_1$ accepts, so $V_1$ should make a fixed number of calls. It refuses positions whose paths touch more nodes than a fixed *cap*, and pads with dummy calls. P tries further values of the last nonce until the cap holds, which it does for [2 to 98% of them](../../code/short-proofs/recursive-backend-block-proof/bounds/figures.out), depending on the shape. We do not count this as grinding. The last layer caps its siblings in the same way.

**Theorem 5 (a hidden layer costs one heuristic step).** Let a hidden layer and the layer above it both satisfy (R) and (C), and let the upper one, under a slice $O$, prove that $V_1$ accepts. Then Theorem 4 applies first to $O$, and then to the union of $\mathsf{K}$ and $`\mathrm{G}_y`$.

*Proof.* Given the clear elements, $V_1$ consists of Keccak calls and of affine equations in the openings, by Theorem 3(b). The openings are the upper layer's witness (Lemma 9). Its statement is generated from the circuit files, the list, the clear elements and calls outside $O$, which are background. By the chaining rule, its chain holds everything on which its bad sets depend.

In the union, order the classes as the transcript does. A call then names each class at most once, and $j=1$. Since $V_1$ makes all the calls, the extractor can read all the messages. The cap only removes accepting runs. ∎

### 4.2 The program layer

The first layer proves a *program*, which expresses the verifier of the back end's last proofs. A program consists of 128-bit *words*, $N$ BLAKE3 calls on them, and constraints $\sum_pa_pb_p+c=0$ over $K$. Here $a_p$, $b_p$ and $c$ are $K$-affine forms in *views*, and a view is an $`\mathbb{F}_2`$-linear function from a word into $K$, such as one of its bits. Public words, the IV and the counters are constants, and the calls' outputs are views. Every other word has one place in the table, and constraints tie any copies together.

**BLAKE3 as adders.** BLAKE3 is made of XORs, rotations and additions modulo $2^{32}$, and only the additions are nonlinear over $`\mathbb{F}_2`$. So we commit to enough that the inputs and the output of every adder are linear in the table. Block $i$ of the table holds call $i$: its key, message and final state, the states after the first 13 half-rounds, and two partial sums $t_1,t_2$ for each of the 56 quarter-rounds. It also holds a few of the words that belong to no call.

Take a quarter-round with input $(a_0,b_0,c_0,d_0)$, output $(a_2,b_2,c_2,d_2)$ and message words $m,m'$. Write $+$ for XOR and $\rho$ for left rotation. Undoing the four rotations gives its middle state:

```math
d_1=\rho^8d_2+a_2,\quad b_1=\rho^7b_2+c_2,\quad a_1=\rho^{16}d_1+d_0,\quad c_1=\rho^{12}b_1+b_0.
```

Its six adders, as triples $(x,y,z)$ with output $z$, are $(a_0,b_0,t_1)$, $(t_1,m,a_1)$, $(c_0,d_1,c_1)$, $(a_1,b_1,t_2)$, $(t_2,m',a_2)$ and $(c_1,d_2,c_2)$. An adder's carries need not be committed, since they are $\mathsf{c}=x+y+z$. That leaves 32 equations. The one for bit $`u<31`$ is $`(y+z)_u(x+z)_u+\mathsf{c}_u+\mathsf{c}_{u+1}=0`$, and the one for bit 31 is $`\mathsf{c}_0=0`$.

**The front** adds up all the equations with random weights, and runs a sumcheck on the sum.

1. After $y$, V draws $r\ne 0$. Adder $j$ of block $i$ gets the weight $r^{3i+\lfloor j/128\rfloor}\varpi^{j\bmod 128}$. (Its errors are single bits, so 128 adders can share a power of $r$.) Constraint $g$ gets $r^{3N+g}$.
2. The products are laid out on a grid $(i,j)$, with the adders at $`j<336`$ and the constraints' products elsewhere. At each place, $a$ and $b$ are the factors and $c$ is the linear term. The weight, divided by $r^{3i}$, is carried in $b$ and $c$, and the constraints' linear terms all join place $(0,0)$.
3. An adder's 32 bits are read as the values of a polynomial in $Z$ on a 32-point subspace $\mathcal{D}\subset K$, while the constraints are constant in $Z$. For a true table, $S(Z)=\sum r^{3i}(ab+c)$ vanishes on $\mathcal{D}$. P sends its values at 31 more points. V interpolates these with the 32 zeros, draws $Z$, and takes the value there as $v$. There are at most 62 bad challenges.
4. Rounds $`\mathsf{D}_2`$ fold the digits of $j$, with $\tau_u=1$, and then those of $i$, with $\tau_u=r^{3uB}$ for the digit of place value $B$. This leaves $`a^{*}b^{*}+c^{*}=v`$.
5. A round $\mathsf{T}$ on $`a^{*}`$ makes the claim linear. Its challenge is drawn together with the map into $K'$.

**Theorem 6 (the program's front).** On every table in which a call or a constraint is false, the front ends in a false claim unless a challenge is bad. The number of bad $r$ is at most $3N$ plus the number of constraints.

*Proof.* As $z=x+y+\mathsf{c}$, we have $(y+z)(x+z)+\mathsf{c}=\text{maj}(x,y,\mathsf{c})$. So an adder's equations say that $\mathsf{c}$ is its word of carries. By induction over the quarter-rounds, a block whose adders all hold is a true call.

For $u\in\mathcal{D}$, the value $S(u)$ is a polynomial in $r$. Its exponents are distinct, and each coefficient is either a constraint's error or a sum of error bits times independent powers of $\varpi$. So on a false table, some $S(u)$ is nonzero unless $r$ is bad. Then V's interpolant differs from $S$, and Lemma 2 does the rest. ∎

**Three-operand adders.** The measured proofs leave out $t_1$ and $t_2$, at the price of cubic equations. For the sum $s$ of $x$, $y$ and $z$ modulo $2^{32}$, put $e=x+y+z+s$ and $p=(x+z)(y+z)$. The equation for bit 31 is $e_0=0$. Reading index $-1$ as 0, the one for bit $i\le 30$ is

```math
p_{i-1}(e_i+1)+(z_{i-1}+s_i)e_i+p_i+z_{i-1}+z_i+e_i+e_{i+1}=0.
```

This is a carry-save adder. The shifted majority is $`u_i=p_{i-1}+z_{i-1}`$, the carries in adding $u$ to $x+y+z$ are $\mathsf{c}=e+u$, and the equation says that $`\mathsf{c}_{i+1}=(s_i+u_i)e_i+\mathsf{c}_i`$.

Its three products take three places of the grid under one weight. So the adders fill $`j<448`$, and 2 can replace 3 in the exponents of $r$ (the prototype keeps 3). The summand becomes $ab(1+d)+c$, with $d=0$ where a product has two factors. P sends $S$ at 62 points, with 93 bad challenges, and the rounds are $`\mathsf{D}_3`$. At the end P sends the tail values $`y_a=a^{*}`$ and $`y_d=d^{*}`$. With two challenges, V combines the three linear claims $`y_a(1+y_d)b^{*}+c^{*}=v`$, $`y_a=a^{*}`$ and $`y_d=d^{*}`$. If the running claim is false then so is one of them, and Theorem 6 stands.

**The mask.** The Keccak layers are not masked, so they may leak something about the openings that they prove. We therefore make the program layer's *opened view*, all that $V_1$ reads, independent of its witness. Here we treat the messages and the opened columns, and Section 6 adds the hashes.

Take $k=\kappa k_1+q+1$, with $\kappa\ge q+3$, $k_1\ge 2D$ and $t\le k'+2$, where $k'=k-q$. Each part of the view gets randomness of its own.

- *Columns.* Each row of data gains $M(X^{\kappa})e_i$, for a uniform $e_i$ of degree at most $q$. This changes no symbol, as $M$ vanishes at the $\zeta_j$, but $h$ now has $2k_1$ coefficients.
- *The front's messages.* Each is sent plus a uniform *pad*. The pad is committed in the table, and enters the claim with the message's weight. The pad of $`a^{*}`$ sits at an *idle* place of the grid, where the other factor is 0. With three-operand adders, that place pads $`d^{*}`$ too.
- *The messages of rounds $\mathsf{S}$.* The message for the part that starts at $Q_o$ gets a committed uniform symbol $`\mathsf{p}_o`$, and $`\mathsf{p}_o^{(o)}`$ is added to $Q_o$.
- *$`h`$ and $y'$.* An extra row $R$ has the weights $`\tilde{B}_R=(Y^{k_1-1},1,Y^D,0,\ldots)`$. It is uniform subject to $\partial=0$, where $`\partial=\langle B_R,\Omega_R\rangle+\sum\mathsf{p}_o^{(o)}`$. This $\partial$ joins the claim in step 3 of Section 3.3, after the map into $K'$, which V now always draws.
- *$`y`$ and $z$.* Three more rows are uniform, and have $\psi=0$.

These masks cover everything except under a few unlucky challenges. The event *Good*, which depends only on the challenges, excludes those. It says that the idle place has nonzero weight, that $\psi_R$ is a unit, and that no opened position is 0. Its last condition is on the $2\times 3$ matrix $`(\varphi_aN_{\gamma_l}\bmod M_{\xi})`$, for the two projections $l$ and the last three rows $a$. Its $2\times 2$ minors, divided by $`M_{\xi}`$, must be coprime, and one must have degree $t-2$. P tests each challenge before sending the message that it guards. If a position is 0, P just tries another nonce, as for the cap.

**Theorem 7 (the masked layer).** The mask adds one bad value of $\zeta$ to the layer's errors. For a true table and any challenges that satisfy Good, the opened view is uniform among the accepting views. Given that view, any one unopened column is uniform on the rows of data.

*Proof.* For soundness, $y$ fixes the pads and the value $`\partial^{*}`$ of $\partial$ along with the table. The map sends a nonzero error to $`\partial^{*}`$ with probability $2^{-\mathsf{k}}$, and $h$ has one more degree.

For hiding, fix the challenges. We go through the view in an order in which each part is an affine function of the randomness not yet used, and reaches every value that V accepts. The pads give $`a^{*}`$ and the front's messages, and the $`\mathsf{p}_o`$ give the messages of $\mathsf{S}$. The $e_i$ give any $q+1$ columns of data, since $M(x^{\kappa})\ne 0$.

Let $R_c$ be the interleaved components of $R$. Then $Y^{k_1-1}R_0+R_1$ reaches every $h$ that passes V's check. For $`\deg u,\deg u'<D`$, we can add $u$ to $R_0$, $Y^Du'$ to $R_1$ and $Y^{k_1-1-D}u+u'$ to $R_2$ without changing $h$. With the other $R_c$, these changes reach all values at $\zeta$ that keep the top coefficient of $y'$. As $\psi_R$ is a unit, they reach every $y'$ that passes. Multiples of $\zeta$'s minimal polynomial in $`R_3,\ldots,R_{q+2}`$ change neither message, and give $R$ any values at the $q$ positions.

Given their opened values, the last three rows vary in a space of dimension $3k'$, and they move $(y,z_1,z_2)$ within a space of dimension $2k'+t-2$. The kernel consists of the multiples of the vector of divided minors, so it has dimension $k'-t+2$, and the map is onto. ∎

**The mask in two levels.** Here we make the folded row $g$ itself safe to show, so that the second level needs no mask. We use the letters of Section 3.4, and put $T=q+\ell+1$. The pads and the $`\mathsf{p}_o`$ stay, as entries of the array. The columns below $T+2$ and one extra row $R$ are uniform, and have weight 0, except that two entries take part in

```math
\partial=\text{entry}(0,T)+\text{entry}(\text{last},T+1)+\sum\mathsf{p}_o^{(o)}.
```

P makes $\partial=0$, and it joins the claim after the multiplication by $\omega$. Rows may be absent, and then count as zero. But for each $i$ and $u$, there must be a row with $v_i=u$ whose later digits are all 0, and one whose later digits all take their last values. Good now asks only that the idle weight be nonzero.

**Theorem 7′ (the masked layer in two levels).** The masked layer has the errors of Theorem 3′. The hiding claims of Theorem 7 hold for the view that shows the first level's messages and opened columns, and the whole of $g$.

*Proof.* For soundness, $`\omega\,\text{err}+\partial^{*}`$ has one root. For hiding, fix the challenges. The messages of the front and of $\mathsf{S}$ are as before, and $R$ gives $g$ on the columns of data. In fold $i$, each cross term of positive degree reads an entry of column $T$ with $v_i\ne 0$ and later digits 0, and each of negative degree likewise reads an entry of column $T+1$. No earlier term has read these entries. Entry $(0,T)$ gives $g_T$, and the claim determines $`g_{T+1}`$. The columns below $T$ give the rows of data any values at $q+1+\ell$ points: the opened positions, one more, and the probes. Then $R$ gives $g$ on those columns, and its own values follow.

So at a probe, the rows take any values that fold to $g(\xi_p)$. These reach every set of answers that V accepts. The answer $`\alpha_{pu}`$ of fold $i$ reads, with a nonzero coefficient, a row with $v_i=u$ and later digits 0, and no other answer of that fold or of a later one reads that row. So the map from values to answers is triangular and onto, and it carries the one condition to the other. ∎

So a simulator can draw this view, $g$ included, and then run the second level just as P does.

### 4.3 Keccak layers

A Keccak layer proves a *call system*: $N$ calls to Keccak-f, and $`\mathbb{F}_2`$-affine equations on the bits of their inputs and outputs, In and Out. The calls are those of $V_1$. The equations fix the tags and the padding, link each digest to the call that names it, and include the system of Theorem 3(b).

A larger table means longer columns, so we commit to only a few of a call's states and compute the others. The last layer commits to the states after Keccak rounds 4 and 16, and runs each of them four rounds backward and eight forward.

    0        4                  12          16              24
    In <-- state ----------> junction <-- state ----------> Out

At the *junction*, the two runs must agree. In general, state $i$ is run $\beta_i$ rounds backward and $\phi_i$ forward, with $\sum(\beta_i+\phi_i)=24$. All the runs are proved side by side, so the number of messages follows their depth in AND gates. By that measure, going backward costs twice as much.

**Lemma 8 (depth of a Keccak round).** A round of Keccak can be computed with AND depth one, and its inverse with AND depth two.

*Proof.* The only nonlinear part is $\chi$, which acts on five bits at a time. If $b=\chi(a)$, so that $`b_i=a_i+\bar{a}_{i+1}a_{i+2}`$, then $`a_i=b_i+\bar{b}_{i+1}\chi(b)_{i+2}`$, as the 32 cases confirm. ∎

So the runs have depth $J=\max(\phi_i,2\beta_i)$, which is 8 in the last layer.

The hidden Keccak layer sends no columns, and commits to more. Its pairs $(\beta,\phi)$ are $(0,2)$, then $(1,2)$ seven times, then $(1,0)$. Of Keccak's 25 lanes, its table holds lanes 0–19 of In and lanes 0–4 of Out, with seven whole states between them. The last junction compares only lanes 0–4, just before the final $\chi$, which is a bijection on those five lanes. Lanes 20–24 of In hold the tag, the padding and the sponge's capacity, and V supplies them itself. We say that this layer has *constant tags*.

**The front** carries a claim from the ends of the runs back to the committed states, one depth at a time. It works over $E=\text{GF}(2^s)$, with trace-dual bases $e_u$ and $`e_u^{*}`$.

To spare V a pass over every gate, we deal the calls into *units*, so that call $(c',i)$ is number $c'$ of unit $i$. The claim will give all units the same weights up to a factor, and V need only follow one of them. The index $i$ is written in digits, and $L_i(r)$ is the product of their Lagrange weights at the challenges $r$. Every round $\mathsf{D}$ has $\tau_u=1$, and a missing call has zero wires and no constants.

1. V packs the equations into elements of $E$, using the basis $e_u$, and draws a weight for each pack. This counts as one bad challenge, and gives a claim $`\sum\langle A_{c'i},(\text{In},\text{Out})_{c'i}\rangle=v`$. Rounds $`\mathsf{D}_2`$ fold the digits of $i$. With the last digit, V draws weights for the packed junction bits of each $c'$. The ends of the runs now have weights $`w_iU_{c'}`$, where $w_i=L_i(r)$.
2. Let $x_i$ be the wires of unit $i$ that feed the current depth. Collect the AND gates by their left operand, and write $`y_{igu}`$ for operand $u$ of pack $g$. With new $A$ and linear terms that come from $U$, the claim reads $`\sum_iw_i\big[\sum_{g,u}y_{igu}\langle A_{gu},x_i\rangle+\text{lin}_i\big]=v`$.
3. Put $`Y_{ig}=\sum_ue_uy_{igu}`$. The products add up to $\sum_tQ_t$, where $`Q_t=\big(\sum Y_{ig}e_u^{*}\langle(w_iA_{gu})^{(-t)},x_i\rangle\big)^{(t)}`$. Rounds $\mathsf{S}$ leave one such term, with an $`\mathbb{F}_2`$-linear map $\phi$ in place of the inner Frobenius power.
4. Rounds $`\mathsf{D}_3`$ fold the digits of $i$ in $Y_i$, $x_i$, $\phi(w_iA)$, $w_i$ and $`\text{lin}_i`$, with new challenges $r$. V divides the claim by $\bar{w}=\sum L_i(r)w_i$, and refuses if that is 0. Put $`\Phi=\sum_iL_i(r)\phi(w_i\,\cdot)/\bar{w}`$.
5. Rounds $\mathsf{H}$ and $\mathsf{T}$ finish the inner product $`\sum_gY_g(r)\sum_ue_u^{*}\langle\Phi A_{gu},x(r)\rangle`$. The claim is now affine in the $x_i$, with weights $L_i(r)U'$, and V computes $U'$ on one unit. It moves the constants into $v$: the round constants with the sum of $L_i(r)$ over the calls that are present, and the tags call by call. Steps 2 to 5 repeat for each depth.

**Lemma 9 (the Keccak front).** The tables that meet the junctions and the equations correspond one to one to the solutions of the call system. On any other table, the front ends in a false claim unless a challenge is bad, with the counts of Section 3.2. Its weights depend only on the call system, the challenges and the tail values.

*Proof.* Keccak's rounds are bijections, which gives the first claim. A failed equation makes the error a nonzero linear form in the weights of step 1. A failed junction extends to a nonzero polynomial in the digits of $i$. That survives all but $b-1$ challenges for a digit of arity $b$, and then meets its own random weight.

In step 3 the right operands are still bits, so $`\phi(wUx)=x\,\phi(wU)`$. Everything folded in step 4 is thus a fixed function of the unit, of degree below $b$ in each digit, and the summand multiplies at most three of them. At $r$ the claim is bilinear, and step 5 leaves weights of the form with which step 2 began. Lemma 2 does the rest. ∎

The prototype uses two variants from Section 1 of [the terminal's options](terminal-proof-dials.md). It draws the junctions' weights at the start of step 1, as products of a factor for the unit and one for $c'$, and that draw then counts as two bad challenges. And if $`s<\mathsf{k}`$, a fixed injection replaces the random map into $K'$.

### 4.4 Look-ups without a challenge

The tower's program has to look up hidden indices in public tables, using only its fixed constraints. Binary fields make this easy. Take the bits of an element of $K$ to be its coefficients in the powers of $\varpi$. For $`b<128`$, the element $\varpi^b$ has only bit $b$ set, and it is a short product: $\varpi^5=\varpi\cdot\varpi^4$, for example. A view may send each of the 128 bits anywhere, so one view of $\varpi^b$ picks entry $b$ out of 128. Doing this twice reaches $2^{14}$ entries.

Let a look-up have the index $128hi+lo$, given by 14 bits, and a bit $\text{live}$ that switches it on. Constraints form $u=\varpi^{lo}$ and $z=\text{live}\cdot\varpi^{hi}$, by multiplying factors $`1+\text{bit}_j\cdot(\varpi^{2^j}+1)`$. For a public table $\mathsf{A}$ of at most $2^{14}$ entries in $K$, the view $`\mathsf{A}_j`$ maps bit $b$ to entry $128j+b$, or to 0 past the table's end.

**Lemma 10 (look-ups).**

- (a) In a live look-up, the constraint $`\text{live}\cdot A=\sum_j\text{bit}_j(z)\mathsf{A}_j(u)`$ gives $A=\mathsf{A}[128hi+lo]$.
- (b) Take several look-ups $(u_i,z_i)$, a bound $n\le 2^{14}$, and for each $j$ the *parity constraint* $`\sum_i\text{bit}_j(z_i)u_i=\sum_{b:\,128j+b<n}\varpi^b`$. Then every index below $n$ belongs to an odd number of live look-ups, and so to at least one.

*Proof.* In a live look-up, $u$ and $z$ have one bit set each, and otherwise $z=0$. So the sum in (a) has one term, and bit $b$ on the left of parity constraint $j$ counts the live look-ups at $128j+b$, modulo 2. ∎

### 4.5 The terminal theorem

The terminal's circuit files hold a program $A_i$ for each format, along with shapes, fixed tables and source code. The calls of a program have constant counters, lengths and flags. The statement $x$ is a list and a public table, such as a block's groups and the anchors. The proof consists of an optional public salt, the *exports* $e$, which are values that the program makes public, and the layers.

V reads $i$ from $x$, and computes the program's public words and views, $\text{pub}(x,e)$. It then runs the layers in order:

1. the program layer on $A_i$, with the slice $`\mathsf{K}_1`$ and the part $`\mathrm{G}_1`$;
2. the hidden Keccak layer, if there is one, with $`\mathsf{K}_2`$ and $`\mathrm{G}_2`$;
3. the last layer, with $`\mathrm{G}_0`$, which has binary trees and sends everything.

Every challenge comes from $\mathrm{G}$, which also expands the long ones. Each part of $\mathrm{G}$ hashes the circuit files, $x$, $i$, the salt, all earlier bits of the proof, and the call system that V generates from them. After each $y$ come a few empty round calls, the *lag*, a precaution that Section 7 explains.

Let $`\text{Chk}_A(x;e,w)`$ say that the constraints of $A_i$ hold on $(\text{pub}(x,e),w)$, with true hash calls.

**Theorem 11 (the terminal).** In the setting of Theorem 4, suppose that the circuit files conform, that each name sits at a place fixed by its class, that all formats have equally many layers, and that no other code of the ledger makes a call in these slices. Then Theorem 4 applies to $`\mathrm{G}_0`$, then to $`\mathsf{K}_2\cup\mathrm{G}_2`$, and then to $`\mathsf{K}_1\cup\mathrm{G}_1`$. It leaves a box that accepts $(x,e)$ only with a $w$ that passes $`\text{Chk}_A`$. This takes two heuristic steps, or three with the hidden Keccak layer.

*Proof.* Condition (R) is Theorem 3 or 3′, together with Theorems 6, 7 and 7′ (and 13(a), for several copies of a program) or with Lemma 9. For (C), $\text{pub}$ reads only $x$, $e$ and the circuit files, which lie on every walk. It makes no call in these slices, and $A_i$ contains neither Keccak nor $\mathrm{G}$. A Keccak layer computes only the calls of the layer below, whose tags are constants or are fixed by its equations, so they lie in the lower slice. Its decoder is the bijection of Lemma 9. Now use Theorem 5 once for each hidden layer. Since names have fixed places, $j=1$ however many formats there are. ∎

The step on $`\mathrm{G}_0`$ is foreign, as long as no circuit that computes BLAKE2b is added to the stack. The other steps each idealize two functions. For the tower and the ranked merges, the step on $`\mathsf{K}_1`$ has the label *below*, because batches verify wallet proofs under SHAKE128, with slice number 0. No circuit of the cycle contains the full Keccak-f. The step on $`\mathsf{K}_2`$ is an own step, though that layer draws no challenge from Keccak, and its constant tags keep the calls that it proves inside $`\mathsf{K}_1`$, whatever the table.

**Shorter encodings.** Suppose that P pairs the nodes at each height of the last tree in the order of their digests, making a *sorted tree*. Then a sibling is close to the digest that V has just computed, and P need only send the difference. Among a million nodes, that is about 20 bits shorter. The price is that the tree no longer ties a column to one position.

**Lemma 11′ (encodings).** Theorem 11 holds, with $j=5/3$ on $`\mathrm{G}_0`$, after the following changes.

- (i) The last tree is sorted by whole digests, except perhaps at a fixed number of its lowest heights, where we read a node's index as a nonce. Tags hold the heights, which are fixed, and the numbers of a column's blocks, and its first block holds its position $x$. No call names more than two roots. V draws $q$ distinct positions, and for each accepts any path from a root to a column that holds it.
- (ii) The high nodes of that tree, the hashed messages and the crowns of unmasked layers hold a free nonce. P chooses it to give the digest some zero bits (at most 18 for a message), which are tested but not sent. Under a layer with constant tags, the nonce goes in the data lanes.

*Proof.* Take the heights and the block numbers as classes, and ignore the nonces. A node names the class below it twice. Without clashes, the walk from the roots is fixed and reaches at most $n$ columns, each of which is one point $(x,v)$. Theorem 1 and its staggered form allow an $x$ to be repeated or missing. If no set of $a$ points agrees, then fewer than $a$ positions have an agreeing column, so the last round keeps its error.

Digests stay whole, so a fresh answer hits a given one with probability $2^{-256}$. Each of the $C^2/2$ pairs of queries offers at most one such clash, and a second only if one call names the other's class twice. These pairs join a height to the next, or a round call's class to the height of a root, which may differ between formats. The heights form a path, and no round call names another twice, so this graph has no 4-clique. So by the theorem of [Motzkin and Straus](https://doi.org/10.4153/cjm-1965-053-6) they cover at most $C^2/3$ pairs of queries. The total is $(1/2+1/3)C^22^{-256}$, where $C$ includes the calls that V makes in decoding. ∎

For this format, the lemma proves Hypothesis C of [the page on the test](projected-quotient-testing.md). The prototype puts $x$ in every block's tag, and its calls name one root each.

## 5. The three back ends

Theorem 11 leaves us with a witness for each back end's program. What does it say about the block? We write $`H_{it}`$ for the design's item hash, a BLAKE3 call that lies in no slice.

**Suffix rounds.** The proofs of the ranked merges and of the cycle leave their verifier with a claim $v=Y(a)$ on a multilinear polynomial $Y=\sum w_TT$. The words $w_T$ are fixed by the transcript, and the $T$ are fixed tables, too large for the program to evaluate. V could evaluate them, but the point $a$ is long, and could show which proof the block came from. So the program ends in a *suffix*, which moves the claim to a fresh point with a short description.

The suffix draws its challenges from a BLAKE3 chain inside the program, and replaces $j$ coordinates of the point in each round.

1. The chain absorbs a multilinear polynomial $t$, as $2^j$ entries. Honestly it is $`t^{*}`$, the restriction of $Y$ to those $j$ variables. The program checks that $t$ takes the value $v$ at the old coordinates.
2. With $g$ bits of grinding, the chain draws a $z$ of $132+j-g$ bits, uniform in a fixed $`\mathbb{F}_2`$-subspace of the field, which over $K$ needs $j\le g-4$. The output bits used for this are apart from the chain's next state.
3. The program exports $z$. The new coordinates are $(z,z^2,z^4,\ldots)$, and $v$ becomes the value of $t$ there.

At the end, V evaluates each $T$ at the new point, and gives the values to the program as public words.

**Lemma 12 (a suffix round).** Suppose that the chain has absorbed everything on which $`t^{*}`$ depends. Then a fresh query passes the grinding and turns a false claim into a true one with probability at most $(2^j-1)2^{-132-j}$.

*Proof.* As the claim is false, $`t\ne t^{*}`$. The monomials of $`(t+t^{*})(z,z^2,\ldots)`$ have distinct exponents below $2^j$, so it has at most $2^j-1$ roots. ∎

A round may carry a second claim, on another polynomial, with a $t$ of its own on $j'\le j$ variables and the same $z$. The lemma holds for whichever claim we follow, with $2^{j'}-1$ roots.

**Chains.** To use the lemma we must read the chain from the log of queries. On a rank, a transcript is a chain of *steps*, laid out as for the batch proof in Section 9 of [the inner protocols](tower-inner-protocols.md). A step has the chain's state as its key and a block of four words as its message, and its digest is the next state. An *absorbing* step holds four words of data. A *round* step holds up to three, with its round number, grinding and nonce, and the rest of its output gives the challenge and the grinding bits. Further challenges come from *squeezes*, which hold the new state and are keyed by a constant, the round number and an index. The *first* step is marked, and its key is a constant of the circuit files.

Let a program run $k\ge 0$ verifiers whose transcripts are chains on one rank. Each verifier takes the values of its large tables as hints, and leaves *claims* $`d_c=\langle T_c,\otimes_if_{c,i}\rangle`$, each an inner product of a table with a tensor product of *factors*. The values $d_c$ are words of the program. A *continuation* settles the claims. It goes on from the last verifier's state and round number, or from a first step if $k=0$.

1. The chain absorbs a label, a hidden 256-bit salt, the last states of the other $k-1$ chains, each as one half of a block, and all the $d_c$. The salt is derived as the masks are (Section 6).
2. It draws $\eta\in K^m$, $m\le 7$, with 7 bits of grinding, and the claims combine into $v=\sum\text{eq}(\eta,c)d_c$.
3. Rounds $`\mathsf{D}_2`$ on the bits $b$ of the tables' index, with 5 bits of grinding each, reduce the claim $`v=\sum_b\sum_c\text{eq}(\eta,c)T_c(b)\prod_if_{c,i}(b)`$ to a point $a$. The program computes $w_T$ as the sum of $`\text{eq}(\eta,c)\prod_i\tilde{f}_{c,i}(a)`$ over the claims on $T$, where $\tilde{f}$ is the multilinear extension.
4. Suffix rounds move the point, and the last constraint is $v=\sum w_TT$, with V's values of the tables at the new point.

If there is a single claim, already of the form $v=Y(a)$, then steps 2 and 3 are left out and step 1 absorbs $a$ too. We ask one thing of the program.

- (D) The first keys and the label determine the layout of the $k$ chains and of the continuation, and the tables. On every witness, each factor, and each $w_T$ if steps 2 and 3 are left out, is a fixed function of the absorbed words, the challenges and the earlier $d_c$, all from before the end of step 1.

**Lemma 12′ (a continued chain).** Let the rank be ideal, with $C$ queries by all parties, the box $`\text{Chk}_A`$ among them. Under (D), every $(x,e,w)$ that passes $`\text{Chk}_A`$ has only true claims, except with probability $C(2^{-132}+\nu+j2^{-256})+jC^22^{-257}$. Here $j=4$, or $j=2$ if $k\le 1$, or $j=1$ if also every step holds its number in the chain.

*Proof.* Sample the rank lazily, and answer inverse queries from the log, at a cost of $C\nu$. When a round step is first queried, draw its squeezes with it. A new step *clashes* if its digest is the digest, the key or a half of the block of an older step, or the state in an older squeeze. An older entry offers at most four values, or two if we leave out the halves, which nothing follows when $k\le 1$. If steps are numbered, only one of those two can match a new step's number. So a clash has probability at most $jC^22^{-257}$. A digest can also equal a value in its own input, with probability at most $jC2^{-256}$ in all. Suppose that neither happens.

*Prefixes.* From a round step, follow the keys back to a first step. Distinct steps have distinct digests, so the path is unique, and a later entry cannot change it. The first key gives the number of rounds of the last verifier, and so the place of the label. The label gives the places of the other states, from which we walk back in the same way. If all this parses, then (D) gives the tables, the factors and the $d_c$, and with the later messages and challenges it gives the running claim. All of it is fixed when the step is first queried. No older step or squeeze holds its digest, so its challenge is uniform.

*Bad challenges.* Suppose that some claim of the prefix is false. In step 2, the error in $v$ is a nonzero polynomial of degree at most $m$ in $\eta$, which vanishes with probability at most $7\cdot 2^{-128}$. In step 3, a false claim stays false off two values, by Lemma 2. The multilinear extension of a tensor product is the product of its factors' extensions, so the last of these rounds leaves the claim $v=Y(a)$ for $Y=\sum w_TT$. Lemma 12 treats step 4. With grinding, each query is bad with probability at most $2^{-132}$.

*Reading out.* The box has made all the calls of a passing $w$. Each step's predecessor in $w$ is the only entry with that digest, so the walks find the chains of $w$, and by (D) the claims are those of $w$. If one were false, then with no bad challenge the last $v$ would be false, while the last constraint says that it is true. ∎

Suppose also that each verifier's inputs are words of $w$, and that its constraints and claims hold exactly when it accepts them, run as code with the true values of the tables. Then we may replace the box by one that asks for those inputs, runs the verifiers in that way, checks the program's other constraints and has no continuation. The simulator runs $`\text{Chk}_A`$ for itself, and hands on the inputs when it passes. For honest provers it computes the continuation, with the randomness that the box shows it. The two runs agree outside the event of the lemma.

### 5.1 The tower

The statement lists $n$ groups $(D_j,S_j)$, each given by a hash $D_j$ of its actions and by its signature item $S_j$. It also has a table $\mathsf{A}$ of at most $2^{14}$ anchors ($2^{13}$ in the prototype). None of these values may be zero, and V refuses a list that is longer than the format's capacity. A group's value item is $`H_{it}(D_j,A')`$ for the anchor $A'$ that its wallet used, and that anchor should stay hidden.

The program runs the batch verifier on $k$ hidden batches. Each has 1,024 *slots*, which hold a value item and a signature item. For every slot, the program has:

- hidden values $D'$ and $A'$, with $`H_{it}(D',A')`$ equal to the value item;
- a hidden bit $\text{live}$, which says whether the block keeps the slot;
- a look-up of $A'$ in $\mathsf{A}$, which is padded with its first anchor to fill all the values of the index;
- a look-up of $D'$ and the signature item in the list, which reads as zero past its end.

The indices have just the bits that the table and the capacity need, and all the words of an entry share one $(u,z)$. Parity constraints, taken over all the slots, make them cover the list.

The $k$ batches use copies of one program, whose weights in Section 4.2 take up $\mathsf{s}=3N+(\text{number of constraints})$ powers of $r$. Copy $y$ shifts its exponents by $y\mathsf{s}$, and the parity constraints come last. The front folds one more digit, of arity $k$ and with $\tau_u=r^{u\mathsf{s}}$, whose Lagrange weights are tested to be nonzero. With two levels, the blocks run along the columns, and the rows $y+k\rho$ belong to copy $y$.

**Theorem 13 (the tower's program).**

- (a) Theorem 6 holds for this program, with $k\mathsf{s}+\lceil\text{capacity}/128\rceil$ bad values of $r$.
- (b) Let the constraints of the batch verifier conform. Then a table that satisfies the program gives $k$ batches that pass the batch check. For each $j$, they have a slot $`(H_{it}(D_j,A'),S_j)`$ with $A'\in\mathsf{A}$.
- (c) Given passing batches, P has a witness if and only if the list's entries have distinct such slots, and P knows $(D',A')$ for every slot.

*Proof.* (a) The exponents are still distinct. (b) Lemma 10(b) gives a live slot with index $j$, and Lemma 10(a) gives its contents. A live slot with an index of $n$ or more has zero words and covers nothing. (c) A slot has only one index, and P makes exactly the chosen slots live. ∎

This is a little stronger than the top's claim, which lets a group's two items come from different slots. A list that repeats a group can be a true statement, so the ledger has to refuse repeats.

Dropping groups costs nothing extra, as long as the remaining ones lie in the format's $k$ batches. But as with the top, 40 to 100% of the rival blocks in [our simulations](short-tower-block.md) call for new batches.

**The inner top.** A terminal can verify the top instead of replacing it, and in this way preserve its statement and its capacity of 49,152 payments. This *inner top* uses no mask. It hashes on a dedicated BLAKE3 rank, with the chains and trees of the batch proof. In its first step it absorbs a hidden salt and a digest of the list and the anchors. V computes that digest on the same rank, as a chain that starts from a constant depending on the length, and whose first block holds the number of groups and the number of anchors. The program exports the three challenges the top uses to test its list, and V evaluates the list's side of that test. A continuation with $k=1$ resolves the claims on twelve fixed tables. The top evaluates the table of anchors only once, and that evaluation forms a second claim, carried by three of the eight suffix rounds on 6, 6 and 1 variables. V evaluates that table at the point they give, and one more constraint equates the claim with V's value.

**Lemma 13′ (the inner top).** Assume the hypotheses of Theorem B.4 of [the short tower's block proof](short-tower-block.md) for the inner top's levels. Let the program meet (D), and let its constraints and claims hold exactly when the inner top's verifier accepts. With the rank ideal, the box can be replaced by one that accepts only when handed batches that bear out the top's claim. The loss is that of Lemma 12′ with $j=4$, plus $C2^{-237}$.

*Proof.* Read $(e,w)$ as one longer proof, and extend the walks of Lemma 12′ to the statement's chain and to the trees. The classes are the steps, the blocks of statements, the blocks of columns, and each place of a node. For any one class, an older entry offers at most four values. A step names a root at one of three offsets in its block, or across its predecessor's last word and its own first, and in every other case an entry offers its digest, its key or two children. The at most $2^{19}$ constants that start a statement's chain are further values to clash with, and give the last term.

Without clashes, every prefix holds the statement. That fixes the table of anchors, and all else on which the bad sets of Theorem B.4 depend. The top's rounds keep those bad sets. In the continuation we follow the first false claim, so each round has one bad set, of density at most $2^{-132}$. With no bad challenge all claims are true, as in Lemma 12′, so the inner top's verifier accepts, and Theorem B.4 gives the batches. The top's own program calls only the batches' rank and $`H_{it}`$, which gives (C). ∎

This takes one more heuristic step, on a hash with which the program computes challenges. Anyone who holds the inner top can link it to the block through the three exported challenges. The batches may still be public, but the block prover must make the inner top with a fresh, secret salt and keep it private (Section 6 of [the page on composing terminals](../recursion/terminal-proof-joins.md)).

### 5.2 The ranked merges

The statement is an anchor and one sequence of groups, a *run*. The groups are hashed into a chain, and the last merge's public value $N$ is $`H_{it}`$ of that chain and the anchor. The program of the merged form is that of the last merge. It opens the chains of two children, *lifts* their anchors to the statement's, which may be newer, verifies the two merge proofs, interleaves their groups in 8,192 steps, and outputs $N$.

Verifying the children leaves 64 claims, with values in $K$. The program settles them by a continuation of the second child's chain, with $k=2$ and $m=6$. It has 50 rounds in step 3 and eight suffix rounds, with $g=18$, which export 121 bytes.

Here we need Assumption RN, from Section 2 of [the page on composing terminals](../recursion/terminal-proof-joins.md). In short, it says that the ranked formats' circuits express their stated relations, and that their proofs are sound and complete. By its clause (i), the factors depend only on earlier $d_c$ and on the words and challenges of the children's chains, all of which come before the end of step 1.

**Lemma 14 (the merged form).** Assume RN. Let the program hold the constraints of the last merge other than those on its pads, and compute the claims and factors of its children's verifier with no quotient $0/0$. Let the children's rank be ideal. Then, except with the probability of Lemma 12′ at $j=4$, each child in a passing witness passes its verifier, with the true values of the tables, and the witness extends to a table that meets the last merge's constraints and claims. So the suffix needs no heuristic step of its own. It adds one more loss of the form in Theorem 4 on the children's rank.

*Proof.* A child's first key is its circuit digest, which fixes its layout and tables, and the label holds the numbers of chains and claims. Each hint other than the $d_c$ has one defining constraint, which has one solution as no quotient is $0/0$. With RN(i), that gives (D), and Lemma 12′ makes every $d_c$ true. The constraints and claims of each child's verifier then hold with true calls and true tables, so by RN(i) the verifier accepts. For the table, give each word its one place and set the pads to zero, which meets their constraints by RN(i). The last merge's claims are the $d_c$.

The box that remains asks for two passing children and for the values that the other constraints read. It is the last merge's own box, and it reaches the rank only by checking proofs. Theorem 4 now applies to the children's format in the same ideal model, so one heuristic step serves both. ∎

The same proof covers a terminal that replaces only the wrap, and runs up to four verifiers of the last merge.

### 5.3 The cycle

The statement is an anchor and the words that the transactions publish, which hash to a *root*. The seal proves a fixed circuit $\mathsf{c}$ over $\mathbb{F}=\text{GF}(2^{64})[y]/(y^3+y+1)$. This circuit verifies one mergeable proof, except for some claims about matrices, which it folds into an *accumulator* $\text{acc}=(a,\text{val})$ with $a\in\mathbb{F}^{42}$. The seal's verifier then *decides* the accumulator. That is, it checks that $\text{val}=\mathsf{M}(a)$, where $\mathsf{M}$ is the multilinear extension of all the recursion's matrices.

Our program imports $\mathsf{c}$, whose last calls hash a *header* $m=(\text{id},\text{rank},\text{key},\text{root},\text{acc})$. The first two fields give the circuit's place in the recursion (this rank is not a slice), and the key is a hash of all its circuits. These three are constants of the circuit files, and the root is public, so only the accumulator is hidden.

A suffix decides it. Its chain, on a new BLAKE3 rank, starts from the key and absorbs a label, a hidden salt and the accumulator itself. Seven rounds move 34 of the variables, with $j=5,5,4,5,5,5,5$ and $g=18$, and export 104 bytes. The other 8 variables select a circuit and a matrix. The last constraint sums over them, with eq-weights on the 153 nonzero values that V supplies.

The suffix is a continuation over $\mathbb{F}$, with $k=0$ and one claim. Its tables are the matrices, viewed as functions of the 34 variables, and its $w_T$ are the eq-weights.

The circuit $\mathsf{c}$ has variables in $k_0=\text{GF}(2^{64})$, grouped in blocks that each have room for a hash call, a selection and an addition. As $K$ has the basis $1,\varpi$ over $k_0$, a constraint of the program has two *components* over $k_0$, which are polynomials in the halves, coordinates and bits of its words. We say that the program *imports* $\mathsf{c}$ if a substitution sends each variable of $\mathsf{c}$ to a $k_0$-affine form in these, with three properties. Each constraint of $\mathsf{c}$, split into its three coordinates over $k_0$, goes to zero or to a multiple of a component, once $x^2$ is read as $x$ for bits. The same holds for the equations of the selections, the additions, the public words and the header. And each block either goes to a call of the program, with the same constant counter, length and flags, or has its call switched off by a constant.

**Lemma 15 (the cycle's program).** Suppose that the program imports $\mathsf{c}$.

- (a) A table that satisfies the program gives a satisfying assignment of $\mathsf{c}$, with the public words $(\text{hash of }m,\text{id},\text{rank},0)$.
- (b) Suppose that circuit files with one key have one $\mathsf{M}$, and that neither $\mathsf{c}$ nor any other code makes a call in the suffix's rank. With that rank ideal, the box can be replaced by one that also requires $\text{val}=\mathsf{M}(a)$ and makes no call in the rank, at the loss of Lemma 12′ with $j=2$. This is one more heuristic step, an own step.

*Proof.* (a) Apply the substitution to the table. Since $1$ and $\varpi$ are independent over $k_0$, both components of each constraint vanish. So every equation of $\mathsf{c}$ holds, and its calls are true because the program's are.

(b) The first key is the header's key, which fixes $\mathsf{M}$, and the chain absorbs the words of the accumulator that the header holds. That gives (D), and Lemma 12 counts roots in $\mathbb{F}$. The calls of $\mathsf{c}$ lie outside the rank, so the assignment of (a) has real calls, and once the suffix is gone the simulator alone samples the rank. ∎

The proof does not use the sizes of $\mathsf{c}$, of the accumulator or of the rounds. So the lemma also covers the last circuit of the recursive design, whose suffix moves all 54 variables in twelve rounds of numbered steps, with $j=1$.

Importing is a mechanical property of the files. Lean proves part (a) for files that pass a checker for it, and we run that checker as compiled code (Section 7). The rank's counters lie between $2^{46}$ and $2^{47}$. Those of $\mathsf{c}$ are below 64, and those of the history proofs above $2^{57}$. For all other code, the hypothesis is a rule that the ledger keeps by a registry of counters (Section 6).

**From an assignment to a seal.** We now have a *decided assignment*. It satisfies $\mathsf{c}$ with the public words of Lemma 15(a), its header has the circuit files' id, rank and key, and its accumulator has $\text{val}=\mathsf{M}(a)$. To go further down we need [the cycle's extraction assumption](../recursion/tower-recursive-module.md). It says that an efficient extractor can output a finite acyclic graph of assignments under every accepted proof, even beside honest signers that use the same hash. But it speaks of accepted proofs, and with a terminal nobody has made a seal.

So the reduction makes one, by running the seal's prover on the assignment. The catch is that the attacker chose the assignment, and may have chosen one on which that prover meets a challenge that its verifier refuses. Fortunately the seal's table has four words $u$ that no constraint reads, as a mechanical check shows (Lemma W of [the seal's completeness](seal-completeness.md)). Changing them gives the prover a fresh try, and we assume that this works.

**Assumption (Cb).** Let an efficient machine, beside the devices, output a decided assignment. Except with probability $\epsilon_b$, at most half of all $u$ lead the seal's prover to a refused challenge or to a failed search for a nonce.

This is a heuristic of ours about the seal's hash. If that hash were ideal, a try would fail with probability about $2^{-64}$, barring collisions. Without (Cb), one could assume extraction from decided assignments directly, but that is not known to follow from the cycle's assumption.

**The parties.** We use the model in Section 2 of [the recursive design end to end](../systems/recursive-design-end-to-end.md). A game $\mathcal{G}$ holds the validators, the test for winning, and the signing *devices*, which have independent uniform seeds. An attacker $\mathcal{A}$ plays everyone else: the users, the *hosts* that drive the devices, all provers and the miners. A *stamp* is a statement with its proof. Our validators check a stamp's terminal, where that page's validators run *Check*, which verifies a seal and decides it.

Let (E′) be that page's extraction assumption (E), for the circuits, key and devices under the terminal. It is the form in which we use the cycle's assumption. It covers machines that do all the proving under the key, and that send the devices only certain requests, corruption and the taking of account keys among them. We allow $\mathcal{A}$ the same requests.

By the *terminal's slices* we mean those of Theorem 11 and Lemma 15. An event is *public* if a feasible test decides it from chains of blocks, verdicts, strings that $\mathcal{A}$ writes out, and the devices' requests, displays, approvals and replies. The test reads no table and no seed, and does not query the terminal's slices. Moving honest hosts and provers into $\mathcal{A}$ does not change the probability of such an event.

**Assumption (apart).** Devices do not query the terminal's slices, and send no proof. Validators hold no secret, and query those slices only to compute circuit digests and to check terminals.

A heuristic step here has the form that Section 5 of [the short tower](../recursion/short-proof-tower.md) states for that tower's circuit files. We assume it for the terminal's as well, with their unions of slices and own steps. We apply it to one public event, which counts as winning $\mathcal{G}$, with boxes in place of the layers above.

**Theorem 15′ (from terminals to seals).** Suppose that the seal's circuit passes the check of Lemma W of [the seal's completeness](seal-completeness.md), that Check accepts what the validator of Lemma CS there accepts, that the seal's prover is the prover $`P^*`$ of that lemma, and that the terminal's circuit, the id, rank, key and hash with which it forms the header, its table values and its rules for the statement and its root are the seal's.

- (a) For a valid statement, a decided assignment with its root, and any $u$, the seal's prover makes a seal that passes Check, unless a challenge is refused or no nonce is found.
- (b) Assume also (Cb), (apart) and the hypotheses of Theorem 11 and Lemma 15. Let B be the simulator that their heuristic steps lead to, which runs the hosts and all provers. At each acceptance, before the verdict is released, let B give the seal's prover 128 tries, with independent uniform $u$. Then for $n_s$ accepted blocks, B outputs accepted seals with their headers $m$, except with probability $n_s(\epsilon_b+2^{-128})$ plus the errors of Theorem 11 and Lemma 15.

*Proof.* (a) Lemma W extends the assignment and $u$ to a valid table, and Lemma CS says that the seal on it passes. (b) Outside the errors of Theorem 11 and Lemma 15, each acceptance hands B a decided assignment with the statement's root, on real calls. The seal's calls lie outside the terminal's slices, so its prover runs on the real hash. By (Cb), except with probability $\epsilon_b$ each try with a uniform $u$ succeeds with probability at least 1/2, and we sum over the blocks. ∎

It remains to check that the machine that makes these seals is one that (E′) covers. Theorem AS of [the seal's completeness](seal-completeness.md) joins the two results.

**Lemma (parties).** Assume (apart), (Cb) and the conclusion of Theorem 15′(a), and grant Theorem 11 and Lemma 15 with their heuristic steps. Let the game stop after $n_s$ accepted stamps. Suppose that a feasible $\mathcal{A}$ causes a public event with probability $\eta$, on a chain of blocks that it names and that spans no upgrade. Whoever exhibits $\mathcal{A}$ can then exhibit a feasible machine $\mathcal{M}$ of the class that (E′) covers, with the following property. With probability at least $\eta-\epsilon-n_s(\epsilon_b+2^{-128})$, the event holds in its run, and it outputs that chain's stamps, each with a seal that passes Check. Here $\epsilon$ adds up the errors of Theorem 11 and Lemma 15, each at the query count of the machine that its heuristic step returns.

*Proof.* By (apart), $\mathcal{G}$ is a ledger in the sense of Theorem 4, and it stays one as boxes replace the upper layers (Sections 4 and 5 of the short tower). Devices are background in every model and run on the real hashes, so their replies never change. A public event depends only on the view of $\mathcal{G}$.

Work from the last layer down. Each heuristic step returns a machine of no more gates against one ideal slice. Theorem 4 then gives a straight-line simulator, which samples that slice from its own randomness, and relays each message to a device once and in order. After the suffix's step, we have a machine B that plays $\mathcal{G}$ with boxes and no ideal slice, and causes the event with probability at least $\eta-\epsilon$. By Lemma 15, it gets a stamp accepted only by handing in a decided assignment $\mathsf{z}$, on real calls, whose header has the stamp's root.

Let $\mathcal{M}$ run B, the validators, the boxes and the test, none of which holds a seed, and pass on the requests to the devices. At each acceptance it runs the seal's prover on $\mathsf{z}$ with up to 128 independent uniform $u$, and keeps the first seal that passes Check. Nothing else reads these runs, so the game's distribution is unchanged. At the end, $\mathcal{M}$ outputs the named stamps with their seals if the event holds and no seal is missing.

If we stop at any one acceptance, $\mathcal{M}$ and the devices form an efficient machine that outputs $\mathsf{z}$. So by (Cb), each seal is missing with probability at most $\epsilon_b+2^{-128}$. Finally, $\mathcal{M}$ is classical, reaches the devices only by requests, plays their users and receives no proof from outside, so it does all the proving under the key. Its time is that of the parties it runs plus $128n_s$ seals, and the heuristic steps count the work of finding it. ∎

**What follows.** The extractor of (E′) reads the devices' replies and the randomness of $\mathcal{M}$, which includes the sampled slices. No block has to be rebuilt, since Check reads only a stamp's root and proof. But $\mathcal{M}$ is not an attacker on the ledger with seals: it samples oracles, runs extractors and outputs stamps outside any block. So the terminal needs extraction for a wider class of machines than the seal does, and the extractor's failure probability may grow with the machine.

For the recursive design, Statements 1 and 2 of [its end-to-end page](../systems/recursive-design-end-to-end.md) give supply integrity and spend authority, and they use proofs only through what (E) extracts for one chain. Grant their assumptions, with the terminal in place of Check, and the lemma's hypotheses for a terminal over that design's last circuit. Then, on chains that span no upgrade, the events that they exclude stay excluded, provided that they are public once everything they name is written out. This comes with no number of bits.

The line between the machine and the devices matters. If a host proved outside the machine, the extractor would have to find its spent note and nullifier key from published bytes. If the seeds were inside, the extractor could sign, and its output would say nothing about spend authority. ([Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction beside a signer.) Privacy games keep honest hosts outside, and so are not covered.

For supply integrity alone, the devices may go inside. That allows the rewinding simulator in Theorem 13 of [hidden proof layers](../zero-knowledge/hidden-proof-layers.md), which runs in expected time and trades the heuristic steps on Keccak for a collision assumption and a weaker bound.

## 6. Hiding, and what the ledger must do

Theorems 7 and 7′ hide the program layer's messages and columns. Its opened view also has digests, and we now simulate those.

Each attempt at a proof draws 32 fresh bytes $u$, which it later erases. One call of $`\mathrm{G}_1`$ turns $u$ into a key. Further calls derive the masks from that key and two digests, one of the circuit files and $x$, and one of all the inputs. The tags of $\mathrm{G}$ number the rounds and the masks. Let $p=2^{-256}$, and let there be $n_m$ attempts, retries included, with $N_h$ calls that are never shown.

**Theorem 16 (the opened view can be simulated).** Let $`\mathsf{K}_1\cup\mathrm{G}_1`$ be ideal, let the first block of each column of the masked layer hold 256 bits from the rows of data, and let P's witness be true. Then the opened views can be simulated from $(x,e)$, by a simulator that aborts as P does. Against $C$ queries, honest ones included, its error is at most $C\nu+2n_mCp+CN_h2^{-1344}$.

*Proof.* Run P at the moment when its proof is shown. Some of its calls go to the oracle as usual: those made before the root is named, the digest of the inputs, the messages' chains with their nonces, the dummy calls and the second level. We answer the others privately, with fresh values. They are the key, the masks, the blocks, nodes and crown, and the round calls from the root on, with all their tries. After a good attempt, we add to the oracle the round calls and their tries, the opened blocks, the nodes on their paths and the crown. The rest stays hidden.

The private inputs of one attempt differ in their tags or nonces. So this changes nothing unless a private input was queried earlier, or a later query meets a hidden input or output. A tag picks out one place in an attempt, and the input there holds a fresh 256-bit value, which the tries of a round share: $u$, the key, the masked symbols of a first block, a digest or a state. A hidden input holds one that stays uniform given all the views: $u$, the key, a digest that is not shown, or the first block of an unopened column (Theorems 7 and 7′). So for each attempt the two events on inputs cost $Cp$ each. A hidden Keccak output has 1,344 unread bits, which gives the last term.

In the new game the answers do not depend on the inputs, so we can draw them first. The challenges then precede the masks, Good and the aborts depend only on the answers, and nobody reads a failed attempt. Theorem 7 or 7′ gives the distribution that the simulator samples. ∎

The simulator programs the oracle. The theorem is adaptive, since the proof changes the game only on the events that it counts. The attacker may choose each statement and true witness after seeing the earlier views, and may see whether P aborts, though not a failed attempt.

A heuristic step carries over a game and not a simulation. So the form that we use has two histories with the same statements, formats and exports. The opened views of each are within the theorem's error of the same simulated views, so the attacker tells them apart with advantage at most twice that error. If only the suffix's exports differ, we idealize its rank too, and each history adds the error of the next corollary.

**Corollary 17 (the suffix's exports).** After Theorem 16, let the suffix's rank be ideal too. Then the exports are uniform, subject to the tests on challenges, up to an error of $C\nu+2n_m\Lambda Cp$ for chains of $\Lambda$ calls.

*Proof.* Only the suffix now reads its salt, and we answer its calls privately from the salt on. Each of their inputs holds the salt or a later state, as its key or as half of its block. Each answer keeps 256 bits of state unshown, or else its block holds a state. Absorbing calls are not numbered, so one query may meet any of the $\Lambda$. ∎

We conjecture a quantum form of both results: in games that read no verdicts, two histories with the same public values stay indistinguishable. Conjecture Zq, in Section 6 of [the terminal's options](terminal-proof-dials.md), gives a bound and a sketch, by puncturing the oracle as [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) do.

**What a block shows.** For the real hashes, each result takes a heuristic step, on a slice that we have already counted. A game that reads verdicts takes the upper layers' steps first, for two to four in all. The upper layers are computed from the opened view, so, heuristically, a block proof shows only $x$, its format and its length. For the terminals of Section 2, that holds even if their children have been relayed in public.

We have no simulator for the whole proof, however. Ours invents Keccak's answers, while the layer above must prove real Keccak calls. For the same reason, the black-box argument of Section 3.5 gives this step no support.

For the cycle, the block prover first rerandomizes its input. Hiding then also follows from one use of a PRF and the witness indistinguishability of the new proof, which is Assumption WI of [the page on composing terminals](../recursion/terminal-proof-joins.md). The prover must keep that proof to itself, and must not have an outsider evaluate the suffix's tables at the hidden point, since either could link the block to its input. None of this covers failed randomness, faults or side channels.

**Aborts and marks.** P aborts when a challenge is refused or no nonce is found, and aborts depend only on the hashes' answers. Their probability is at most [$2^{-84}$](../../code/recursion/terminal-proof-joins/aborts.out), by the count in Section 7 of the page on composing terminals, or [$2^{-54}$](../../code/short-proofs/terminal-proof-dials/bounds.out) with the encodings of Lemma 11′. A masked layer of one level also misses Good when the divided minors of Section 4.2 share a factor, or none has degree $t-2$. The main case is a common root in $F$, where the matrix drops rank at one of $Q$ points. We estimate the probability as $1/Q$, which is $2^{-20}$ at our smallest field, so P needs five attempts to stay below the first bound, or three for the second. A proof has just one encoding, but its prover can choose among $2^{256}$ proofs of a statement, and so can hide a mark in it.

**The ledger's part.** The theorems apply only to a ledger that keeps these rules. It has to:

- fix, at each upgrade, the circuit digests of the terminal and of its children, keep a registry of ranks, counters and slice numbers, and let no other code make a call in the terminal's slices;
- give equally many layers to all the formats that share a part of $\mathrm{G}$, as Theorem 11 asks;
- derive the list, its order and the table from chain data, and refuse repeats, zero values and empty tables;
- require the smallest format that fits (the tower's capacities are 512, 1,536, 3,072, 6,144 and 12,288), cap the proof's bytes, and have a rule for the public salt;
- check proofs only under a valid block header, and let no identifier depend on the proof.

## 7. Limits, Lean and related work

**Two variants.** Over an inner top (Section 5.1), we [measure](../../code/short-proofs/recursive-backend-block-proof/blocks-times.out) 15.6–16.8 kB for 512 to 12,288 payments with six heuristic steps, or 14.3–14.7 kB with seven.

For the recursive design's 81 kB variant, [a three-layer terminal](../../code/short-proofs/recursive-backend-block-proof/recursive-design) is 15.1 kB and closes a block in 4.0 s on one core, or is 14.6 kB and closes it in 7.7 s. The seal needs [0.60 s](../../code/short-proofs/commit-first-block-proof/block/times.out). These are medians, and each includes about 0.3 s for rerandomizing. The program layer of these terminals is unmasked and the suffix's salt is zero, so a terminal can be linked to the proof that it verifies. Its hiding rests on that proof's, so the block prover must rerandomize first and keep the new proof private. A comparison with other block proofs is in Section 2 of [the commit-first block proof](commit-first-block-proof.md). The suffix is the one that Section 5 of [the terminal's options](terminal-proof-dials.md) gives for that design, and the analysis's assumptions there are stated in Section 5.3.

**What the terminal gives up.** After a rival block, a terminal has to be made again in full. Each back end also loses something (for the Lean, see Section 3 of the page on composing terminals).

- The top holds up to 49,152 payments, against 12,288. Lean has a checker for it, and proves its step in the ideal model. The top also has [a weak quantum bound](short-tower-block.md), under further assumptions. With true randomness, conditions on its layout and a prover that takes least nonces and stops at a failed test, it is witness indistinguishable for every hash (Theorem 10 of [what masked proofs hide](../zero-knowledge/masked-proof-hiding.md)).
- The wrap takes several runs in one block, and Lean likewise has its checker and its step. Under Assumption WI, the last merge hides without an oracle.
- The seal has a fixed length.

The quantum part of the Conjecture in Section 3.5 concerns only the steps of Theorem 11, and not sorted trees or suffixes. So in the table of Section 2 it reaches only the tower's three terminals. Its figure is for one step, with the reduction's time free. For the tower with its top, Section 6 of [the short tower](../recursion/short-proof-tower.md) charges that time and estimates 55.9 to 62.3 bits, at guessed prices, with quantum RAM and caps on checking that no rule enforces. That estimate does not pass to a terminal, which has one step more.

**What it leans on.** Every layer uses our own Theorem 1 or its staggered form, so no figure for a terminal follows from published coding theorems alone.

Every layer also leaves wires uncommitted, if only one AND gate deep in the program's adders. That puts it in the class of protocols for which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir. One of their countermeasures is a challenge hash that is deeper than the circuit. The lag follows that idea, as a heuristic. Hashing the generated call system is likewise the mitigation that [Fenzi](https://eprint.iacr.org/2026/1838) gives for generated statements.

**Whether the circuit files conform.** The prototype admits circuit files on their digest and on tests. The loader recomputes the shapes' errors, and [checkers](../../code/short-proofs/recursive-backend-block-proof/blocks-tests.out) compare the tower's program with the top's, the merged form's with the last merge's, and the cycle's with the seal's circuit. Each fails when a check is deleted. Two things are left to whoever fixes the digest.

- The children's circuit digest is a constant of the files, so a child with some constraints deleted passes under a digest that names it, as the same tests show (compare Section 7 of [the commit-first block proof](commit-first-block-proof.md)).
- The loader also accepts layers that draw challenges from Keccak or hash inputs of several blocks. Theorem 11 does not cover those, and no proof of Section 2 has them.

The prototype does not run in constant time, and it does not clear its inputs from memory. On real blocks of every back end, it [refuses](../../code/short-proofs/recursive-backend-block-proof/blocks-tests.out) our cheating provers. In controls, it accepts a cheat once the check that the cheat aims at is deleted. [The rank of the masked views](../../code/short-proofs/recursive-backend-block-proof/toy.out) on a toy program matches what Theorems 7 and 7′ predict, and it drops when part of the mask is turned off.

**Lean.** The [Lean files](../../lean/short-proofs/recursive-backend-block-proof), with those of [the flat wallet proof](../../lean/short-proofs/flat-wallet-proof), check separate parts of the soundness argument.

- *Single layers*, as interactive proofs with uniform challenges and all messages sent. They prove forms of Theorem 1 and of the staggered test with other constants (`base_bound_gen`, `staggered_one`), and Theorem 3(a) from the conclusion of either (`back_sound`). They also prove Lemma 2, the round errors of Theorem 3′ for an abstract code, where the first level's array is shown to exist and is not decoded, and the soundness parts of Theorems 6, 7 and 13(a) and of Lemmas 9, 10 and 12 (`KL.descent_rbr_sound`, `Lay3.sat`, `FG.layers_sound`, `lookup_one_index`, `lookup_listed_cover`, `suffix_rd`). Lemma 10(a) gives only membership in the table there. The results on the program layer and the suffix are not instantiated at a prototype's front.
- *Parameters.* The results on a layer take a certificate for its shape. The kernel checks one for three program layers of Appendix A (all but that of the 15.6 kB proof) and for two last layers, those of the tower's and the cycle's proofs there. It also checks the conditions on the first level for all 17 two-level shapes, and that the prototype's grinding thresholds at the three program layers satisfy the theorems' hypotheses (`shapes_apart`). The hidden Keccak layers have no certificate in Lean.
- *Programs.* Proved checkers give Lemma 15(a) and the suffix's constraints for the cycle's program. For the tower's, they show that each copy meets the constraints of a given batch verifier with true calls, and that every entry of the list has a slot in such a copy (`client_slots`). That such constraints imply the batch check, for a program that passes the test `checkL` and verifies one registered format, is a separate theorem (`clientL` in [the tower's Lean](../../lean/shared/tower-ledger)), and the two are not joined. That the checkers pass on a program is a hypothesis, and the parsers are not proved. [Compiled](../../code/short-proofs/recursive-backend-block-proof/lean-programs.out), the checkers pass on the cycle's program; on the tower's, the one for the slots passes. The two that compare the tower's program with the batch verifier and tie the slots to its statement are not run on it.
- *A verifier on bytes.* It loads the tower's and the cycle's programs, and has no loader for the merged form. [Compiled](../../code/short-proofs/recursive-backend-block-proof/lean-input.out), it accepts the prototype's proof of a block of 512 payments, and refuses it when the proof, the list or the table is altered. Its loops have fixed bounds, such as 9,999 tries for distinct positions, and it rejects when one runs out. Its last layer is the only layer proved sound, at the two certified shapes, with either kind of tree and with $`\mathrm{G}_0`$ random, as a function from a call's input to all the outputs drawn from it. From an accepted run, the extractor reads out of the log of queries true Keccak calls that satisfy the generated system, except with probability $C(2^{-132}+3p)+2C^2p$ (`fin_step`, whose statement is written out at `Fits.fin_rom`). The collision term is four times that of Theorem 11.

These parts are not composed into a theorem about a whole terminal. The simulator of Theorem 4, Theorems 5, 11 and 15′, Lemmas 12′, 13′, 14 and 15(b), hiding and the prototype's code are outside Lean.

**Related work.** The closest relative of a hidden layer is the self-recursion in [Linea's prover](https://eprint.iacr.org/2022/1633), which proves the verifier of the Vortex commitment of [Belling, Soleimanian and Ursu](https://eprint.iacr.org/2024/185). [Lee, Setty, Thaler and Wahby](https://eprint.iacr.org/2021/030) also shorten a code-based proof with a second proof, as do [Xie, Zhang and Song](https://eprint.iacr.org/2022/1010) in Orion. [Den Hollander and Slamanig](https://eprint.iacr.org/2024/1164) restore Orion's soundness, and [Chen, Bünz, Boneh and Zhang](https://eprint.iacr.org/2022/1355) make it much shorter with pairings. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) cut the Fiat–Shamir hashing in an outer circuit, and [Chen](https://eprint.iacr.org/2025/1905) removes it for lattice folding. Hash-based recursion is developed by [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076), [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) and [Ray and Barreto](https://eprint.iacr.org/2024/1698), and [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) show its limits.

Most of our tools have close relatives too.

- *Samples and two levels:* [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586), by Arnon, Chiesa, Fenzi and Yogev, and the commitments of [Guo et al.](https://eprint.iacr.org/2024/1595), [Zhang et al.](https://eprint.iacr.org/2026/1561), and [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). [Blaze](https://eprint.iacr.org/2024/1609), by Brehm et al., also commits to the rows of an interleaved code, and runs a proximity test on a random combination of them. Like Orion, it builds on the code switching of [Ron-Zewi and Rothblum](https://eprint.iacr.org/2019/1062). Our first level encodes in the polynomial basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), on Cantor's points.
- *Folding and packing:* the inner-product argument of [Bootle, Cerulli, Chaidos, Groth and Petit](https://eprint.iacr.org/2016/263), whose basic step without its commitments is our round $\mathsf{H}$; the fold of [Eagen and Gabizon](https://eprint.iacr.org/2025/385); and the ring-switching of [Diamond and Posen](https://eprint.iacr.org/2024/504).
- *Compilation:* the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), from oracle proofs to non-interactive arguments.
- *Fronts:* the layered sumchecks of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), as refined by [Thaler](https://eprint.iacr.org/2013/351), their Boolean forms by [Hu et al.](https://eprint.iacr.org/2025/717) and [Liu and Zhang](https://eprint.iacr.org/2025/594), their use for Keccak by [Kostrzewa et al.](https://eprint.iacr.org/2025/1764), and the wide digits of [Gruen](https://eprint.iacr.org/2024/108).
- *Look-ups:* the one-hot addresses of [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105), and the indexed look-ups of [Soukhanov](https://eprint.iacr.org/2025/946).
- *Suffixes:* the deferred claims of [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) and [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474), and the points $(z,z^2,z^4,\ldots)$ of [Bootle, Chiesa, Hu and Orrù](https://eprint.iacr.org/2022/420).
- *Masks:* those of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), [Xie et al.](https://eprint.iacr.org/2019/317) and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683), and the composition theorems of [Vashishth and Weiss](https://eprint.iacr.org/2026/307).

## Appendix A. Shapes

The tables give four proofs of Section 2. Their programs have 14,214 BLAKE3 calls (tower), 22,424 (merged form) and 2,020 (cycle), idle calls included. The Keccak layers prove [534 calls](../../code/short-proofs/recursive-backend-block-proof/bounds/figures.out) for the tower, 590 in the merged form with two layers, 671 and 255 with three, and 374 and 203 for the cycle.

The letters of the first table are those of Sections 3.1 and 3.3, with $\eta=2$ and $\mathsf{k}=LD$. The front's field has $s$ bits, $g_q$ is the grinding of the last round in bits, and "st" marks the staggered form. A cap counts nodes in a hidden layer, and units of 256 bits in the last.

| Proof, kB | Layer | $L$, $D$ | $s$ | $k$ | $\kappa$ | $n$ | $t$ | $t_0$ | $a$ | $q$ | $g_q$ | Cap |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| Tower, 17.7 | Second level | 21, 6 | 128 | 858 | 13 | $4\cdot5^8$ | 930 | 338 | 1,201 | 11 | 18.22 | 73 |
| | Last | 23, 5 | 120 | 450 | 15 | $4\cdot2^{21}$ | 348 | st | 708 | 8 | 23.76 | 151 |
| Merged, 18.4 | Second level | 21, 6 | 128 | 1,224 | 17 | $5\cdot5^8$ | 1,290 | 470 | 1,713 | 11 | 20.38 | 77 |
| | Last | 24, 5 | 120 | 390 | 13 | $4\cdot2^{21}$ | 289 | st | 609 | 8 | 22.01 | 142 |
| Merged, 15.6 | Second level | 20, 6 | 128 | 1,224 | 17 | $9\cdot5^7$ | 1,182 | 420 | 1,676 | 13 | 18.82 | 81 |
| | Hidden Keccak | 21, 6 | 126 | 1,134 | 21 | $5\cdot5^8$ | 678 | st | 1,640 | 11 | 19.64 | 77 |
| | Last | 24, 5 | 117 | 240 | 12 | $4\cdot2^{22}$ | 221 | st | 395 | 7 | 24.37 | 136 |
| Cycle, 14.2 | Program | 20, 6 | 128 | 1,574 | 26 | $2\cdot5^8$ | 1,482 | 527 | 2,100 | 13 | 21.02 | 88 |
| | Hidden Keccak | 24, 5 | 120 | 900 | 20 | $3\cdot5^9$ | 565 | st | 1,311 | 9 | 22.91 | 73 |
| | Last | 24, 5 | 116 | 240 | 12 | $4\cdot2^{22}$ | 221 | st | 395 | 7 | 24.37 | 134 |

We [compute](../../code/short-proofs/recursive-backend-block-proof/bounds) each round's error in bits, grinding included.

- In the table, the layers that are not staggered have $s_0=2$ and $\alpha=2\mu=2^{-117.1}$, and grind 17 bits on the sample and on $\gamma$. Theorem 1 gives those rounds at least 207 and 133.38 bits.
- The staggered layers grind 17 bits on the sample and on each projection, or 19.14 on the second projection when $L=23$. We apply Theorem 5 of [the staggered test](projected-quotient-staggered.md), in its letters, with $e=t$, $A=a$, $e'=\kappa D$, $c'=D$ and $r_0=D-1$, and with $\xi$ drawn from all the generators. It gives the three rounds at least 172, 132.7 and 132.1 bits. The round of $\zeta$ is charged $D+1$ for $s_0$, more than Section 3.3 asks.
- The last round of every layer has at least 132.09 bits, and a round of a continuation at least 132.00. The loader sets the grinding of the other rounds from their counts of bad challenges.

The scripts treat all 43 shapes in the folder, those of the other rows of Section 2 and those for the recursive design among them. Every round has at least 132 bits, or 128 in the recursive design's three shapes made for 128 bits.

The first levels follow, in the letters of Section 3.4. Grinding and bits are for the probes, the folds and the positions, in that order.

| Proof, kB | $n$ | $k$ | $w_i$ | $\ell$ | $a_0$ | $\delta$ | $\Delta$ | $q$ | Grinding | Cap | Bits |
|-|-|-|-|-|-|-|-|-|-|-|-|
| Tower, 17.7 | $7\cdot5^9$ | 42,700 | 3, 3, 3 | 8 | 765,590 | 1,529 | 6,671 | 26 | 19, 19, 24.20 | 206 | 149, 132.4, 132.09 |
| Merged, 18.4 | $7\cdot5^9$ | 67,332 | 4, 3, 2 | 7 | 961,373 | 1,918 | 3,168 | 29 | 19, 19, 21.27 | 225 | 151, 132.4, 132.09 |
| Merged, 15.6 | $3\cdot5^9$ | 67,340 | 6, 4 | 9 | 629,404 | 2,511 | 12,881 | 35 | 19, 19, 19.85 | 251 | 149, 132.4, 132.09 |
