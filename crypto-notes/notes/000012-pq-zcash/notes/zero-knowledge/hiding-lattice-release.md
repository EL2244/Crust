# A hiding release for lattice merge proofs

In Tachyon, Zcash's proposed next protocol, proofs pass from hand to hand. A sync service proves part of a wallet's statement, the wallet extends that proof, and a stranger merges it with others. When the wallet hands its proof on, or *releases* it, the service should not recognize its own work there. So [a released proof must be unlinkable](../../goals.md#r18) to the proofs that it was made from. With curves it is enough to fold in a random mask, and anyone can *rerandomize* a proof by folding in another ([Chapter 8](../../08-zero-knowledge.md)).

A lattice commitment binds only short vectors, so a uniform mask will not do. Can a lattice proof still be released in a form that hides its origins and can be merged again? We start from [the closed merge](../recursion/module-sis-closed-merge.md), a Module-SIS proof that verifies two proofs of its own kind, its *children*, and one *step* of an application. Each proof carries a public *set*, such as the values that its transactions publish, and merging two proofs unites their sets. As it stands, the closed merge reveals its witness. We give it a hiding release, and then a much smaller final proof for the block.

## Test the input first, and the fold needs no retry

The closed merge ends with a *fold*. The prover has committed to short vectors $s_j$, its *columns*. It receives a random challenge $c$ and responds with $z=\sum c_js_j$, which must be short too. That response leaks the columns, so our release has two layers. An *inner* proof does the real work, and its response never leaves the prover. An *outer* proof verifies the inner one, with its secrets masked.

We would like the inner challenge to be public, so that the outer proof has no need to mask it. The obstacle is that a fold can come out too long, and the closed merge then tries a new challenge. A challenge that has survived this says something about the columns.

Take two columns of length 1, let the challenge be a pair of signs, and require $\Vert z\Vert\le 1.5$. If the columns are orthogonal, $\Vert z\Vert=\sqrt{2}$ for all signs, and the first challenge always passes. If they are equal, $\Vert z\Vert$ is 0 or 2, and only opposite signs are ever shown.

The two cases have the same column lengths. They differ in their *spectrum*: the matrix of inner products has eigenvalues 1 and 1 in the first, and 2 and 0 in the second. So our prover tests the spectrum of its input once, before any challenge, and refuses the input if it is too large or too concentrated. For an input that passes, a random challenge gives a long fold with probability at most about $2^{-131}$. The inner prover can take the first challenge that it gets, and show it.

Two more ideas complete the release. First, the prover commits to random *shifts* and adds them to most of its hashed challenges, which makes those nearly uniform whatever the hash does. We need this because the circuit computes the hash, so we cannot treat it as a random oracle. Second, the outer proof needs no circuit of its own. It uses the merge circuit with half of the constraints switched off. The other half verifies the inner proof, and some of the wires set free serve as masks. A release can therefore be merged or released again like any other proof.

## What it gives, and where it stops

**Hiding.** A proof has a *public part*, chiefly its set, the application's state and a counter, the *rank*. For every hash function and almost every commitment key, the releases of two inputs with the same public part are within statistical distance $2^{-120.9}$ (Theorem 6). The observer may be unbounded, and so quantum. The inputs must be valid and pass the test, and the prover needs true randomness and exact samplers. The theorem also assumes completeness, and a list of facts about what each message depends on. The circuit of this page is specified but not built. [The lattice-node design](../systems/lattice-node-design.md) builds a fold on top of this release, and we test its forms of these two assumptions on [its prototype](../../code/systems/lattice-node-design/).

**Soundness.** An extractor exists for one interactive step, given a correct circuit (Theorem 7). It rests on Module-SIS and Ring-SIS at our own parameters (Section H), and it covers classical provers only. In strict time and at core-SVP cost, the lattice term is the largest part of its error. The non-interactive recursion is heuristic, since the circuit computes its own challenge hash. That hash is a sponge with a capacity of one field element, at which a published bound for a similar sponge ends close to 125 bits (Section C of [the closed merge](../recursion/module-sis-closed-merge.md)).

**Cost.** With randomness expanded from a seed, that prototype [checks and rerandomizes](../../code/systems/lattice-node-design/times/tables.out) a proof slightly faster than the quicker of [our hash-based proofs](unlinkable-reproofs.md) (Appendix G there), at about five times the bytes. Because the statements differ, the rows are only roughly comparable.

| Rerandomizing a proof | Time | Size |
| --- | --- | --- |
| Lattices | 0.13–0.14 s | 497 kB, not counting the set that it carries |
| Hashes, with a circuit that cannot merge | 0.15–0.22 s | 88–99 kB |
| Hashes, with a circuit that can | 0.38–0.46 s | 100–109 kB |

Theorem 6 calls for about 10 MB of true randomness, and [we compute](../../code/systems/lattice-node-design/randomness.out) that drawing it from the processor's hardware source raises the time to 1.3 s. We describe two ways of shrinking a release. On the design's releases, a second fold yields 253 kB (Section F), and a hash-based *final proof* 83–85 kB in a third of a second (Section G). Neither result can be merged by this circuit, but the design's slim form, at 286 kB, can be (Section H).

**What still shows.** A refusal can leak one bit about a private input (Section C). To show that the recursion ends, we give each proof a public rank that grows at every step. So rerandomizing changes the public part, and a release hides only among those with the same rank (Section D). A sync service can link a release with certainty, by a tag planted in the rank or by a nullifier in the public part. The example application is a toy ledger of nine steps without spend authority, whose step for moving a proof along the chain admits a double spend. Sections D and E describe these faults, with possible repairs for the tag and the double spend.

## Related work

The closest work is [Dall'Ava's](https://eprint.iacr.org/2026/1857) LatticeBlindFold, which makes one lattice fold zero-knowledge and estimates its size at 5.5–8.2 MB. It is a lattice analogue of the blinded folding of [Kothapalli and Setty](https://eprint.iacr.org/2023/573), and [Bünz et al.](https://eprint.iacr.org/2020/1618) give hiding accumulation over curves. For a lattice proof that stands alone, [Biasioli et al.](https://eprint.iacr.org/2026/1289) achieve zero knowledge in about 110 kB.

Our masks build on known tools. We mask sumchecks as [Xie et al.](https://eprint.iacr.org/2019/317) do, and encode field elements with Gaussian digits after [Hwang, Seo and Song](https://eprint.iacr.org/2024/306). The latter build on [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623), whose proofs need no rejection sampling. We keep one rejection step, after [Lyubashevsky](https://eprint.iacr.org/2011/537), for the direction that the digits leave unmasked. [The closed merge](../recursion/module-sis-closed-merge.md#related-work) cites the earlier work on shifting a hash's output.

Random projections that prove a vector short appear in [Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/1183), [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) and [Osadnik](https://eprint.iacr.org/2026/721). Filters on the norm of a challenge appear in [Beullens and Seiler](https://eprint.iacr.org/2022/1341), [Dao et al.](https://eprint.iacr.org/2026/1983) and [Osadnik](https://eprint.iacr.org/2026/1809). Our test of the input is like the test that [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383) apply to a signing key, and [Barbosa et al.](https://eprint.iacr.org/2023/246) analyze provers that abort and restart.

## A. One circuit, three modes

### The closed merge in brief

We keep the notation of [the closed merge](../recursion/module-sis-closed-merge.md), whose Sections A to C have the full definitions.

Arithmetic is in $`\mathbb{F}=\mathbb{F}_p`$, for a 255-bit prime $p$, and in $R_p=\mathbb{F}[X]/(X^{64}+1)$. This ring splits into 64 copies of $\mathbb{F}$, its *slots*. A column $s\in R_p^n$ has $n=2^{11}$ *rows* of 64 coefficients, or $N=2^{17}$ *cells* in all. Its commitment is $U=As$ for a public uniform $A\in R_p^{4\times n}$, and so has 256 field elements. Its *value* at $r\in\mathbb{F}^{11}$ is $V=\tilde{s}(r)$, the multilinear extension of its rows. We write $\Phi_r(s)=(As,\tilde{s}(r))$ for the pair.

Cells are kept small by storing field elements as bytes or as bits. The number that some cells encode is their *reading*. A commitment is compressed by a Ring-SIS *digest* with key $B$, here one commitment to a call, before it enters the sponge $H$ that derives the challenges.

There are $k=31$ columns. They hold the two children, the circuit's wires (eight columns), and three sets written as polynomials: the children's $S_1,S_2$ and the proof's own $S_3$. The circuit has $2^{15}$ constraints. Each takes seven linear forms $m_0,\ldots,m_6$ in the wires and says that $m_0^5+m_1m_2=m_3$, where the fifth power is the sponge's S-box. Each *group* of 32 constraints also says that $\sum(m_4m_5-m_6)=0$.

The prover makes five moves.

1. It commits to all columns but one, and lists the commitments in a message $`\mathsf{G}_1`$. It commits to this message in turn, as $U_a,U_b$, and sends their digest $h_1$. The challenges are $\zeta$.
2. It sends the digest of $U_Y$, the commitment to the last column $Y$. This column holds a projection of the children's responses, chosen by $\zeta$. A small projection shows that their norms can be computed without wrapping modulo $p$. This is the *shortness test*. The challenges are $\eta,\tau,\gamma$.
3. The *constraint sumcheck*, 15 rounds of degree 6, reduces the constraints to seven values $`\bar{m}_0,\ldots,\bar{m}_6`$, the multilinear extensions of the forms at a point $x$. The challenges are $\alpha,\theta,\tau'$.
4. The *row sumcheck*, 11 rounds of degree 3, proves $`\Delta_{\mathrm{row}}=0`$ and ends at a point $r$. Here $`\Delta_{\mathrm{row}}`$ batches the remaining claims by powers of $\theta$. Among them are the *links*, which tie the wires to the commitments.
5. It lists the values $V_j$ in a message $`\mathsf{G}_3`$, commits to it as $U_c$, and sends the digest. The challenges are $\varrho$ and $c$. The response must have $\Phi_r(z)=\sum c_j(U_j,V_j)$ and $\Vert z\Vert\le b_z$.

Each $c_j$ comes from $\mathcal{C}$, the uniform distribution on ring elements with coefficients in $`\{-2,\ldots,2\}`$. Together they are read as base-5 digits from 21 field elements, the *words* of $c$, which must lie in a range that makes the digits uniform. We take $b_z^2=2^{42}-1$, so the Module-SIS norm is $`\beta=652b_z<2^{30.35}`$. At this $b_z$, Lemma 4(b) of the closed merge bounds an honest projection by $2^{34.5}$, which still fits the range $2^{35}$ of $Y$.

The verifier $\mathrm{Ver}$ has five checks: (V1) and (V2) close the two sumchecks, (V3) and (V4) relate the sets, and (V5) compares circuit digests. A proof is the transcript together with the two messages, $U_Y$, the set and $z$. The *decider* checks a proof in full, outside any circuit. A parent checks it inside the circuit, and conditions (C1)–(C6) say that the constraints do so correctly. A flag $f_J$ says whether child $J$ is present, and a constant proof stands in for an absent one. Every proof carries a *header*, which hashes the application's state, and a *name*, which hashes the commitments to its set.

### The modes

We arrange the circuit in two halves. The *lower* $2^{14}$ constraints check child 1, and the *upper* ones check child 2 and the step.

A proof is *public*, *inner* or *outer* (mode P, A or B), and all three modes share the circuit and the key. Two bits tell them apart. The bit $\mathrm{mb}$, 1 for an outer proof, is part of $`\mathsf{G}_1`$, and $\mathrm{Ver}$ tests that it is a bit. The bit $\mathrm{ma}$, 1 for an inner proof, is hashed with the first digest, and whoever verifies supplies it. A parent checks child 1 with $\mathrm{ma}$ equal to its own $\mathrm{mb}$, and child 2 with $\mathrm{ma}=0$. The decider uses $\mathrm{ma}=0$. So only an outer proof reads its child as an inner one.

Eight changes to the closed merge apply in all modes. Most of them make room for a mask.

- **(e1) Shifts.** $`\mathsf{G}_1`$ holds shifts $\sigma\in\mathbb{F}^{54}$. Each of the 33 field elements in $\eta,\tau,\gamma,x,\alpha,\theta,\tau',r,\varrho$, and each of the 21 words of $c$, is the drawn or hashed value plus its shift. The test challenges $\zeta$ have no shift, and depend only on $(\mathrm{ma},h_1)$.
- **(e2) A mask for the response.** $`\mathsf{G}_3`$ holds a pair $(U_0,V_0)$, which is added to $\sum c_j(U_j,V_j)$. So an extra *column 0* enters the fold with coefficient 1.
- **(e3) A mask for the constraint sumcheck.** Its summand gains $`\mathrm{gm}=\sum_{b\le 15,\,1\le e\le 6}a_{b,e}(X_b^e-1/2)`$, which sums to zero over the cube for every $a$. The 90 values $a$ sit in wires that no constraint reads. (V1) now *defines* $`g^{*}`$ as the last claim minus the closing summand, and $`\theta^{11}(\mathrm{gm}(x)-g^{*})`$ joins $`\Delta_{\mathrm{row}}`$.
- **(e4) A mask for the row sumcheck.** The wires and the children's messages take 28 field elements in each row, and one such position, taken over all rows, is a *lane*. Fix three lanes $a_0,a_1,a_2$, and put $`F_1=\tilde{a}_0+E\tilde{a}_1+E^2\tilde{a}_2`$ with $E=\prod X_b$. The prover sends the sum $`\sigma^{*}`$ of $F_1$ before $\theta$, and $`\Delta_{\mathrm{row}}`$ gains $`\theta^{12}(\sum F_1-\sigma^{*})`$. The *free cells* are the entry of every lane in the last row, $\mathbf{1}=1^{11}$, and the entries of these three lanes in the 11 rows that neighbor it on the cube. They have weight zero in every other term.
- **(e5) Masks for the seven values.** Seven wires $u_0,\ldots,u_6$ occur only in upper constraints. These say that $u_0=0$ and $u_1u_2=u_3$, and one group says that $u_4u_5=u_6$. Also $u_0$ is added to the input of one S-box. So each form $m_t$ has a wire $u_t$ to mask it.
- **(e6) The switch.** Upper constraints and groups carry the extra weight $1-\mathrm{mb}$, so an outer proof is free of them.
- **(e7) Idle cells.** The squared norm in (C5) is a sum of 42 Boolean wires. If $\mathrm{mb}=0$, cells $36,\ldots,63$ in each row of $Y$ are *idle*: no term reads them.
- **(e8) The rank.** A counter $\mathrm{st}$, the *rank*, replaces the closed merge's count of nodes in the tree. Upper constraints put $\mathrm{st}$ and each $`\mathrm{st}-f_J\mathrm{st}_J-1`$ in $[0,2^{40})$. If $\mathrm{mb}=1$, lower constraints force that $f_1=1$, that child 1 has $\mathrm{mb}=0$, and that the header, rank and name equal the child's.

The *public part* $\mathrm{pub}$ of a proof is its set, its header with the header's opening, its rank and its name.

### Masked columns

A number has many base-16 expansions if the digits may be any integers, since we can add 16 to one digit and subtract 1 from the next. A random choice among them, which we call the *carries*, blinds a commitment and leaves the reading alone.

Write $\rho_s(x)=e^{-\pi\Vert x\Vert^2/s^2}$, and $`D_{Z,s}`$ for the Gaussian of width $s$ on a set $Z$, the distribution proportional to $\rho_s$. An *element column* stores one field element in each row, as 64 base-16 digits. A *digit block* is six columns $s_0,\ldots,s_5$ that store the integer vector $\sum 16^ts_t$. In both kinds the cells are Gaussian of width $s=150$ among all cells with the required readings. For almost all $A$ and $r$, their commitments and values are then nearly uniform among those that the readings allow (Lemma 13 of the closed merge).

### The inner prover

The inner prover is the public prover with uniform shifts and with noise in three places. It commits to $`\mathsf{G}_1`$ and $`\mathsf{G}_3`$ as four and two element columns, with uniform readings in row $\mathbf{1}$, so its first and last digests cover four commitments and two. It draws the 28 idle cells in each row of $Y$ from $`D_{\mathbb{Z},8}`$. And it takes $`y'\gets D_{\mathbb{Z}^N,6}`$ as column 0. Primes mark what belongs to the inner proof, though $\tau'$ is a challenge in every mode.

There is no nonce with which to try a second challenge. The prover folds only if the words of $c'$ are in range, and otherwise the run restarts, as below. If the response $z'$ has $\Vert z'\Vert>b_z$, or the inner $\tau$ is 0, the whole release aborts.

### The outer prover

The outer proof has the inner one as child 1 and the constant proof as child 2. Of its 31 columns, 22 are masked. Six form a digit block that reads $z'$. The other 16 are element columns: the six that hold the inner messages, nine further lanes, and a mask $\mathrm{mk}$ for the shortness test. We count each of them as a lane, with a free cell in its last row. All other lanes are zero.

The remaining nine columns are public. Four hold the bits of the seven commitments that the inner proof hashes, and two hold $S_3$. The others are the bits behind the name, the column $Q$ with the bits of the inner $\zeta$ and $c$, and $Y$. The links read $\sum 16^tU_t$ as the commitment to the child's response, and tie the child's set commitments to the outer proof's own. The checks (V3) and (V4) are off, and no child's set is evaluated.

The shortness test runs on $z'$, cut into 1,024 blocks of 128 cells. Its projection $(y_l)$ is secret, so the proof shows $`Y_l=y_l+\mathrm{mk}_l`$ for $`l<2047`$. Each $Y_l$ is read from 56 bits, in $[-2^{55},2^{55})$, and $`\mathrm{mk}_l`$ is uniform in the slightly wider range $[-2^{55}-2^{34},2^{55}+2^{34})$.

The shifts, the wires $u$, the values $a$ and the free cells are uniform. The messages $`\mathsf{G}_1`$ and $`\mathsf{G}_3`$ are sent in the clear. The byte column behind $U_b$ lists the shifts beside the commitments to $a_2$ and $\mathrm{mk}$, which no check reads until the fold.

The carries leave one direction unmasked. Let $`g=(16^t)_{t<6}`$. Because the digit block reads $z'$, its component along $g$ is fixed, and it adds $v=c_gz'$ to the response, where $c_g=\sum g_tc_t/\Vert g\Vert^2$ over the six digit columns. But $\Vert g\Vert$ is about $2^{20}$, so $v$ is tiny and rejection sampling removes it cheaply. Let $C$ be the linear map that folds the masked columns by $c$. The prover makes up to 64 *attempts*:

1. Draw $`y\gets D_{\mathbb{Z}^N,s_0}`$ as column 0, with $s_0=8750$. Put $\Phi_r(y)$ in $`\mathsf{G}_3`$, and hash to get $\varrho$ and $c$.
2. Drop the attempt unless the words of $c$ are in range, the elements of $U_c$ are below $2^{254}$, $\Vert C\Vert^2\le 4250$ and $\Vert c_g\Vert\le 32/\Vert g\Vert$, in operator norm. These *filters* do not look at $z'$.
3. Keep it with probability $\min(1,\omega)$, where $`\omega=\rho_{s_0}(y+v)/(M\rho_{s_0}(y))`$ and $M=e^{0.261}$.

A *run* is one inner and one outer proof. A commitment enters its digest as *words* too, its field elements written as integers, and these must be below $2^{254}$. The run *restarts* if such a word, or a word of a challenge, is out of range and is not one that the filters test, if $Y$ is out of range, if all 64 attempts are dropped, if the outer response is longer than $b_z$, or if the output does not parse, as when a cell of the response does not fit two bytes. The release is the first output among 200 runs with fresh randomness. To rerandomize a proof, release it with the identity step.

## B. The spectral test and four lemmas on masks

### When a fold is almost surely short

The fold is a linear map applied to a random vector, so the tail of its length is governed by the map's spectrum. The next inequality is of the kind proved by [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842). We split the cells into blocks, so that each child can be tested by itself. In the bound, $2T$ is the mean of the squared length, and $F$ and $\ell$ measure how concentrated the spectrum is.

**Lemma 1 (spectral test).** Let $X_j$ be the $N\times 64$ matrix of $c\mapsto cs_j$, and let $`X=(X_j)_j`$. Partition all cells into blocks $J$, and let $`X_{j,J}`$ come from the cells of $s_j$ in block $J$. For each column take positive weights with $`\sum_J1/w_{j,J}\le 1`$, over the blocks that meet it. Put $`M_J=\sum_jw_{j,J}X_{j,J}X_{j,J}^{\top}`$ and $T=64\sum\Vert s_j\Vert^2$, let $F\ge\sum_J\Vert M_J\Vert_F$ and $\ell\ge\sum_J\Vert M_J\Vert$, and let $\psi(u)=(-\ln(1-u)-u)/(2u^2)$. For $c\gets\mathcal{C}^k$, $`0<a<1/(2\ell)`$ and $\xi>0$,

```math
\Pr\big[\Vert Xc\Vert^2>2T+2(\xi+4a^2F^2\psi(2a\ell))/a\big]\le e^{-\xi}.
```

*Proof.* A single coefficient $c$ has $\mathbb{E}e^{tc}\le e^{t^2}$, by the proof of Lemma 8 of [the closed merge](../recursion/module-sis-closed-merge.md). Let $\lambda_i$ be the eigenvalues of $XX^{\top}$. A standard Gaussian vector $\gamma$ makes the exponent linear in $c$:

```math
\mathbb{E}e^{a\Vert Xc\Vert^2/2}=\mathbb{E}_{\gamma}\mathbb{E}_ce^{\sqrt{a}\langle X^{\top}\gamma,c\rangle}\le\mathbb{E}_{\gamma}e^{a\Vert X^{\top}\gamma\Vert^2}=\prod(1-2a\lambda_i)^{-1/2}.
```

The product equals $\exp\sum(a\lambda_i+4a^2\lambda_i^2\psi(2a\lambda_i))$, and $`\psi(u)=\sum_{t\ge 2}u^{t-2}/(2t)`$ is increasing. By Cauchy–Schwarz, $`\Vert\sum_JX_{j,J}^{\top}v\Vert^2\le\sum_Jw_{j,J}\Vert X_{j,J}^{\top}v\Vert^2`$, so $XX^{\top}\preceq\sum M_J$. Eigenvalues are monotone in this order, so $\max\lambda_i\le\ell$ and $\sum\lambda_i^2\le F^2$. Also $\sum\lambda_i=T$, and Markov's inequality ends the proof. ∎

### Admissible inputs

We measure squared norms in units of $5461N$, about the mean for a column of uniform bytes. The byte cells form three blocks, according to what they are computed from. Only two wire columns are shared between blocks, and every other column has weight 1. Let $d_J\le 2$ be the degree of the block's set, divided by 4,096. An input is *admissible* if it meets the caps in this table, and that is the test that the prover runs.

| Block | Weights in the shared columns | Cap on the squared norm | Cap on $\Vert M_J\Vert_F^2/64$ | Cap on $\Vert M_J\Vert$ |
| --- | --- | --- | --- | --- |
| 1: child 1 | 1.5 and 10 | $6.4+d_1$ | $6.2+1.04d_1$ | 1.5 |
| 2: child 2 | 4 and 1.7 | $5.95+d_2$ | $6.0+1.04d_2$ | 1.5 |
| 3: the step and $S_3$ | 12 and 3.25 | $1.3+d_3$ | $1.65+1.04d_3$ | 1.5 |

The seven bit columns, $Y$ among them, form a fourth block that needs no test. Bits add at most 0.077 to $T$, and we call the idle cells *typical* if they bring that figure to at most 0.14. The block's matrix commutes with multiplication by the ring's generator, which has no real eigenvalue. So its eigenvalues come in pairs, and it adds at most 0.07 to $\ell$ and 0.1 to $F$.

In all, $T\le 1257.8$, and we can take $F=61.32$ and $\ell=4.57$. With $a=0.0748$ and $\xi=131\ln 2$, Lemma 1 says that except with probability $2^{-131}$,

```math
\Vert Xc\Vert+6\sqrt{N}<2{,}086{,}300.
```

The term $6\sqrt{N}$ leaves room for column 0, and the total is half a percent below $b_z$. [A short script](../../code/zero-knowledge/hiding-lattice-release/hiding_bounds.py) computes this bound and the main constants below. The caps are a choice of parameters, sized for columns that resemble uniform bytes; we have no bound on how often an honest input fails them. The fold of [the lattice-node design](../systems/lattice-node-design.md#column-pads), which adds random pads before applying Lemma 1 to all byte columns as one block, has a bounded failure rate under the hypotheses of Lemma R1 there. Its prototype refuses none of [3,600 honest releases](../../code/systems/lattice-node-design/tests/release_counts.out) of nine kinds.

### Why the masks suffice

For a lattice $K$ with dual $`K^{*}`$, put $`\Theta_s(K)=\rho_{1/s}(K^{*})`$. When this is close to 1, a Gaussian of width $s$ gives every coset of $K$ nearly the same mass (Lemma 10(a) of the closed merge). That is how the idle cells blind the inner commitment to $Y$.

**Lemma 2 (idle cells).** For all but a fraction $2^{-9000}$ of keys $A$, the integer columns supported on cells $36,\ldots,63$ map onto $R_p^4$, with a kernel $K$ that has $\Theta_8(K)\le 1+2^{-270}$. On every coset of $K$, atypical points have a share below $2^{-780}$ of the Gaussian mass.

*Proof.* Repeat the proof of Lemma 12 of the closed merge with $f=0$, width $s=8$ and $t=14$ even cells. A row vanishes at a slot with probability at most $8^{-14}+2^{-500}$, so the mean excess in that proof is below $2^{-20900}$. Also $\Theta_8(\mathbb{Z})\le 1+2^{-288}$.

For the tail, let $m=28n$ and $\kappa=1.208$. An atypical point has $\Vert x\Vert^2>\kappa ms^2/(2\pi)$, and hence $`\rho_s(x)\le e^{-m(\kappa-1)/2}\rho_{s\sqrt{\kappa}}(x)`$. By Lemma 10(b) of the closed merge, $`\rho_{s\sqrt{\kappa}}(K+t)\le\kappa^{m/2}\rho_s(K)`$. The two factors multiply to less than $2^{-787}$. ∎

A shift makes a challenge uniform only if the hash's input tells nothing about the shift, and the outer shifts are committed in plain bytes. What protects them is their company: the two masked commitments in the same column are 512 nearly uniform field elements.

**Lemma 3 (commitments blind the digest).** Let 256 fixed rows of a byte column spell 512 uniform elements. For all but a fraction $2^{-9000}$ of keys $A$, the column's commitment is within $2^{-9000}$ of uniform, given the other rows.

*Proof.* Take two independent samples, and let $j$ count the slots at which all 256 row differences vanish. The mean $\chi^2$-divergence from uniform, over $A$, is $\mathbb{E}p^{4j}-1$.

A row difference has norm at most $255\cdot 8=2040$. If $j\ge 3$, a nonzero one has field norm at least $p^3$, and so norm at least $p^{3/64}>3800$. So all rows agree, and this case contributes $p^{256-512}$.

For $`j\in\{1,2\}`$, fix a slot, a row of one sample, and the 48 cells of the other's row whose index is not divisible by 4. Two completions that both vanish would differ by a nonzero $g(X^4)$ of norm at least $p^{1/16}>1020$, which is too long for 16 byte differences. So a row vanishes with probability at most $256^{48}/p^2$. One of the 64 slots must vanish in all rows, so with $p>2^{254}$ this case contributes $`64p^8(256^{48}/p^2)^{256}<2^{-29700}`$. Markov's inequality at $2^{-18000}$ finishes the proof. ∎

The row sumcheck shows 50 field elements that involve the lanes: $`\sigma^{*}`$, three coefficients in each of 11 rounds, and the readings of the 16 element columns' values, which we call the lane values. They satisfy one equation, (V2). The element columns have $16+3\cdot 11=49$ free cells, which is just enough if none is wasted.

**Lemma 4 (three lanes).** Let the 49 free cells enter the row summand as $F_0+\theta^{12}F_1$. Let $F_0$ be affine in them, with a linear part that is a function of the outer challenges and the shown inner challenges (Section C), of degree at most 11 in $\theta$. Then the affine map from the free cells to $`\sigma^{*}`$, the 33 sent coefficients and the 16 lane values at $r$ is injective, outside a set of $(\theta,r)$ that the other challenges determine and that has probability at most $407/p$.

*Proof.* Suppose that all $r_b\ne 0$, which fails with probability at most $11/p$, and take a kernel vector. A lane with one free cell has value $\prod r_b$ times that cell, so 13 cells vanish. On the other 36, a maximal minor is a polynomial in $\theta$ of degree at most $33\cdot 12=396$, whose top coefficient is the same minor for $F_1$ alone. So it is enough to show that the map for $F_1$ alone is injective.

For a kernel vector of that map all round polynomials vanish, since the zero claim fixes the coefficient that is not sent. Put $`P_i=\prod_{b<i}r_b`$ and $`L_e(X)=\tilde{a}_e(r_1,\ldots,r_{i-1},X,1,\ldots,1)`$. Suppose that $L_e(r_i)=0$ for each $e$ and that the neighbors above $i$ vanish, as holds at $i=11$. Then $L_e=\beta_e(X-r_i)$, and the polynomial of round $i$ is $\sum_eP_i^eX^eL_e(X)$, so all $\beta_e=0$. Hence $L_e(0)$, which is $P_i$ times neighbor $i$, vanishes, and so does $L_e(1)$. The supposition passes to $i-1$, and at the end row $\mathbf{1}$ vanishes too. ∎

[Lean](../../lean/recursion/module-sis-closed-merge/) proves the lemma for any number of lanes, rounds and powers of $\theta$, when each round omits its linear coefficient (`readings_injective_power`). At our parameters it gives $407/p<2^{-245}$ (`three_lanes_pasta`). The count in step (7) below is `onto_up`, for $\theta\ne 0$.

Last, the shortness test stays sound under its mask, and an honest projection fits within the mask's margin of $2^{34}$.

**Lemma 5 (masked shortness test).** Fix $N$ cells and $\mathrm{mk}\in\mathbb{F}^{2047}$ before $\zeta$. If some cell's centered representative exceeds $2^{109}$ in absolute value, then all $`y_l+\mathrm{mk}_l`$ lie in $[-2^{55},2^{55})$ with probability at most $2^{-135}$. If the cells form an integer vector of norm at most $b_z$, then $\vert y_l\vert\le 2^{33.5}$.

*Proof.* The proof of Lemma 3 of the closed merge uses only that two passing values differ by at most $2\Upsilon$ in each coefficient, so it allows fixed offsets. Argue as in Lemma 4 there, first with $(\ell,g,h)=(128,4,16)$ and then with $(668,9,38)$ and $\Upsilon=2^{55}$. The projection has degree at most 1,882. Each cell enters a coefficient with weight at most 16, and $16\sqrt{N}b_z\le 2^{33.5}$. ∎

## C. A release shows only its public part

An *input* is two children, a step and its witness. It is *valid* if an error-free decider accepts the children, the step is true, the words of the commitments to $S_3$ are below $2^{254}$, and the prover's set and commitment routines return no error.

The *view* $W$ is everything that the outer proof sends, together with $Y$, the inner commitment $`U'_Y`$ and the *shown* inner challenges $\eta',x',\alpha',r',\varrho',c'$, which are 50 field elements. The inner proof's $\tau,\gamma,\theta,\tau'$ are *hidden*.

### Hypotheses

- **(c) Completeness.** On valid inputs, and at all challenges with $\tau\ne 0$, every claim of both provers is true, for all $u$, $a$ and free cells.
- **(s) Sampling.** The samplers, the filters and the spectral test are exact, and the randomness is true and fresh. Timing and refusals are not observed.
- **(t) Shape.** Each message depends only on what the design intends:
  - Each *scalar* that the inner proof sends, meaning a sumcheck coefficient or a claimed value that is hashed directly rather than through a digest, is a function of the input, $\zeta'$ and the earlier inner challenges. The inner proof's 31 folded columns depend only on the input, $\zeta'$ and the idle cells.
  - The outer readings and scalars depend on the outer shifts only through the challenges. The outer summands use masked columns only through their readings, and only $U_b$ and the fold use the commitments to $a_2$ and $\mathrm{mk}$.
  - In the outer row summand no lane multiplies a masked reading, and the free cells enter as Lemma 4 requires.
  - Every item of $W$ that the simulator below does not draw is *derived*: it is a function of drawn items and $\mathrm{pub}$.

Hypotheses (c) and (t) are facts about a circuit; the circuit of Section A is specified here but not built. Appendix G of [the lattice-node design](../systems/lattice-node-design.md#3-one-step-of-the-fold) establishes (t) for the fold as built there, from three program-checked facts about its tables. On its provers, for a merge and an identity step, we [test its forms of both hypotheses](../../code/systems/lattice-node-design/tests/shape.out). For (c), both provers' claims remain true when any one of the 33 challenges in $\mathbb{F}$ is set to 0, 1 or $-1$, except for $\tau=0$. For (t), we fix the challenges and run each prover twice. Fresh shifts, carries, idle cells and column 0 leave its scalars unchanged. The maps in steps (5) to (7) below are affine where we tested them, with ranks 7, 90 and 49, and the last has the same linear part for two different inputs.

The last clause of (t) says that our list of secret-dependent items is complete. It holds, for example, of the claims about the circuit and the digest key that a proof passes to its parent, because all steps share one circuit. The test rebuilds a release, byte for byte, from $\mathrm{pub}$ and the items that the simulator draws. What the theorem adds is that these items, all of them computed from secrets, together have a distribution that hardly depends on which valid input produced them.

### The simulator

One run of the simulator $\mathsf{S}(\mathrm{pub})$ draws the following uniformly: the 22 masked commitments, $`U'_Y`$, the shown inner challenges, the outer shifts, $Y$ within its range, the 90 and 33 coefficients of the two sumchecks, $`\bar{m}_0,\ldots,\bar{m}_6`$, $`\sigma^{*}`$, and the masked values $V_j$ subject to (V2). It takes the other challenges from $H$. It restarts with probability $1-(1+2^{-21})^{-2047}$, as often as a real $Y$ falls out of range.

In an attempt it draws $(U_0,V_0)$ uniformly, applies the filters, and keeps the attempt with probability $1/M$. It then draws $z^{\circ}$, which is $z$ minus the fold of the public columns, from $`\rho_{\Sigma}(x)=e^{-\pi x^{\top}\Sigma^{-1}x}`$ on the required coset of $\ker\Phi_r$. Here $\Sigma=s_0^2I+s^2C\Pi C^{\top}$, and $\Pi$ projects onto the span of $\Lambda$, the lattice of masked cells whose readings are zero. All the restart tests are applied to $W$.

Let $f(W)$ be the probability that one run outputs $W$, and let $`\varrho_{\mathsf{S}}=\sum f`$ be the probability that it outputs anything. The simulator makes up to 200 runs, and outputs $\bot$ if all restart.

**Theorem 6 (hiding).** Assume (c), (s) and (t). Let $A$ lie outside the exceptions of Lemmas 2 and 3 and of Lemma 12 of [the closed merge](../recursion/module-sis-closed-merge.md), which together are a fraction below $2^{-7999}$ of keys. For every hash $H$, every digest key $B$ and every valid admissible input, the release is within statistical distance

```math
2^{-129.6}\min(200,1/\varrho_{\mathsf{S}})
```

of $\mathsf{S}(\mathrm{pub})$. This is always below $2^{-121.9}$, and it is below $2^{-128.5}$ if $`\varrho_{\mathsf{S}}\ge 1/2`$. The releases of two such inputs with the same $\mathrm{pub}$ are within twice the bound.

The simulator samples short preimages under $A$ and is not efficient. So the useful claim is the last one, statistical witness indistinguishability. It covers all valid admissible children, even ones that the observer crafted. Over several releases the distances add. A secret that $\mathrm{pub}$ determines, such as the key behind a nullifier, is the same in every honest input with that $\mathrm{pub}$. To argue that it stays hidden takes an efficient simulator. Lemma Sim of [the lattice-node design](../systems/lattice-node-design.md) builds one for that design's fold, and for public parts that its identity step can release, from short vectors in the kernel of $A$, given as advice, under an assumption on its rate of success that is tested there.

### The proof

We fix a view and add up the probabilities of all the random tapes that produce it. Each uniform mask is forced to exactly one value. Each Gaussian is confined to a coset of a lattice, and all cosets weigh nearly the same. So the total is nearly the simulator's, whatever the input. The one other place where the input matters is the chance of a long inner fold, which Lemma 1 bounds.

*Proof.* In this proof, Lemmas 10 to 16 are those of the closed merge. We use that page's smoothing width $`s_{*}=5.86`$, for which $`\Theta_{s_{*}}(\mathbb{Z})\le 1+\epsilon_1`$ with $\epsilon_1=2^{-154.6}$, and its quantity $`\delta=\delta_{s_{*}}(r)`$, which measures how far the value of a Gaussian vector at $r$ is from uniform (Lemma 11). Put $\epsilon=N\epsilon_1+64\delta+2^{-9000}$, and let $P(W)$ be the probability that one real run outputs $W$.

**(0) Bad challenges.** (V2) is affine in the lane value of $a_0$, with coefficient $\theta^{12}$ plus lower terms that the challenges fix. Call the outer challenges *bad* if this coefficient is 0, $\tau=0$, some $`x_b\in\{0,1\}`$, the map of Lemma 4 is not injective, or $\delta>2^{-20}$. By Lemma 11, uniform challenges are bad with probability below $2^{-225.5}$, and they have $`\mathbb{E}\,2^{11}\delta\le 2^{-235}`$.

The hashed challenges are nearly as good. The commitments to $a_2$ and $\mathrm{mk}$ are uniform in $\mathsf{S}$. In the real run they are pointwise uniform within a factor $1+2^{-130}$, given all readings (Lemma 13, for the commitment alone), and before $r$ their carries enter only $U_b$. By Lemma 3 we may replace $U_b$ by a uniform value independent of $\sigma$, and $h_1$ depends on $\sigma$ only through $U_b$. Then Lemma 15(b) makes the challenges up to $r$ uniform, for every $H$ and $B$. Attempts and restarts only remove mass. So bad views and the $\delta$ terms cost less than $2^{-224}$ under both distributions. At good challenges (V2) has exactly $p^{1407}$ solutions in the masked values.

Now fix a consistent view $W$ with good challenges. Steps (1) to (8) sum the probabilities of the tapes that give $W$ in a single attempt, with the attempt weighted by $\omega$ rather than $\min(1,\omega)$.

**(1) The inner shifts give the inner challenges.** For each value of the four hidden challenges, run the inner prover forward. Its digests are derived, and by (t) its scalars depend only on the input and the challenges. So exactly one $\sigma'$ fits. That gives weight $p^{-54}$ for each of $p^4$ values.

**(2) The idle cells give $`U'_Y`$.** They lie on a coset that $`U'_Y`$ fixes. It has mass $(1\pm 2^{-269})p^{-256}$, by Lemmas 2 and 10(a).

**(3) The inner column 0 gives $\Phi_r(z')$.** By Lemma 13 the digit block needs $\sum 16^t(U_t,V_t)=\Phi_r(z')$. This puts $y'$ on a coset of $\ker\Phi_r$, which has mass $(1\pm 1.01\epsilon)p^{-320}$ by Lemma 12.

Let $\pi(W)$ be the weighted share of the choices in (1) to (3) for which the inner $\tau$ is nonzero and $\Vert z'\Vert\le b_z$, and fix one such choice. All readings are now fixed, except $\mathrm{mk}$, $u$, $a$ and the free cells.

**(4) The mask $\mathrm{mk}$ gives $Y$.** We need $`\mathrm{mk}_l=Y_l-y_l`$, which is in range by Lemma 5. Its weight $(2^{56}+2^{35})^{-2047}$ is the simulator's weight for $Y$, times the probability that it does not restart there.

**(5) The wires $u$ give the seven values.** The map $`u\mapsto(\bar{m}_0,\ldots,\bar{m}_6)`$ is affine and triangular. Each diagonal entry is the multilinear weight $\mathrm{eq}(x,\cdot)$ of a constraint, which is nonzero at good challenges. No constraint reads $a$ or a free cell, so exactly one $u$ fits.

**(6) The values $a$ give the constraint sumcheck.** In round $b$ the mask adds $`2^{15-b}\sum_ea_{b,e}(X^e-1/2)`$ and a constant from earlier rounds, since the terms in later variables sum to zero. The map from $`a_{b,\cdot}`$ to the sent coefficients $0,2,\ldots,6$ is a bijection. So exactly one $a$ fits, and $`\mathrm{gm}(x)=g^{*}`$ by (c).

**(7) The free cells give the row sumcheck.** By (c), the honest row sumcheck at $W$'s challenges passes (V2) for all free cells, with $\tilde{z}'(r)$ as in $W$. So the map of Lemma 4 lands in a hyperplane of dimension 49 that contains $W$'s values. It is injective, so exactly one choice fits. Steps (5) to (7) have forced $7+90+49$ field elements, and weigh $p^{-146}$.

**(8) The carries and column 0 give the rest.** Write the masked cells as $x^{\perp}+x$. Here $x$ lies in the span of $\Lambda$, of dimension $m$, and $x^{\perp}$ is $`(g_tz'/\Vert g\Vert^2)_t`$ on the digit block and zero elsewhere. Then $Cx^{\perp}=v$, and the view forces $y$, with $y+v=z^{\circ}-Cx$.

Both traces of $z'$ now cancel. The weight $\omega$ turns $`\rho_{s_0}(y)`$ into $`\rho_{s_0}(y+v)/M`$. And the sampler's normalizer is $\rho_s(x^{\perp})s^m/\det\Lambda$ within $1\pm 2^{-300}$, by Lemma 10(c),(d) at width $150/17$, which removes the factor $\rho_s(x^{\perp})$. What remains to be summed is $`\rho_s(x)\rho_{s_0}(z^{\circ}-Cx)`$.

By (3), (7) and Lemma 13, $x$ ranges over a coset of $\Lambda^0=\Lambda\cap\ker\Phi_r$. This lattice has index $p^{16\cdot 319+5\cdot 320}=p^{6704}$ in $\Lambda$, and $`\ln\Theta_{17s_{*}}(\Lambda^0)\le 21\epsilon`$. The filter on $C$ keeps the summand wide enough to smooth it:

```math
\Vert x\Vert^2/s^2+\Vert Cx\Vert^2/s_0^2\le(150^{-2}+4250\cdot 8750^{-2})\Vert x\Vert^2\le\Vert x\Vert^2/(17s_{*})^2.
```

So Lemma 10(a) replaces the sum by the integral divided by $\det\Lambda^0$. The integral is a convolution of Gaussians, $`s^ms_0^N\rho_{\Sigma}(z^{\circ})/\sqrt{\det\Sigma}`$, and this step weighs $`p^{-6704}\rho_{\Sigma}(z^{\circ})/(M\sqrt{\det\Sigma})`$. In $\mathsf{S}$ the coset's normalizer is $(1\pm 1.01\epsilon)p^{-320}\sqrt{\det\Sigma}$, whose power of $p$ cancels that of the uniform $(U_0,V_0)$.

The powers of $p$ agree. Steps (5) to (8) and (3) give the exponent $146+6704+320=7170$. The simulator's commitments, scalars and values give $22\cdot 256+131+1407=7170$. The factors $p^{-50}$, $p^{-256}$ and $p^{-54}$, for the shown inner challenges, $`U'_Y`$ and the outer shifts, occur on both sides.

**(9) From one attempt to 64.** Fix the state before the attempts, with $\Vert z'\Vert\le b_z$. Up to the decision to keep it, an attempt's fate depends on $y$ only through its class $\Phi_r(y)$, and otherwise only on the view. On a class that passes the filters, $v$ is fixed with $\Vert v\Vert\le 63.9$, and $\omega$ has mass $(1\pm 1.01\epsilon)p^{-320}/M$.

The real prover clips $\omega$ at 1. With $y''=y+v$, the event $\omega>1$ forces $-\langle y'',v\rangle>t=s_0^2\ln M/(2\pi)-\Vert v\Vert^2/2$. Completing the square on the coset, as in Lemma 16, bounds its share by $`1.01e^{-\pi t^2/(s_0^2\Vert v\Vert^2)}<2^{-146}`$.

So the probability $b$ that an attempt ends the loop is within a factor $1\pm(1.01\epsilon+2^{-146})$ of the simulator's. The output mass is the one-attempt mass times $`G(b)=\sum_{t<64}(1-b)^t`$. Since $G$ decreases while $bG(b)\le 1$ increases, $G$ moves by at most the same factor, and clipping removes at most $2^{-145.9}$. Every restart is a test on $W$ or was matched in (4). So on good views $P=(1\pm\epsilon')f\pi$ up to clipping, where 24 terms $\epsilon$ add up to $\epsilon'\le 2^{-132.9}+2^{11}\delta$.

**(10) The abort.** On every coset in (3), $\Vert y'\Vert\le 6\sqrt{N}$ except for a share $2^{-N}$, by Lemma 10(b). So $1-\pi$ is at most $1/p+2^{-779}$ plus the share of typical idle cells with $\Vert Xc'\Vert>b_z-6\sqrt{N}$. Of the view, that share depends only on the inner message commitments, $`U'_Y`$ and $c'$. The marginal of $f$ on these items is at most the uniform distribution, under which words in range give $c'\gets\mathcal{C}^{31}$. The folded columns depend on the input, $\zeta'$ and the idle cells, and not on $c'$. So Lemma 1 gives $\sum f(1-\pi)\le 1.001\cdot 2^{-131}$.

The probability of a real abort has the same bound. By (1), (2) and Lemma 13 for the commitment alone, the inner commitments and challenges are pointwise uniform within a factor $1+2^{-127}$.

**(11) The sum.** We have $`\Vert P-f\Vert_1\le 1.001\cdot 2^{-131}+2^{-132.9}+2^{-144}<2^{-130.65}`$. A run ends in a view, a restart or an abort. Over these outcomes the distance $d_1$ is at most this sum plus the probability of an abort, and so below $2^{-129.6}$. For $\nu$ runs, switching the first run and then the later ones gives $`d_{\nu}\le d_1+(1-\varrho_{\mathsf{S}})d_{\nu-1}`$. ∎

The factor 200 is the price of allowing every hash. Since $\zeta$ has no shift, a malicious $H$ can force $`\varrho_{\mathsf{S}}=0`$, and it can also leave no input admissible. For a benign hash almost every restart comes from a $Y$ out of range, which has probability $1-(1+2^{-21})^{-2047}\approx 0.001$, giving $`\varrho_{\mathsf{S}}\approx 0.999`$. Built without its cap on challenges, the design's prototype restarted [5 times in 3,600 releases](../../code/systems/lattice-node-design/tests/release_counts.out), each for this reason.

With restarts so rare, fewer runs would do, and two small changes reach $2^{-128}$ for every hash. The same caps allow $\xi=134\ln 2$, with the bound 2,095,820, which makes $`d_1<2^{-131.94}`$. With at most seven runs, two inputs are then within $2^{-128.1}$. At $`\varrho_{\mathsf{S}}=0.999`$, all seven restart with probability about $2^{-70}$.

### Randomness in practice

The prototype of the lattice-node design falls short of (s). Its filters and its test of the input use double precision, and its samplers cut off the Gaussian's tails, a loss that Lemma (tail cuts) of [the lattice merge proof](../recursion/lattice-proof-node.md) bounds. [Tests](../../code/systems/lattice-node-design/tests/sampler_checks.out) compare the samplers and the rejection step with their exact laws, and the filters and the test of the input with explicit matrices. The prototype is not constant time, and the inner prover's time shows how many children it has. It expands $A$ from fixed strings. Its decider compares commitments under a private random functional, which lets a false commitment through with probability approximately $1/p$ per try.

Above all, it expands its randomness by ChaCha20. The key is an HMAC, under the prover's secret key, of a hash of a random tape, the entire request and the running code. Its hiding is therefore computational, and rests on that cipher and hash. The tape must be fresh, and the key must depend on the code, because two builds whose floating point differs can derive, from a single seed, different releases that share their masks.

A release draws [9.7 MB](../../code/systems/lattice-node-design/tests/release_counts.out) on average, a volume at which a 128-bit block cipher in counter mode would cost the proof some bits. At 10 MB one AES key produces $q\approx 2^{19.25}$ blocks, so a proof that treats the permutation as a random function loses $q^2/2^{129}\approx 2^{-90.5}$ per release, even for an ideal cipher.

A wallet could get true randomness quickly by storing a pool ahead of time, and that is our only fast route to the statistical bound. But a restored or cloned wallet reuses its pool. If $\mathrm{mk}$ comes from a fixed position in the pool, it cancels between two of our releases, and their values $Y_l$ differ only by the difference of their secret projections $y_l$. By Lemma 5 all 2,047 differences are at most $2^{34.5}$, which for independent releases has probability about $2^{-20}$ each, so anyone can link the two. The repair is to XOR the pool with the seeded stream, which [costs about 1 ms](../../code/systems/lattice-node-design/randomness.out). A fresh pool stays uniform, so Theorem 6 applies, and a reused pool falls back to computational hiding.

### What a refusal leaks

Theorem 6 is about inputs that pass the test. Whether an input passes is one more bit. Since blocks 1 and 2 each depend on a single child, a child cannot influence the verdict on its sibling. But the bit can still say something about our prover's secrets, in three ways.

1. In a wallet, the children are its own unreleased proofs, so one block can mix a secret with a set that a stranger supplied. By shaping the set, the stranger can make the verdict depend on the secret. Making a real child of a finely tuned shape would need a short basis for the lattice of $A$.
2. Block 3 depends on the step, which may be private. In [a test](../../code/systems/lattice-node-design/tests/steering.out) of the design's fold with no pads, words shaped by a co-payer push the step's block past its cap. In [another](../../code/systems/lattice-node-design/tests/pad_leaks.out), a step that reads a programmed set at a private point and copies the value to many wires is refused precisely when the point is one of 1,000 chosen by the set's maker.
3. The two children fill different wires and have different caps, so the verdict can show a child's position.

Three measures would narrow these leaks: release every private proof before building on it, which adds one outer proof apiece, or [about 60 ms](../../code/systems/lattice-node-design/times/tables.out); test a stranger's proof against both positions on receipt; and give each set a separate block, for which [we compute](../../code/zero-knowledge/hiding-lattice-release/hiding_bounds.py) a $b_z^2$ roughly a third larger. Rules F in Part 4 of the page on [the lattice merge proof](../recursion/lattice-proof-node.md) take up the last two, for a version with a registry of step circuits and three sets.

## D. Soundness of one step

Masks give a cheating prover new freedom, and an outer proof switches off half of the constraints. Even so, most of the extractor for [the closed merge](../recursion/module-sis-closed-merge.md) carries over, because each mask is fixed before the challenges that test it. The new difficulty is in rewinding the fold. Its challenge now includes shifts, and the extractor learns them only when the prover succeeds.

Rewinding yields a *loose opening* of a commitment $U$: a vector $\bar{z}$ of norm at most $2b_z$ with $A\bar{z}=\bar{c}U$, where $\bar{c}$ is 1 or an invertible difference of two challenges. Its *opened column* is $\bar{z}/\bar{c}$. A difference fails to be invertible with probability at most $\mu$, and $`\mu<2^{-141.5}`$ by Lemma 2 of the closed merge, whose hypothesis [a program](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) checks by exhaustive search. A *solution* is a nonzero $x$ that solves one of two problems: Module-SIS, where $Ax=0$ and $\Vert x\Vert\le\beta$, or Ring-SIS, where $x$ has cells in $`\{-1,0,1\}`$ and digest zero.

Let $\mathcal{R}(\mathrm{ma})$ be the closed merge's relation on proofs, changed by (e1)–(e8) and without its requirement that $S_3\ne 0$. So $\Phi_r(z)=(U_0,V_0)+\sum c_j(U_j,V_j)$, and the shifted words of $c$ are in range. If $\mathrm{ma}=1$, the messages are read in base 16 from six opened columns. The relation $`\mathcal{R}_H(\mathrm{ma})`$ adds that the challenges come from $H$.

Condition (C′) says that the circuit is correct. It consists of (C1)–(C6) with the same changes, and three facts about the layout: each row holds at most 100 variables, the polynomial that batches the links gives them distinct exponents below $2^{13}$, and every condition on child 1 lies in the lower constraints. The fold of the lattice-node design has its own form of (C′), Condition (T) of [its Appendix G](../systems/lattice-node-design.md#3-one-step-of-the-fold), which [two programs](../../code/systems/lattice-node-design/fold-check/) test. That fold also refuses [forgeries](../../code/systems/lattice-node-design/tests/fold_forgeries.out) that lie in one place and cover the lie in another.

The extractor outputs the children, their sets and a witness for the step. Whether this tuple is *good* for a proof depends on its mode.

- If $\mathrm{mb}=0$, each child that is present lies in $`\mathcal{R}_H(0)`$, an absent child has the set polynomial 1, and the step and (e8) hold as field equations.
- If $\mathrm{mb}=1$, child 1 lies in $`\mathcal{R}_H(1)`$, has $\mathrm{mb}=0$, and has the same header, rank, name and set as its parent.

The *cost* of an algorithm is the expected number of times that it runs the prover.

**Theorem 7 (one step).** Assume (C′) and fix $\mathrm{ma}$. For every prover against a verifier that draws uniform challenges, there are an extractor of cost 33 and a solver of cost 99 such that the probability that the prover's output lies in $\mathcal{R}(\mathrm{ma})$ and the extracted tuple is not good is at most

```math
2^{-135}+31\mu+2^{16.3}/p+\Pr[\text{the solver outputs a solution}].
```

The first three terms sum to less than $2^{-134.5}$. This is for one try of the last move. If the prover may try it up to 256 times, the figure [becomes](../../code/recursion/lattice-proof-node/constants.py) $2^{-128.6}$, at up to 256 times the cost.

The last term is about a solver in expected time. Stopping it after $99/d$ runs adds $d$, by Markov's inequality. Suppose that a run takes time $t_P$, and that a lattice problem is solved with probability at most the time spent divided by its [core-SVP cost](../../conventions.md#lattices) $\mathcal{W}$. At the best $d$ the two terms then come to $2\sqrt{99t_P/\mathcal{W}}$. With the estimated block size 782 of Section H, this [reaches](../../code/zero-knowledge/hiding-lattice-release/soundness_bounds.py) 1/2 at $t_P=2^{217.7}$. With the guaranteed sizes 462 and 473, whose reduction keeps a third of the probability, it does so at $2^{122.5}$. At $t_P=2^{27}$, roughly the cycles of one public proof, it is $2^{-96.4}$ or $2^{-48.8}$. So in strict time this term outweighs the other three.

Theorem 7 is Theorem C′ of [the lattice merge proof](../recursion/lattice-proof-node.md), and the full proof is there. It follows the proof of Theorem 5 of the closed merge, step by step, and we say here where the masks and modes enter.

**Step 0 (digests bind).** Two proofs with the same digest read the same message, or give a solution. This holds for any number of commitments, read in either base.

**Steps 1 and 2 (opening the columns, and fixing them in time).** To redraw $c_j$ alone, the extractor must know the shifts. After a success, it reruns the prover from the state before the last challenges until the next success. This *reference run* reads shifts $\sigma$, and a first run that read others gives a solution, by Step 0. The extractor then opens column $j$ by redrawing the 64 digits of $c_j$ in the shifted words and subtracting $\sigma$, until a run succeeds and reads the same messages. The reference is independent of the first run's last challenges, so the shifts are as good as sent in the clear, and the cost is $1+1+31=33$ (Lemma (reference run) there). The mask $(U_0,V_0)$ cancels when two responses are subtracted. The solver repeats the extractor from the states after the first two digests, at $2\cdot 33$ more.

**Step 3 (all the equations hold).** The first digest binds $\sigma$, $a$, $u$, $\mathrm{mk}$ and $\mathrm{mb}$. So the shifted challenges are uniform, and each summand is fixed before its sumcheck. The values $`\sigma^{*}`$ and $`g^{*}`$ precede $\theta$, so the coefficients of $\theta^{11}$ and $\theta^{12}$ in $`\Delta_{\mathrm{row}}`$ vanish with the rest, and $`\mathrm{gm}(x)=g^{*}`$. Hence (V1) holds for the true summand plus $\mathrm{gm}$, which has degree 6 and sums to zero. The polynomials tested in this step have degrees that sum to at most

```math
162+33+2065+90+32770+8191+2047+894+16384+16382<2^{16.3}.
```

**Step 4 (reading the children).** If $\mathrm{mb}=0$, all the constraints hold, so $u_0=0$ and the S-box has its true input. Lemma 4 and Step 4 of the closed merge then apply, and the 42 Boolean wires put each squared norm in $[0,b_z^2]$.

If $\mathrm{mb}=1$, the lower constraints hold. Take the child's response to be $\sum 16^ts_t$, as centered integers. It and $\mathrm{mk}$ precede $\zeta$, so Lemma 5 above bounds its cells by $2^{109}$, and $`N2^{218}<p`$ makes its norm exact. The links give the child's commitments, digests and set, and the constraints for the sponge use $\mathrm{ma}=1$.

The theorem does not reach below one step. It assumes uniform challenges and yields children with hashed ones. Nesting this extractor would in any case cost $33^{\mathrm{depth}}$.

### The rank ends the recursion

Suppose that we could extract at every level. We would still need to know that the descent ends, and that is what the rank is for. The hypothesis on sets below covers steps that unite two sets, divide one out of another, or insert values.

**Lemma 8 (well-foundedness).** Let each proof in a collection $\mathcal{O}$ have a good tuple whose present children lie in $\mathcal{O}$, where an outer proof counts only child 1. Let each step prove an identity $S_3S_2^q=S_1^{k_1}S_2^{k_2}(T-a)^{\phi}(T-b)^{\phi'}$ in $\mathbb{F}[T]$ whose exponents are bits. Then every path down from $o\in\mathcal{O}$ has at most $`2\,\mathrm{st}(o)`$ proofs, and all their set polynomials are nonzero.

*Proof.* A proof with $\mathrm{mb}=0$ has its rank in $[0,2^{40})$, and an outer proof copies the rank of such a child. So (e8) holds over $\mathbb{Z}$. Ranks are therefore at least 1, and they fall from each proof with $\mathrm{mb}=0$ to its children. Two outer proofs are never adjacent, so a path has each value at most twice. For the sets, induct from the leaves in the integral domain $\mathbb{F}[T]$. ∎

One step alone does not exclude zero. The step of Section E for dividing out a set proves $S_3S_2=S_1$, which holds for every $S_3$ if $S_1=S_2=0$. Applying the non-membership test of (C6) in that step would rule this out at no cost.

### The rank also links

This argument needs a quantity that can be read from a proof and that grows at every step. By Theorem 6 the releases of two inputs with the same $\mathrm{pub}$ look alike, so the quantity must lie there, and even the identity step must change it. A release thus hides only among those with the same rank.

The least rank allowed, the children's maximum plus one, reveals a proof's depth. Worse, (e8) accepts any larger 40-bit value. A sync service that starts its proof at 700,000,000 need only watch for a release with a slightly higher rank; rerandomizing leaves that tag in place. In the design's ranked profile such a rank [survives three releases](../../code/systems/lattice-node-design/tests/rank_tag.out) and is refused only by the receiver's test of the rank. A rank near $2^{40}$ also passes the decider, and leaves no room for later steps.

A clock would erase the tag, though a fine clock would fingerprint its host. A better repair makes the rank a public function of the chain's height and the rest of $\mathrm{pub}$, and refuses children at or above that value. This keeps (e8) and Lemma 8. The price is that a fresh release must wait for the next block before any further release that does not raise the function. That always includes rerandomizing, and with the height alone it includes merging and extending too. [The stamp rule](../recursion/lattice-node-stamp-rule.md) works out a rank that public data fix whenever a proof changes hands.

## E. A toy ledger and its faults

A ledger of nine steps shows what a hiding release leaves to the application. It has no signatures, action sets or memos. Time is cut into *epochs*, and a note has one nullifier for all of them. A header is $H(\text{type},\text{anchor},x,\text{value})$, where the *anchor* is a hash of the chain so far and the meaning of $x$ depends on the type.

Four steps are generic: identity, *seed* (which starts a proof), merge, and *unmerge* (which divides out a set). *Close* ends an epoch and makes the next anchor. A sync service has two steps: it *starts* a proof that a nullifier is unspent, and *extends* it by showing that the nullifier is not in the next epoch's set. *Spend* takes such a proof, finds the note commitment in a published set, and creates an output. *Lift* moves a proof to the next anchor.

**Our lift step admits a double spend.** Suppose that a note was created in epoch 1 and spent in epoch 2. Its owner spends it again at the anchor that closed epoch 1, where a service proof of length zero suffices, then lifts the spend over epoch 2 and releases it. Because our lift tests no nullifier and our header does not record lifts, every step is true and the result is accepted. Validators could catch it only by keeping every nullifier forever.

One repair makes the lift prove that its set is coprime to the epoch's, which needs room for two more sets. Another keeps the epoch of the spend in the header, and requires it to lie in a public window of recent epochs. Part 4 of [the lattice merge proof](../recursion/lattice-proof-node.md) forbids a lift across the end of an epoch, and has validators remember the values published in the current epoch (Rules F and Lemma W there).

**The service recognizes the spend.** The header of its proof holds the nullifier, which is later a root of the released set polynomial. So it links the two with certainty, however well the proof hides.

The toy also has smaller faults. Close ignores the value, anyone who knows an output's opening can unmerge that output, and sets may hold duplicates. A realistic epoch would span many sets, and no step routes a nullifier to just one of them. At one set per block and [56 ms per step](../../code/systems/lattice-node-design/times/tables.out), a service would need roughly 230 s for an epoch of 4,096 blocks.

## F. A second fold, at about half the size

Most of a release is its response $z$ and the lists of commitments $U_j$ and values $V_j$. These are only vectors, so we can commit to them as columns, prove that they fit together, and fold again, at a second *level*. The saving comes from having fewer and shorter columns. We use ten *half columns*, whose rows from 1,024 on are zero, so the new response is half as long. The key stays the same, and we split it as $`A=(A_{\mathrm{lo}},A_{\mathrm{hi}})`$.

We give this form to the outer proof, and the verifier requires $\mathrm{mb}=1$. At the first level, the $U_j$ other than those of $S_3$ and $Y$ become the bytes of four half columns, and the $V_j$ with $V_0$ the bytes of one. In their place the messages hold these five commitments, $U_0$, and the 66 readings of the $V_j$ that (V2) uses: one linear form, one sum for the bits, and the 64 coefficients of the inner response's value. A scalar for the right side of the links is sent before $\theta$. After the challenge $c$, the prover makes four more moves.

1. It commits to $z$ as four half columns of bytes, two for each half of $z$, and sends the squared norm of $z$, which must be at most $b_z^2$, and a nonce. The challenges are $\zeta_2$.
2. It commits to $Y_2$, which holds the projection for the shortness test as 32-bit words. Lemma 5 bounds an honest word only by $2^{33.5}$, so the prover takes the first nonce at which all the words fit. The challenges are $\eta_2,\tau_2,\theta_2,\xi$.
3. It runs a sumcheck of ten rounds and degree 3, which ends at $r_2$. The main claim is $\Phi_r(z)=(U_0,V_0)+\sum c_j(U_j,V_j)$, with its slots batched at $\eta_2$ and with $`A_{\mathrm{hi}}`$ as a public table. The other claims concern the scalar, the readings, the shortness test, the bits of $Y_2$ and the norm.
4. It sends the values $`V_{2,j}`$ of the ten half columns, $`\alpha^{*}=\tilde{A}_{\mathrm{hi}}(r_2,\cdot)`$ and a second nonce, the first that makes the new response short. The challenges are $\varrho_2$ and $c_2$, without shifts.

Let $`U_{2,j}`$ be the ten commitments. The *closing claims* say that $`\alpha^{*}`$, read as a polynomial, has the true value at $\varrho_2$, and that the response $z_2$ has

```math
\Vert z_2\Vert\le b_z,\qquad Az_2=\sum c_{2,j}U_{2,j},\qquad\tilde{z}_2(r_2,\varrho_2)=(1-\varrho_2)\sum c_{2,j}V_{2,j}.
```

The last equation has a second job. The sumcheck reads only the low rows, so a cheating prover could put data in the high rows, where it changes a commitment unseen. A column has the value $`(1-\varrho_2)\,\text{low}+\varrho_2\,\text{high}`$ at $(r_2,\varrho_2)$, so the equation also tests that the high half is zero. Without that test [our second fold](../../code/systems/lattice-node-design/tests/second_fold.h), which runs on the releases of the lattice-node design, accepts [a forgery](../../code/systems/lattice-node-design/tests/second_fold.out): a false value covers a false step, and a short vector that makes up the difference is parked in the high rows. The forgery works on the relation as stated. Our packed form sends only the low half of $z_2$, and a receiver that fills the high half with zeros leaves no room for it.

**Proposition 9 (second fold).** From a prover that ends in these claims against uniform challenges, an extractor of cost 11 obtains the first level's $U_j$ and $V_j$ as readings of opened columns, and a response $z$ as the relation $\mathcal{R}$ of Section D requires. Its error is at most $2^{-135}+10\mu+4200/p$, plus the success probability of a solver whose cost is a small constant multiple of the extractor's. The cost and the error are for one try at each nonce.

*Proof.* Steps 0 to 2 in the proof of Theorem 5 of [the closed merge](../recursion/module-sis-closed-merge.md) give opened columns with $`\tilde{s}_j(r_2,\varrho_2)=(1-\varrho_2)V_{2,j}`$, each fixed at the round of its commitment. We work backward, with the degree of each polynomial tested in parentheses.

The $`V_{2,j}`$ and $`\alpha^{*}`$ precede $\varrho_2$. So $`\alpha^{*}`$ is true (255), and each low half has value $`V_{2,j}`$ and each high half value 0 (1). The columns precede $r_2$, so the high halves vanish (10). These two counts need no factor for the ten columns: all ten identities hold, so we test only the first column that is wrong, which is fixed before the challenge. The sumcheck's last check then uses the true summand (30). Its claims are batched by $\theta_2,\tau_2,\xi$ ($7+1023+64$), and $\eta_2$ follows all the columns ($255+63+2047+126$). The degrees sum to 3,881.

The argument of Lemma 5 with $\Upsilon=2^{31}$ bounds the cells of $z$ by $2^{85}$, so its norm is exact. As the high halves vanish, the two commitments for $`z_{\mathrm{lo}}`$ give $`A_{\mathrm{lo}}z_{\mathrm{lo}}`$, and the equations on slots give the rest of $\Phi_r(z)$. ∎

Let the prover make up to 256 tries at each nonce. Let the verifier draw the challenge for each of 256 values, and let the prover choose one. The columns of $z$ are fixed before every $\zeta_2$ on offer, so the first nonce multiplies the term $2^{-135}$ by 256, and the later challenges are drawn once. The second nonce multiplies $10\mu$ and the tests at $\varrho_2$ by 256, as for Theorem C of [the lattice merge proof](../recursion/lattice-proof-node.md), at up to 256 times the cost. The statistical error [is then](../../code/zero-knowledge/hiding-lattice-release/soundness_bounds.py) at most $`2^{-127}+256(10\mu+256/p)+4200/p<2^{-126.8}`$.

In sketch, composing Proposition 9 with Theorem 7 adds the statistical errors and multiplies the costs. For one try at each nonce and at the first level's last move, they come to $2^{-133.7}$ and 363.

Hiding carries over from Theorem 6, with $W$ still the view of Section C. The circuit and both provers are the same, and only the inputs of the outer hash change, so (c) and (t) say what they said. The new messages, the scalar, both nonces and $z_2$ are functions of $W$, and a failure at the second level is one more test on $W$ that restarts the run. An attempt still depends on $y$ only through $\Phi_r(y)$. So only step (0) changes, because the shifts now share their byte column with the commitments to the last two of the four half columns. One of these half columns lists the commitments to $a_2$ and $\mathrm{mk}$, and the other those to $a_1$ and one more masked lane. We add to (t) that these four commitments are used only through their half columns and in the fold. In our code the first level's checks [read only](../../code/systems/lattice-node-design/tests/second_fold.out) the commitments to the digit block and to the inner messages. Then Lemma 3 lets us replace the commitment to each half column by a uniform value, and after that $U_b$. Each use adds $2^{-9000}$ to the distance and to the fraction of keys excluded.

A release of this form has [253 kB](../../code/systems/lattice-node-design/tests/second_fold.out), against 497 kB. It is [about 25 ms slower](../../code/systems/lattice-node-design/times/second_fold_times.out) to make than a plain release, and about 10 ms faster to check. Across 100 releases, neither nonce ever needed a second try. But our circuit cannot merge it, rerandomize it or turn it into a final proof, so it cannot replace a wallet's upload. The choice of form is also visible.

## G. A hash-based final proof

A block's proof is never merged again, so it need not be a lattice proof at all. We can put the bulk of the last merge proof in a Merkle tree, and show with hashes that it lies in $`\mathcal{R}_H(0)`$. The equations are modulo a 255-bit prime, but the committed cells are all small integers, and small integers mean the same in every large field. So we commit modulo the cheaper prime $q=2^{64}-2^{32}+1$, prove that the cells are small, and pass between the two fields through equations over $\mathbb{Z}$. Zinc, by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), is another hash-based argument that goes through the integers, though it reduces its statements modulo a random prime.

### From a merge proof to one linear claim

A matrix $x$ of $11264\times 64$ integer cells holds six blocks, each a column or the first rows of one: $z$; the bytes of the list of commitments in $`\mathsf{G}_1`$, in two blocks; the bytes of $`\mathsf{G}_3`$; and, in two blocks, the bits of $U_a,U_b,U_Y,U_c$. The prover encodes it modulo $q$ with a Reed–Solomon code, and commits to it in one BLAKE3 tree. The four digests, the scalars, the other words of $`\mathsf{G}_1`$ with the shifts, and two integers $\nu_z,\nu_G$ go in the clear. Words that the statement or the mode fixes, such as the header, the rank and the name, need not travel: the verifier writes them in itself. Below they count as sent in the clear, so the statement that fixes them is hashed with the rest. The verifier runs directly all the checks that read only these data. Four stages cover the others.

1. **The cells are small.** The verifier draws 0/1 matrices $\Pi_1,\Pi_2$ of 144 rows, with a random sign on each column. The prover sends $\Pi_2\mathrm{vec}(\Pi_1x)$, whose entries must be at most $2^{27}$ in absolute value.
2. **The equations become one evaluation.** The equations that read committed values have degree at most 2 in the cells. Two sumchecks over $\mathbb{F}$ batch them, as set out below. What remains is a claim about one weighted sum of the cells, modulo $p$.
3. **The evaluation moves to the integers.** A cell's weight is a row weight times a column weight. We cut each factor into 52 signed 5-bit limbs and multiply out, so that the sum becomes $\sum_k32^kI_k$ for 103 integer sums $I_k$. The prover sends these, and the verifier checks that each is at most $2^{47}$ in absolute value and that $\sum_k32^kI_k$ is the claimed value modulo $p$.
4. **One claim modulo $q$.** The values sent in (1) and (3) are linear in $x$. Challenges in the cubic extension $K$ of $`\mathbb{F}_q`$ batch them into one linear claim, which goes to the Reed–Solomon argument below.

A tree binds a cheating prover only to a short *list* of matrices, those whose encodings agree with its leaves in enough places. We say that a protocol has *round error* $\varepsilon$ on a false claim if each challenge has a bad set of probability at most $\varepsilon$, fixed by the transcript before it, and the verifier accepts only if some challenge is bad. An opening is *exact* if $\bar{c}=1$.

**Proposition 10 (reduction to a linear claim).** Make two assumptions.

- The argument in (4) has a list of size $\ell\le 2^{10}$ that is a function of its first tree's leaves, and it has round error $2^{-128}$ when the claim is false for every member of the list.
- For matrices whose cells are integers of size at most $2^{29}$, the direct checks and the equations in (2) together state $`\mathcal{R}_H(0)`$ with exact openings, and the degrees in the challenges of (2) sum to at most $2^{11}$.

If no member of the list, together with the sent data and the given set, is a witness of $`\mathcal{R}_H(0)`$ with exact openings, then the whole protocol has round error $2^{-128}$.

Lemma 11 proves the first assumption, and Lemma (equations) proves the second.

*Proof.* We argue for one member and take a union bound over the list. The *size* of a residue modulo $q$ is the absolute value of its centered representative. If a cell has size above $2^{29}$, then each row of $\Pi_1x$ has all its sizes at most $2^{28}$ for at most one value of the bit that multiplies that cell. The same argument applies to $\Pi_2$. So except with probability $2\ell\cdot 2^{-144}$, either the values sent in (1) are false or all cells are integers of size at most $2^{29}$.

In the second case, sums of squares stay below $`2^{77.6}<p`$. So the norms are exact, and cells that should be bits are bits. A member that is no witness then fails a direct check or a batched equation, and the latter leaves a false evaluation except with probability $2^{11}\ell/p$. The true $I_k$ are below $2^{62.3}$ in absolute value, so if the sent ones agreed with them modulo $q$, they would be equal and the evaluation would be true. In both cases, then, some sent value is false modulo $q$, and so is the claim in (4), except with probability $2^8\ell/q^3$. ∎

### The equations

The *direct checks* are these. The verifier derives all challenges from $H$, the digests, the scalars and the shifts, with $\mathrm{ma}=0$, and tests that their words are in range. It tests that $\mathrm{mb}$ is a bit, runs (V5), and runs (V3) and (V4) if $\mathrm{mb}=0$. It tests that unused words, and those of an absent child, have their fixed values. It computes $`g^{*}`$ by (V1), and the true values $v$ and $v'$ of the wiring and key claims, the two evaluations of the circuit's matrices and of $B$ that a proof leaves to its parent. It tests that $0\le\nu_z\le b_z^2$ and $0\le\nu_G\le 3\cdot 2^{31}$.

Read $U_a,U_b,U_Y,U_c$ from the bit cells. From the byte cells, read the other $U_j$, the $V_j$, the pair $(U_0,V_0)$ and the vectors $`\lambda^{*},b^{*}`$ behind the two claims. Let $G_a,G_b,G_c$ be the three byte columns, completed by the bytes of the words sent in the clear and by zeros. The *equations* are the following, in $\mathbb{F}$.

- (Q1) $\Phi_r(z)=(U_0,V_0)+\sum c_j(U_j,V_j)$, slot by slot: 320 equations.
- (Q2) The check (V2), and $`\lambda^{*}(\varrho)=v`$ and $`b^{*}(\varrho)=v'`$.
- (Q3) $AG_l=U_l$ for $l=a,b,c$, and the two commitments to $S_3$ in the list are those of the bytes of the given set.
- (Q4) The digest of the bit cells of each of the four commitments is the digest sent.
- (Q5) $\sum b(b-1)=0$ over all bit cells $b$, the two top cells of all 1,024 words sum to 0, and the two words in the last row of $G_a$, which no check reads, are 0.
- (Q6) The squares of the cells of $z$ sum to $\nu_z$, and those of the committed byte cells to $\nu_G$.

Only (V2), (Q6) and the first part of (Q5) are not affine in the cells. In (V2) the last claim of the row sumcheck is affine in the readings. Each term of the summand is a public weight times at most two values: an entry of $`\lambda^{*}`$ or a half of $`b^{*}`$ times a reading, or a coefficient of a value times itself, for the norms and the bits. That makes fewer than $2^{10}$ products.

Stage (2) has four steps, with the degree in each challenge in parentheses.

1. The powers $1,\ldots,323$ of a challenge batch the 323 equations (Q1) and (Q2) into $L+\sum_ka_kb_k=0$, where $L$, $a_k$ and $b_k$ are affine in the cells. The powers that fall on the 256 slots of $Az$ also batch the slots in each equation of (Q3) (323).
2. The prover sends a value for $\sum a_kb_k$. A sumcheck of ten rounds reduces it to values for the extensions $\tilde{a},\tilde{b}$ at a point, whose product the verifier checks (20). A challenge joins these two claims and the claim for $L$ into one affine claim (2).
3. A challenge joins the claim of step 2 with the 15 remaining claims of (Q3) to (Q6) (15), and another batches the coefficients of each digest in (Q4) (31). The result has the form $\sum_k\sum_{i,u}x_k(\kappa_kx_k+W_k)=y$, over the six blocks $x_k$ padded with zero rows, and $G_b$ with its clear bytes, with constants $\kappa_k$ and public tables $W_k$. A sumcheck of 17 rounds reduces it to six values for the $`\tilde{x}_k`$ at a point $(r',r'')$, and the verifier evaluates the $`\tilde{W}_k`$ and the clear bytes there itself (34).
4. Powers of a challenge $g$ join the six values (5). Cell $(i,u)$ of block $k$ then has the weight $g^k\mathrm{eq}(r',i)$ times $\mathrm{eq}(r'',u)$.

**Lemma (equations).** Let all cells of $x$ be integers of size at most $2^{29}$. If the direct checks and (Q1)–(Q6) hold, then $x$, the sent data and the set form a witness of $`\mathcal{R}_H(0)`$ with exact openings. If an equation fails, the claim that stage (2) ends with is false unless a challenge is a root of a nonzero polynomial fixed before it, and the degrees sum to 430.

*Proof.* Sums of squares of cells stay below $`2^{77.6}<p`$, so (Q6) and the first part of (Q5) hold over $\mathbb{Z}$. Hence $\Vert z\Vert\le b_z$, each $G_l$ has squared norm at most $`\nu_G+128^2N\le 2^{33}<4b_z^2`$ with its clear bytes, and the bit cells are bits, as $b(b-1)\ge 0$ for integers. The 2,048 top cells are bits with sum 0, so they vanish. Each word is then an integer below $`2^{254}<p`$, the cells are the bits of the commitment that they read as, and (Q4) gives its digest. By (Q3) the $G_l$ are exact openings that read $`\mathsf{G}_1`$ and $`\mathsf{G}_3`$, and the bytes of the set, of norm at most $`128\sqrt{N}<2b_z`$, are exact openings of the commitments to $S_3$. The direct checks and (Q2) give $\mathrm{Ver}$, the two claims and the challenges, and (Q1) is the fold equation. These are all the clauses of the relation.

For the second part, follow the first equation that fails. Each batching step turns a list of claims with a false member into a false claim, except at the roots of a nonzero polynomial of the stated degree. Each round of a sumcheck does the same for its running claim. ∎

### Proving the linear claim

The committed table is too large to read, so the prover shrinks it. A sumcheck combines its columns into one, the prover commits to that column as a smaller table, and a few opened leaves tie the new table to the old. After three such levels, 176 entries remain and are sent whole. This is the structure of WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), and of Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). We write out our version in order to bound its error, in notation of its own.

Let $x$ have $\varrho$ rows. Level $i$ has a table $G$ with $n_i$ rows and $2^{k_i}$ columns, and $N_i$ distinct points of $`\mathbb{F}_q`$, where

```math
(n_0,n_1,n_2)=(2\varrho,\varrho/8,\varrho/64),\qquad(k_0,k_1,k_2)=(5,4,3),\qquad(N_0,N_1,N_2)=(2^{19},2^{18},2^{18}).
```

Vectors and tables are identified by reading row after row, and the table of level 0 is $x$, reshaped. For a vector $g$ put $\hat{g}=\sum_jg_jX^j$. Tree $i$ holds a function $u_a$ on the points for each column $a$, with one leaf per point. For an honest prover, $u_a$ gives the values of that column's polynomial. At level 0 the values lie in $`\mathbb{F}_q`$. A level starts from a claim $\langle w,G\rangle=y$, with $w$ and $y$ public and over $K$.

- **(a) Combine the columns.** In each of $k_i$ rounds the prover sends a polynomial $s$ of degree at most 2, and the verifier checks that $s(0)+s(1)=y$. A challenge $r\in K$ replaces $y$ by $s(r)$. In $w$, $G$ and $u$, it replaces each pair of columns $2a,2a+1$ by $1-r$ times the first plus $r$ times the second. In the end $G$ is a single vector $g$, and $u$ is a single function $`u^{*}`$.
- **(b) Commit again.** For $`i<2`$ the prover commits to $g$ as the table of level $i+1$, receives $\zeta\in K$ and sends $o=\hat{g}(\zeta)$. For $i=2$ it sends $g$.
- **(c) Tie the tables together.** After a proof of work of 20 bits (*grinding*), one challenge gives $\xi\in K$ and $t_i$ independent uniform points $\alpha_l$ of level $i$. The opened leaves give $`u^{*}(\alpha_l)`$. For $`i<2`$, the next claim is the sum of the equations $\langle w,g\rangle=y$, $\hat{g}(\zeta)=o$ and $`\hat{g}(\alpha_l)=u^{*}(\alpha_l)`$ for all $l$, with weights $1$, $\xi$, $\xi^2$ and so on. For $i=2$ there is no $\zeta$, and the verifier checks the other equations directly.

The number of queries is $t_i=\lceil 108/\log_2(1/\theta_i)\rceil$, where $\theta_i=1.005\sqrt{n_i/N_i}$ is a fraction of agreement just above the Johnson bound. Put $A_i=\lceil\theta_iN_i\rceil$. The list of some functions at level $i$ is the set of tables with $n_i$ rows whose column polynomials agree with those functions on a common set of at least $A_i$ points.

**Lemma 11 (levels).** Treat the trees as oracles, and let the challenges be uniform. Put $D_i=n_i-1$, $L_3=0$ and

```math
L_i=\Big\lfloor\frac{N_i(A_i-D_i)}{A_i^2-N_iD_i}\Big\rfloor,\qquad E_i=\frac{8}{3}\cdot\frac{N_i^2\cdot 100.5^3}{D_i}.
```

A list at level $i$ has at most $L_i$ members, and the members for tree 0 have entries in $`\mathbb{F}_q`$. Suppose that the first claim is false for every member of the list of tree 0. Then the verifier accepts only if some challenge lies in a set that is fixed by the transcript before it. In (a), (b) and (c), that set has probability at most

```math
\frac{E_i+2L_i}{\vert K\vert},\qquad\binom{L_{i+1}}{2}\frac{D_i}{\vert K\vert},\qquad\Big(\frac{A_i-1}{N_i}\Big)^{t_i}+\frac{(t_i+1)L_{i+1}}{\vert K\vert}.
```

For $\varrho=11264$, the query counts are $t=(48,29,21)$ and the list sizes are $L=(381,1172,2379)$. For every multiple $\varrho$ of 128 from 8,192 to 12,416, [we compute](../../code/zero-knowledge/hiding-lattice-release/soundness_bounds.py) that $`L_0\le 463<2^{10}`$, and that the three probabilities are below $2^{-141}$, $2^{-158}$ and $2^{-108}$. Counting the grinding bits as part of the challenge multiplies the last by $2^{-20}$. So the round error is $2^{-128}$, as Proposition 10 needs.

The proof uses *mutual correlated agreement*: for almost every random combination of some functions, if it matches a low-degree polynomial on a large set, then each of the functions matches one on that set. We take the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) in the form on [our page about it](../short-proofs/johnson-correlated-agreement.md).

*Proof.* The list size is Lemma 11 of that page. For tree 0, a column polynomial takes values in $`\mathbb{F}_q`$ at more than $D_0$ points of $`\mathbb{F}_q`$, so its coefficients lie there. We keep the invariant that the claim is false for every member of the current functions' list.

(a) The new functions are $`u_{2a}+r(u_{2a+1}-u_{2a})`$, an interleaved line. Since $A_i\ge(1+\frac{1}{200})\sqrt{N_iD_i}$, parts 2 and 3 of that page's theorem, at $m=100$ and $\ell=1$, leave fewer than $E_i$ bad $r$. For any other $r$, let $G'$ be in the new list, with common set $S$. All the old functions are codewords on $S$, which gives a member $G$ of the old list. Its combination agrees with $G'$ on $\vert S\vert>D_i$ points, so it is $G'$.

The inner product of the combinations of $w$ and $G$ is a polynomial $s_G$ of degree at most 2 in $r$, with $s_G(0)+s_G(1)=\langle w,G\rangle\ne y$. So $s_G\ne s$, and they agree at two values at most. After the last round, every $g$ with $\langle w,g\rangle=y$ has $`\hat{g}=u^{*}`$ at fewer than $A_i$ points.

(b) Two members of the list of tree $i+1$, read as vectors, have $\hat{g}(\zeta)=\hat{g}'(\zeta)$ for at most $D_i$ values of $\zeta$. At any other $\zeta$, at most one member $`g^{*}`$ has the value $o$. At $i=2$, let $`g^{*}`$ be the vector sent.

(c) If $`g^{*}`$ exists and has $`\langle w,g^{*}\rangle=y`$, the first term bounds the probability that its polynomial agrees with $`u^{*}`$ at every $\alpha_l$. Outside this event, the verifier rejects at $i=2$. At $`i<2`$, every member fails one of the at most $t_i+2$ equations, which do not depend on $\xi$. So the error in its weighted sum is a nonzero polynomial in $\xi$ of degree at most $t_i+1$. ∎

### Without interaction

No circuit computes the final proof's hash, so here we can use the random-oracle model. We assume that the proof is compiled as in Section A of [the page on the product lane](../signing/product-lane-signature-proof.md). That is, a finite list of circuits is fixed first, with their sizes and keys. The keyed BLAKE3 calls [act as a random oracle](../systems/hash-modes.md), and their layout is *readable* as that section defines it, which lets an extractor follow each digest back to the call that made it. The challenges are uniform, and the set, the clear data and the root are hashed before the first of them.

For quantum queries we use [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, which keeps a database of them. Our bound on that database is Fact 1 of the page on the product lane, which rests on the work of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).

**Corollary 12 (the compiled proof).** Assume the hypotheses of Proposition 10 and this compilation. Let $Q$ count the classical queries of the adversary and the verifier, and read the first tree from those queries. Except with probability $Q2^{-128}+Q^2/2^{257}$, if the verifier accepts, then that tree's list has a member that, with the sent data and the set, is a witness of $`\mathcal{R}_H(0)`$ with exact openings.

For $q_A$ quantum queries and $k_V$ calls by the verifier, put $Q=q_A+2k_V$, and read the tree from the measured database of the compressed oracle. Then the same holds except with probability $10Q^2(2^{-128}+Q/2^{256})+2k_V/2^{256}$.

*Proof.* The first message fixes the set, the data and the list. If some member is a witness, let all the bad sets be empty. Otherwise take those of Proposition 10, which no accepted transcript avoids. The extractor outputs the first member that is a witness. The relation $`\mathcal{R}_H(0)`$ evaluates the sponge and does not call the oracle, so both clauses of Lemma 7 of the page on the product lane apply. ∎

The two bounds reach 1/2 near $2^{127}$ classical and $2^{62}$ quantum queries. They cover the final proof alone, and stop at the merge proof inside it. Short responses $z$ exist by counting, so the point is that one can be extracted. The extractor finds the list in polynomial time. Since $A_0>\sqrt{N_0D_0}$, the Guruswami–Sudan decoder lists the candidates for each column. The extractor adds one column at a time, and keeps the tuples that agree with the leaves on a common set of $A_0$ points. The count behind $L_0$ holds for any number of columns, so at most $L_0$ tuples survive each step.

A readable layout is easy to give. Let a call be one keyed compression, labelled by its tree and its place there, or by its step in the transcript and the degree of the set. Let the transcript's first key be the circuit digest, and cut the challenges from the further outputs of a round's last call.

The relation $`\mathcal{R}_H(0)`$ is not the whole decider. So the verifier also recomputes the header from its opening, and checks that the set polynomial is monic and the rank below $2^{40}$. It reads $A$ and $B$, 655,360 words of 32 bytes, and the circuit's wiring, and the size of the set limits one proof to 2,047 transactions.

The final proof adds no hiding, so it should be made from a release. Made from a spend in public mode, it shows the note commitment, and so identifies the note. The mode, the flags and the size are always visible, and one merge proof has many final proofs.

[The final proof of the design's prototype](../../code/systems/lattice-node-design/node/seal.h) has these stages, levels and query counts. Since its trees use BLAKE3 and its challenges come from a SHA-256 chain expanded by keyed BLAKE3, the design assumes the compilation of Corollary 12. It also assumes that the checks state precisely its own fold's relation (Assumption SP; Appendix B, Section 4 [there](../systems/lattice-node-design.md)). That the code computes the argument is [tested](../../code/systems/lattice-node-design/tests/final_attacks.out): it refuses changed bytes, false statements, proofs that the decider refuses, provers that deviate in one message, and [forgeries](../../code/systems/lattice-node-design/tests/fold_forgeries.out) built to pass every check but one.

## H. Parameters and costs

### Lattice sizes

The key $A$ gives Module-SIS of degree 64 and rank 4 at norm $`\beta<2^{30.35}`$. The key $B$ gives Ring-SIS of degree 32, at norm $2^8$ because each digest takes one commitment. We [estimate the BKZ block sizes](../../code/zero-knowledge/hiding-lattice-release/soundness_bounds.py) by the textbook formula in Section F of [the closed merge](../recursion/module-sis-closed-merge.md). They are 782 for $A$ and 1,686 for $B$, against 638 for ML-DSA-65 and 909 for ML-DSA-87.

That estimate extrapolates the formula to a 255-bit modulus. Lemma (modulus switch) of [the page on releasing and absorbing](../recursion/release-then-absorb.md) turns a solver for either problem into one for Module-SIS at a more familiar modulus, near $2^{42}$. This lossy reduction keeps a third of the success probability, and gives up 6.4 bits of norm for $A$ and 4.9 for $B$. By the same formula it guarantees block sizes of 462 and 473, against 423 for ML-DSA-44. At a modulus near $2^{50}$, Lemma M+ of [the lattice merge proof](../recursion/lattice-proof-node.md) guarantees about 560 for $A$, even at norm $2^{30.6}$.

### Against hash-based proofs

[The times](../../code/systems/lattice-node-design/times/tables.out) are those of [the lattice-node design's](../systems/lattice-node-design.md) prototype, on one core of a 2.9 GHz Xeon 8375C with AVX-512 IFMA. Without IFMA a payment's time grows by a factor of 1.3. With the children already received, the prototype builds a public proof in 23–69 ms, depending on its children and its step, and a release in 0.10–0.12 s, with [2.3 attempts](../../code/systems/lattice-node-design/tests/release_counts.out) on average. A release is received and checked in 24 ms; setup needs 0.4 s. True randomness adds the time to draw 9.7 MB from the RDSEED instruction, at [8.0 MB per second](../../code/systems/lattice-node-design/times/randomness_times.out).

The table sets the main jobs beside our hash-based prototypes, which prove different statements on the same processor. Sizes leave out the set, which takes 32 bytes per value, or up to 262 kB. The design sends a release in its *slim form* of 286 kB, an extra public step of 46 ms that can still be merged (Appendix G there).

| Job | Lattices | Hashes |
| --- | --- | --- |
| Merge two proofs and release the result | 0.17 s, or 0.22 s with both checks on receipt, 497 kB | [0.38–0.46 s, 100–109 kB](unlinkable-reproofs.md) |
| Check a release | 24 ms | 6–7 ms |
| Make a wallet proof with two inputs and a signature | 0.16 s, 497 kB, or 0.20 s, 286 kB | [0.23 s, 89 kB](../systems/registry-specification.md) |
| Aggregate many proofs, per proof | 0.08 s, or 0.14 s with a lift | [0.09 s](../systems/registry-specification.md), merging 16 and then 8 at a time |
| Make the final proof | 0.33–0.35 s, 83–85 kB | 0.34–4.5 s, 52–67 kB |
| Verify the final proof | 14 ms | 7–64 ms |

The wallet in the table spends new notes, in three merge proofs before the slim form. Old notes need a history of their own. For every year of a note's age [the design's wallet](../systems/lattice-folding-build.md#old-notes-and-joint-payments) or a service spends seconds proving per note, whereas [a hash-based wallet proof with static nullifiers](../sets/static-nullifier-exclusion.md) needs roughly 0.1 s regardless of age.

In aggregation, hashes keep up by batching. Our lattice prover adds each proof with one merge, which does not hide. A [hash-based merge of only two proofs](unlinkable-reproofs.md), also without hiding, needs roughly 0.29 s, three to four times as long. Hashes pull ahead [in larger batches](../recursion/verifier-trace-batch-prover.md). There a whole tree of merges [comes to](../../code/recursion/verifier-trace-batch-prover/tree.out) 0.04–0.06 s per proof, and a prover made for batches takes 0.005–0.008 s on the tree's lowest tier.

The hash-based final proofs vary widely. [The registry design's](../systems/registry-specification.md) has 67 kB, takes 1.0 s to make and 57–59 ms to verify, and shrinks to 52 kB in 4.5 s, with [63–64 ms](../../code/systems/registry-specification/block_bench.out) to verify. [Another, on a toy relation](unlinkable-reproofs.md), has 64 kB, takes 0.34 s and is verified in 7 ms, so it is as quick to make as that of Section G, and smaller and quicker to verify.

So a lattice release can be merged again and, under the hypotheses of Theorem 6, hides its input among all those with the same public part. Where it has an advantage over hashes, that advantage is in latency: with seeded randomness, it merges two proofs and releases the result in roughly half the time. In return it needs five times the bytes, or about three times in the slim form.
