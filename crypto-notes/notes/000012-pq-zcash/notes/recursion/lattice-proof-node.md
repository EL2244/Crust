# A lattice merge proof that verifies its own kind and can forget its inputs

In Tachyon anyone can [merge two proofs into one](../../07-recursion.md), and anyone can rerandomize a proof so that [it cannot be linked to the one it came from](../../goals.md#r18). Both are done by folding commitments on elliptic curves. This page does both with Module-SIS commitments. It defines a *merge proof*, which verifies up to two earlier ones, its *children*, together with one *step* of an application, for instance joining two sets. This is the kind of proof under [the lattice-node design](../systems/lattice-node-design.md), one of our experimental ledgers, which has a tree of proofs with Module-SIS folding at each node.

Folding rests on linearity. A prover who has committed to short vectors $s_j$ as $U_j=As_j$ answers a random challenge $c$ with the one vector $z=\sum c_js_j$, and the verifier checks that $z$ is short and that $Az=\sum c_jU_j$. The next prover cuts $z$ into bytes, which are short again, and folds those in turn. So the norm bound never grows.

Two things stand in the way. A lattice commitment here is 256 field elements, and the parent's circuit cannot afford to hash dozens of them. And $z$ gives away the vectors that went into it.

Part 1 gets past the first by committing to the commitments. Part 3, with tools from Part 2, gets past the second by editing the circuit and running it twice, first in private and then under masks. The result, a *release*, can be handed to strangers by a wallet, and under stated conditions it hides all but its public part. Both constructions are written up on separate pages, [*the closed merge*](module-sis-closed-merge.md) and [*the hiding release*](../zero-knowledge/hiding-lattice-release.md). Here we restate them briefly, in the notation that the design uses, and build on them. Part 4 lets one circuit serve up to 40 steps. Part 5 asks what one step can say about a whole history, and what to do about inputs that a release would refuse.

**Soundness.** We prove it for one interactive step against a classical prover, given correct circuits: Theorem C for the plain merge, Theorem C′ for the merge that can hide, and Theorem C″ for many steps in one circuit. In 30 to 33 expected runs an extractor obtains the children and a witness for the step (from a release, the private proof under it), with error about $2^{-134.6}$ for one try of the last round, plus the probability of solving Module-SIS or Ring-SIS. Deriving the challenges from a hash, and recursing, rest on the usual heuristic.

**Hiding.** For almost every key and *for every hash function*, a release lies within statistical distance $2^{-121.9}$ (Theorem H) of a distribution determined by its public part, or within $2^{-131.5}$ using the constants of Part 4 (Theorem H″). These theorems take as hypotheses exact sampling from genuine randomness, completeness and a list of properties of the circuit, and they apply to inputs that pass an admission test. The public part contains a counter, the *rank*, that any rerandomization must increase. Once a release's set has a pad and its children pass the decider, which then also tests their columns, random pads remove the admission test's refusals from that release, for every hash, up to an error bound that halves with each try. The number of tries still depends on the input. We establish that sets, and also private proofs that are not released, find pads, but only for a random hash and for one of our two kinds of pad (Theorem 3).

**Cost.** In [the design's prototype](../../code/systems/lattice-node-design/times/tables.out), a merge runs in roughly 50 ms, or 80 ms if it also checks a proof on receipt, while rerandomizing with seeded randomness needs 0.10–0.12 s. Without its set a proof is about 0.5 MB, which [the design](../systems/lattice-node-design.md) trims to 286 kB, against 81 or 128 kB for [our hash-based mergeable proofs](../systems/recursive-design.md).

Decomposing and folding is the approach of Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247), which [Nguyen and Setty](https://eprint.iacr.org/2025/294) take to small fields in Neo. LatticeFold+ also commits to commitments. Our masks draw Gaussian digits that spell a given value, which is the randomized encoding of [Hwang, Seo and Song](https://eprint.iacr.org/2024/306). The closed merge gives the sources of the carried claims, the shortness test, the shifted challenges and the sumcheck masks.

## Part 1: closing the recursion

We call a merge proof *closed* if the proofs that it verifies are of its own kind: the same circuit, keys and size.

Sections A to C of [the closed merge](module-sis-closed-merge.md) motivate each choice below and prove the results.

### 1. Objects

**Columns and commitments.** Let $p$ be the smaller prime of the Pasta cycle, just above $2^{254}$, and let $\mathbb F=\mathbb F_p$. Commitments and circuit share this field, so the circuit computes on commitments directly. Let $R=\mathbb Z[X]/(X^{64}+1)$. Since $p\equiv1\pmod{128}$, the ring $R_p$ splits into 64 copies of $\mathbb F$, its *slots*, and products are taken slot by slot.

A *column* $s\in R_p^n$ has $n=2^{11}$ *rows* of 64 coefficients, so $N=2^{17}$ *cells*. Its commitment is $U=As$ for a uniform key $A\in R_p^{4\times n}$, stored as 256 slots. We write $\tilde s(r)$ for the multilinear extension over the rows, $\sum_i\mathrm{eq}(r,i)s_i$. The *size* of a field element is that of its centered representative.

Cells must be small, so a field element is spread over several and recovered by a linear *reading*. The *word* of $x\in\mathbb F$ is its Montgomery form, the residue of $2^{256}x$. A *byte column* holds a word in 32 centered bytes, and so 4,096 words in all. A *bit column* holds a word in four rows of 64 bits, so that $\mathrm{bits}(U)$ fills half of one.

**Loose openings.** Folding challenges come from the set $\mathcal C$ of ring elements with coefficients in $[-2,2]$. An extractor subtracts two responses whose challenges differ in one place, and so opens only a multiple of $U$. A *loose opening* of $U$ is a pair $(\bar z,\bar c)$ with $A\bar z=\bar cU$ and $\Vert\bar z\Vert\le2b_z$, where $\bar c$ is 1 or an invertible difference of two challenges. Here $b_z$ bounds the norm of a response, and in this part $b_z^2=3.11\cdot10^{12}\approx2^{41.5}$. The opening's *view* is $\bar z/\bar c\bmod p$, which need not be small. For every $c$, the probability over $c'$ that $c-c'$ is not invertible is at most $\mu\le2^{-141.59}$, by Lemma 2 of the closed merge, whose hypothesis on $p$ [a program](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) checks by exhaustive search.

**Lemma L1 (binding).** Two loose openings of one commitment with different views give a nonzero kernel vector of $A$ of norm at most $`\beta=652\,b_z`$, which is $2^{30.1}$ here.

This is Lemma 1 of the closed merge. The vector is $\bar c'\bar z-\bar c\bar z'$, and a difference of challenges has operator norm below 163.

**Digests.** Before a commitment is hashed, a second linear map shrinks it to 32 elements. Read a uniform key $B\in\mathbb F^{n\times64}$ and a bit column $x$ each as $2n$ polynomials of degree below 32. Let $\mathrm{pre}(x)=\sum_iB_ix_i$, unreduced, and let the *digest* $h(x)$ be its residue modulo $X^{32}+1$. A collision is a ternary solution of Ring-SIS in degree 32, of norm at most $2^{8.5}$. A *solution*, without more, is either this or a kernel vector as in Lemma L1.

Digests go into a sponge $H$ over $\mathbb F$ of width 8 and rate 7, with fixed schedules. Theorems C and H use no property of its permutation, and the circuit makes room for one with S-box $x^5$, such as Poseidon2 with $8+57$ rounds.

**Sizes.** The core-SVP estimate, extrapolated to this modulus, [gives](../../code/recursion/lattice-proof-node/constants.py) $A$ block size 800 at this $\beta$, 782 in Part 3, and 764 at $2^{30.61}$, the largest $\beta$ on this page. ML-DSA-65 has 638 and ML-DSA-87 has 909. The digest has 1,444 here and 1,686 in Part 3, and Part 4 takes a cheaper one from the literature. Switching to an ordinary modulus is lossy, and guarantees less than the estimate: about 560 in place of 764 by Lemma M+ of Part 4, and 425 in place of 1,444 by another switch, in Section F of the closed merge.

**The circuit.** Seven fixed matrices $M_0,\ldots,M_6$, the *tables*, define $2^{15}$ constraints on an assignment $e(i,s)$. A *lane* is one position of a column, taken down all rows. The assignment has 88 lanes $s$, read from the columns listed below: its row $i$ is the 24 field elements in row $i$ of the stage and wire columns, and the 64 bits in row $i$ of $Q$. With $m_t=M_te$, every constraint says $m_0^5+m_1m_2=m_3$, and every group of 32 consecutive constraints says $\sum(m_4m_5-m_6)=0$. So an S-box costs one element, and so does an inner product of up to 32 terms. Put $\Lambda(x,\alpha;i,s)=\sum_t\alpha^t\tilde M_t(x;i,s)$.

A sumcheck ends by evaluating the tables and the key $B$ at a random point, which is far too much work for a circuit. So a proof merely carries a *wiring claim* and a *key claim*,

```math
v=\sum_{i,s}\mathrm{eq}(r,i)\,\varrho^s\Lambda(x,\alpha;i,s),\qquad v_B=\sum_{i,u}\mathrm{eq}(r,i)\,\varrho^uB[i,u].
```

The parent's sumchecks reduce its children's claims to its own, and only the last verifier evaluates anything.

**The columns.** A merge folds $k=29$ columns. Its two long messages are $G_1$, which lists commitments, and $G_3$, which lists evaluations. The prover writes these into three byte columns, the *stage columns*, commits to them, and hashes only the digests of those commitments. The parent then folds the stage columns among its own, which is how its circuit gets to read them.

| Columns | Number | Content |
|-|-|-|
| $D_0,D_1$ | 2 per child | The low and high bytes of the child's response $z_J$ |
| $`G_{1a},G_{1b},G_3`$ | 3 per child | The child's stage columns |
| $P_1,P_2$ | 2 per child | The child's $`\mathrm{bits}(U_{G_{1a}},U_{G_{1b}})`$ and $`\mathrm{bits}(U_Y,U_{G_3})`$ |
| $W_0,\ldots,W_5$ | 6 | The circuit's wires, beginning with its inputs $X_0,X_1,\ldots$ |
| $S_1,S_2,S_3$ | 2 each | The children's sets and the output set, as roots of polynomials with $2^{13}$ coefficients |
| $\mathrm{Nm}$ | 1 | $`\mathrm{bits}(U_{S_3})`$ |
| $Q$ | 1 | The bits of the children's challenges |
| $Y$ | 1 | The output of the shortness test below |

The children are $J=0,1$, and a flag $f_J$ says whether child $J$ is present. With the letter $J$ as its index, $S_J$ means that child's set.

**The step.** Ours exercises the set operations. It derives $a$ by hashing a secret $\mathrm{sk}$ with the end of a chain of about 2,000 products, which is there only as a load. With flags $f_a,f_b,f_m$, it proves

```math
S_3(T)\,(T-b)^{f_b}=S_1(T)\,S_2(T)\,(T-a)^{f_a},
```

which joins two sets, inserts $a$ and removes $b$. If $f_a=1$ then $S_1(a)S_2(a)\ne0$, and if $f_m=1$ then $S_1(m)=0$. The output set's *name* is $H(h(\mathrm{Nm}))$. The step also counts the nodes of the tree so far. The *header* is the hash of the children's headers, $a$, $b$, $m$, these three flags and both $f_J$, the sum of the children's counts and the name.

### 2. The protocol

The parent must show that $\Vert z_J\Vert\le b_z$. A sumcheck computes the squared norm modulo $p$, and a crude bound on the cells makes it exact: if no cell exceeds $2^{112}$, the sum is at most $`N2^{224}<p`$ and cannot wrap. The crude bound comes from a random combination.

**Lemma I0 (shortness test).** Cut $2N$ fixed cells into polynomials $`u_{t_1,t_2}`$ of degree below 256, with $`t_1,t_2<32`$. Draw 64 independent uniform binary polynomials $\zeta_t$ with $D=136$ terms, and let $`y=\sum\zeta_{t_1}(T^4)\,\zeta_{32+t_2}(T^9)\,u_{t_1,t_2}`$. If some cell has size above $2^{77}\Upsilon$, all coefficients of $y$ lie in a fixed interval of width $2\Upsilon$ with probability at most $2/2^D$.

This is Lemma 4(a) of the closed merge. Its proof applies a one-level test twice, and that test uses only the difference of two passing values, so the interval need not be centered. We take $\Upsilon=2^{35}$. By part (b) there, any two responses within $b_z$ give coefficients of at most $`16\sqrt{2N}\sqrt2\,b_z<2^{34.3}`$, and always pass.

The protocol has five rounds.

1. The prover forms $G_1$ from the commitments of all columns but $Y$, and from short *messages*: each child's claims $`(r_J,x_J,\alpha_J,\varrho_J,v_J,v_{B,J})`$, challenge $\eta_J$ and flag $f_J$, the step's values $a,b,m,f_a,f_b$, the count, header and name, and the verifying key $\mathrm{vk}$. It sends $`h_1=h(\mathrm{bits}(U_{G_{1a}},U_{G_{1b}}))`$ and receives the $\zeta_t$.
2. It writes the bits of $y$, computed on $(z_0,z_1)$, into 36 lanes of $Y$. It sends $h_2=h(\mathrm{bits}(U_Y))$ and receives $\eta,\tau,\gamma$.
3. The *gate sumcheck*, 15 rounds of degree 6, adds up the constraints with weights $\tau^x$, the groups with $\gamma$ times the weight of their first constraint, and the children's wiring claims with weights $\gamma^{2+J}$. Its first three rounds also carry the values $y_l=S_l(\eta)$. At its end point $x$ the prover sends 21 scalars, the values $m_t$ and $`m_{J,t}=\sum_{i,s}\mathrm{eq}(r_J,i)\varrho_J^s\tilde M_t(x;i,s)`$, and receives $\alpha,g,\tau'$.
4. The *row sumcheck*, 11 rounds of degree 3, proves the claims in the table below, and ends at a point $r$.
5. The prover forms $G_3$ from the values $V_j=\tilde s_j(r)$ and the vectors $`\lambda^*=\tilde\Lambda(r,\cdot)\in\mathbb F^{88}`$ and $`b^*=\tilde B(r,\cdot)\in\mathbb F^{64}`$. It sends $`h_3=h(\mathrm{bits}(U_{G_3}))`$ and a nonce, and receives $\varrho$ and $c\in\mathcal C^{29}$. The response is $z=\sum c_js_j$, and the new claims are $`v=\lambda^*(\varrho)`$ and $`v_B=b^*(\varrho)`$, each vector being read as a polynomial. The nonce lets the prover ask for a fresh $c$ if $z$ comes out too long.

| Weight | Claim of the row sumcheck |
|-|-|
| $1$ | The $m_t$ come from the assignment: $`\sum_{i,s}\Lambda(i,s)e(i,s)=\sum\alpha^tm_t`$ |
| $g^{1+J}$, $g^{3+J}$ | The $`m_{J,t}`$ are right, and child $J$'s key claim is true |
| $g^5$ | $\mathrm{IO}(\eta)=0$ |
| $g^6$ | The polynomial spelled by $Y$ agrees with $y$ at $\eta$ |
| $g^{6+l}$ | $y_l=S_l(\eta)$, for $l=1,2,3$ |
| $g^{10}$ | The seven bit columns $b_j$ hold bits: $`\sum\tau'^i\eta^{128j+2u}b_j[i,u](b_j[i,u]-1)=0`$ |

The polynomial $\mathrm{IO}$ ties the circuit's inputs to the other columns. It has one coefficient for each equation, or *link*, and all are fixed in round 1. Below exponent 2,048, the link at exponent $e$ sets the input $X_e$, and the inputs not listed are 0.

| Exponents | Link | What it says |
|-|-|-|
| $1024J+[0,256)$ | REC | $X_e$ lists $`U_{D_0}+256U_{D_1}`$ |
| $1024J+[256,512)$ | Y | $X_e$ lists the words in the low half of $P_2$ |
| $1024J+[512,576)$ | EVAL | $X_e$ lists $\tilde z_J(r_J)$ |
| $1024J+[576,640)$ | Z | $X_e$ lists the child's $\zeta_t(\eta_J^4)$ or $\zeta_t(\eta_J^9)$, read from $Q$ |
| $1024J+[768,960)$ | PRE | $X_e$ lists $\mathrm{pre}$ of $P_1$ and of each half of $P_2$ |
| $1024J+[960,1008)$ | MSG | $X_e$ lists the messages, and $`X_{992}=1`$ |
| $1024J+1008$ | NORM | $X_e=\Vert z_J\Vert^2$, which we call $\nu_J$ |
| $1024J+1010$, and $1011$ | OPEN | $X_e=S_J(a)$, and $`X_{1011}=S_1(m)`$ |
| $2048(J+1)+[0,512)$ and $+[768,1024)$ | PLINK | $P_1,P_2$ spell the commitments of the stage columns |
| $2048(J+1)+[1024,1536)$ | SLINK | The child's $G_1$ lists $`U_{S_J}`$ as its output set |
| $[2560,2624)$ | NPRE | 64 further inputs list $\mathrm{pre}(\mathrm{Nm})$ |
| $2688$ | CANON | The top two bits of all words in $P_1,P_2,\mathrm{Nm}$ sum to 0 |
| $[5632,6144)$ | NLINK | $\mathrm{Nm}$ spells $`U_{S_3}`$ |

What remains to check is a short list, $\mathrm{Ver}$. FIN1 and FIN2 are the closing checks of the two sumchecks. APP is the set identity at $\eta$. BASE says that an absent child's set has value 1 there, and VK says that the message $\mathrm{vk}$ is the expected one.

For each child, the circuit holds $f_J$ times $\mathrm{Ver}$, the child's sponge, the reading of its challenges, the range $0\le\nu_J\le b_z^2$, and the folds $\sum c_jU_j$ and $\sum c_jV_j$. The folds are checked slot by slot, as 320 inner products with no quotient or further challenge. By [a count](../../code/recursion/module-sis-closed-merge/constants.out), a child costs 50 permutations, or 6,050 S-boxes. An absent child is a constant proof with true claims, whose header and count are multiplied by $f_J=0$.

### 3. One step is sound

The relation $`\mathcal R^*`$ says what a finished proof is. Its instance is $\mathrm{vk}$, the three digests, the 148 scalars sent, and the challenges. Its witness has four commitments, with words below $2^{254}$ and those digests ($h_2$ uses the low half of $B$'s rows, and $h_3$ the high half). It also has loose openings of the three stage commitments, whose views read $G_1$ and $G_3$, loose openings of the commitments that $G_1$ lists for $S_3$, and $z\in\mathbb Z^N$. The relation asks that $\mathrm{Ver}$ holds, that the wiring and key claims are true, and that

```math
\Vert z\Vert\le b_z,\qquad Az=\sum c_jU_j,\qquad\tilde z(r)=\sum c_jV_j.
```

The relation $`\mathcal R^*_H`$ adds that the challenges are read from $H$ on the digests and scalars. The $\zeta_t$ are bits of 35 words below $2^{254}$. A word for $c$ is 96 base-5 digits plus $5^{96}t$, and is *in range* if $`t<\lfloor p/5^{96}\rfloor`$, as it must be. The *decider* $\mathrm{Dec}$ parses a proof and checks $`\mathcal R^*_H`$ on canonical cells, outside any circuit.

The theorem needs correct circuits, that is, tables that express the checks above. This is Assumption (tables), stated in full in Part 4.

**Theorem C (one closed step).** Assume correct circuits and the bound on $\mu$. Fix the tables and both keys, and let the challenges be uniform. From any prover $`P^*`$ that ends in $`\mathcal R^*`$, an extractor with $k+1=30$ expected runs obtains proofs $o_0,o_1$ and a witness for the step, such that:

- Each $f_J$ is a bit. If $f_J=1$, then $`o_J\in\mathcal R^*_H`$ with the same $\mathrm{vk}$, and $S_J$ is the view of its set commitments. (The proof $o_J$ need not pass the parser.)
- If $f_J=0$, then $S_J=1$, and the child's header and count enter as zero.
- The step holds on the views, and the name is $H$ of the digest of the canonical bits of $`U_{S_3}`$.

The error is at most $`2^{-135}+29\mu+2^{16.3}/p<2^{-134.6}`$, plus the probability that a solver with $4(k+1)$ expected runs finds a solution. If the prover may try 256 nonces, the $2^{-134.6}$ becomes $2^{-128.7}$, at up to 256 times the runs.

*Proof.* For one nonce this is Theorem 5 of [the closed merge](module-sis-closed-merge.md), whose Steps 0 to 4 we call (0) to (iv). That theorem also puts $S_3\ne0$ in the relation and obtains it for the children, and nothing else in its proof uses the clause. The later theorems edit the steps, so we recall what each does.

(0) *Digests bind.* Two accepted runs with one digest read the same $G_1$, $U_Y$ or $G_3$, or give a solution.

(i) *Opening the columns.* After a success, redraw $c_j$ alone until the next success. For each column this costs one expected run, and meets a non-unit difference with probability at most $\mu$, which makes $29\mu$ in all. By (0) both runs read the same $U$ and $V$, so $z-z'$ opens $U_j$ loosely, and its view $s_j$ has $V_j=\tilde s_j(r)$. By Lemma L1 the view of $S_3$ is that of the output witness.

(ii) *Fixing the views in time.* The solver reruns the extractor from the state at which each digest is sent, until it again ends in a false witness, and compares. A difference gives a solution. Otherwise we may treat $G_1$ and 28 views as fixed in round 1, $U_Y$ and $Y$ in round 2, and $G_3$ in round 5, by an unbounded prover.

(iii) *All equations hold.* Work backwards. Each deduction fails only if a fixed nonzero polynomial vanishes at a later challenge, and the degrees are in parentheses. The output claims are true and $`\lambda^*,b^*`$ precede $\varrho$, so these vectors are right (150). Then FIN2 uses the true summand, so the row sum holds (33). It is a polynomial in $(g,\alpha,\tau')$ with earlier coefficients, so each of its claims holds ($10+6+2047$). Then FIN1 uses the true summand (90), and all constraints, groups and children's wiring claims hold ($3+32767$). Finally $\eta$ follows every column. So the links hold (6,143), $Y$ spells $y$ (2,047), the bit columns hold bits (894), and APP and BASE are polynomial identities ($16383+2\cdot8191$). The total is $76955/p$.

(iv) *Reading off the children.* The input $`X_{992}=1`$ supplies the circuit's constants, so Assumption (tables) applies. By CANON the columns $P_1,P_2,\mathrm{Nm}$ hold the unique bits of the commitments linked to them. Assemble $o_J$ from its stage commitments with the openings of (i), from $U_Y$ and the scalars on the wires, and from the centered lift $z_J$ of $D_0+256D_1$. The links PRE and Z and the constraints give its digests, its challenges and $\mathrm{Ver}$. As $z_J$ precedes $\zeta$ and $y$ lies in $[-2^{35},2^{35})$, Lemma I0 bounds the cells of $z_J$ by $2^{112}$, so $\Vert z_J\Vert^2=\nu_J\le b_z^2$ over the integers. The links REC and EVAL give the two fold equations, and the child's claims are true by (iii).

*Nonces.* Let the verifier draw $(\varrho,c)$ for each of 256 nonces, and let the prover choose one. After a success under nonce $t$, step (i) redraws $c_j$ for that nonce until the prover succeeds under it again. Each pair $(j,t)$ costs at most one expected run and $\mu$. In step (iii) only the test at $\varrho$ is made once for each nonce. So the error is $2^{-135}+256(29\mu+150/p)+2^{16.3}/p$, which [is below](../../code/recursion/lattice-proof-node/constants.py) $2^{-128.7}$. ∎

**Limits of the theorem.** The hypothesis assumes uniform challenges, whereas the conclusion concerns hashed ones, and therefore the theorem cannot be reapplied to the children. Because $H$ is computed inside the circuit, the non-interactive system falls outside every statement in the random-oracle model, even at depth one, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) demonstrate that this can matter. If one grants the heuristic, extracting along one path of nested levels takes $30^{\mathrm{depth}}$ runs, which passes $2^{128}$ at depth 27 (cf. Proposition 3 of [the barriers for merged proofs](merge-barriers.md)). That is for one try at each level, and 256 nonces multiply the 30 by up to 256.

The theorem also fixes the tables and keys. Its last term is about a solver in expected time, and is an advantage against Module-SIS or Ring-SIS only when averaged over uniform keys. Section C of the closed merge prices this term and says what keys expanded from a tag require. It also sketches how, with several parameter sets in use, $\mathrm{vk}$ and the sponge's initial value must hash all parameters.

The sponge's capacity, the name and the header each occupy a single word, which by [the generic count for collisions](../../conventions.md#profiles-p1-and-p2) allows at most 127 bits against classical queries and about 85 against quantum ones. The bound $25q^2/p$ of [Chiesa and Orrù](https://eprint.iacr.org/2025/536) is stated for a sponge that overwrites its state, whereas ours adds to it; that bound attains 1 at 124.7 bits.

**Along a tree.** The circuit must range-check the counts to 40 bits, or they can wrap around $p$. With that range and the theorem's conclusion at every level, the descent ends and every set is monic (Lemma 6 of the closed merge), which excludes the zero polynomial, of which everything is a root. To exclude it for one step alone, $S_3\ne0$ must be added to the relation. The parser tests this by asking for a monic set. Sets are multisets, so disjointness is left to consensus, and a set has several names, so headers are not canonical.

**Completeness.** The parser wants words below $p$, commitment words below $2^{254}$, unused cells zero, a monic set, the constant proof for an absent child, and squared norm at most $6000N$ for each byte column that a parent will fold. Lemma 8 of the closed merge shows that a uniform $c$ then gives a short $z$ with two-byte cells with probability above 0.34, if the prover's own columns are typical too. If 256 nonces act as independent draws, all of them fail with probability below $2^{-153}$. The prover is also stuck if a word of a digested commitment, or one of the 35 words for the $\zeta_t$, is $2^{254}$ or more, which for uniform words has probability $2^{-118.3}$. Beyond this, completeness assumes that its own columns are typical, that its output parses, and that its floating-point transforms round correctly.

## Part 2: shifts, carries, foreign moduli and names

The proof of Part 1 hides nothing; from a single proof with no children, a step's secret [can be read off](../../code/systems/lattice-node-design/tests/witness_leak.out) (Proposition 7 of the closed merge). To hide statistically we need two things: challenges that are uniform although $H$ is a fixed public function, and commitments that are uniform whatever they hold. Lemmas 2 and 3 begin to supply them, and Lemma R of Part 3 completes the second. Lemmas 4 and 5 are tools for writing steps.

### Uniform challenges from any hash

Let the prover commit to a random *shift* $`\mathrm{sg}_i`$ for each challenge in its first message, and let challenge $i$ be $`H(\text{past})+\mathrm{sg}_i`$. Against uniform hash values a cheat gains nothing, since its shift is fixed first. For an honest prover the shift is a one-time pad, provided that the digest through which $H$ sees it gives nothing away. This is the first of three edits, whose new values are all zero in a proof that has nothing to hide.

- E1. The first message holds a shift for every field challenge. The challenges $\zeta$ and $c$ are not shifted.
- E2. Digests also read random *blinder* bits, held in a bit column, under further rows of $B$.
- E3. The fold includes a column 0 with coefficient 1, which nothing else reads. Its $(U_0,V_0)$ is in the last message.

**Lemma 1 (the edits keep soundness).** (a) The *open* merge proof, Theorem 6 of [folding polynomial oracles](polynomial-oracle-folding.md), which sends its messages in the clear and has no digests, keeps its error and its runs under E1 and E3. (b) With the links, the relations and Assumption (tables) edited to match, Theorem C survives E1 to E3, with Ring-SIS for the larger $B$, and with the degrees, the numbers of folded columns and rounds, and the norm for Ring-SIS taken from the edited merge.

*Proof.* (a) A prover that ignores shifts answers a challenge $t_i$ by handing $`P^*`$ the value $`t_i-\mathrm{sg}_i`$, and column 0 is that theorem's optional mask. (b) This is Lemma 9 of [the closed merge](module-sis-closed-merge.md). By (0) and (ii) the shifts precede every challenge, and a translation permutes $\mathbb F$. Column 0 cancels when two responses are subtracted, since both runs share the last message. ∎

Shifting $c$ as well takes more care, and Theorem C′ treats it.

**Lemma 2 (shifted challenges).** Let $\mathrm{sg}$ be uniform and independent of the prover's other randomness, and let $`\mathrm{sg}_i`$ enter nothing but $h_1$ and challenge $i$. Split the other randomness into a blinder and a tape, so that the hash inputs of shifted challenges depend on the blinder only through $h_1$. Suppose that, given the tape, $h_1$ is $\varepsilon$-close to independent of $\mathrm{sg}$. Then for every $H$ the shifted challenges are $\varepsilon$-close to independent and uniform, jointly with $h_1$ and the tape.

*Proof.* The hash input of challenge $i$ is a function of $h_1$, the tape and the earlier challenges. Induct on $i$. ∎

The words "given the tape" matter. Let $`h_1=\mathrm{sg}_1+u`$ for a uniform scalar $u$ that is also hashed. Then $h_1$ alone is independent of the shift, yet $H(h_1,u)=u-h_1$ makes the first challenge zero.

Lemma 2 has a [Lean](../../lean/recursion/module-sis-closed-merge/) proof for finite tapes, blinders and digests, in which $h_1$ may be any function of the shifts, blinder and tape (`ShiftedCoins.shift_blinder_le`). The same development proves a counterexample of this kind over single bits (`counter_hyp`, `counter_concl`).

### Uniform commitments from random carries

A number has many expansions in base 16 if its digits may stray: $35=3+16\cdot2=19+16\cdot1=-13+16\cdot3$. Read a row as a base-16 number. Adding $(16-X)k$ to it, for any $k$ of degree below 63, moves carries between the digits and leaves the reading alone. But it changes the commitment, and with Gaussian carries it makes the commitment uniform, with no extra rows for randomness.

The proof also shows $V=\tilde s(r)$, so we need the same of a multilinear value. Let $\rho_s(x)=e^{-\pi\Vert x\Vert^2/s^2}$, and let $\mathcal D_s$ be the distribution on the integers, or on a stated set, proportional to it.

**Lemma 3 (multilinear values).** Let $x$ have $2^l$ independent entries from $\mathcal D_s$, where $l\ge2$ and $s^2\le p$. Then $\delta(r)=p\Pr[\tilde x(r)=0]-1$ is nonnegative, and with $\Psi=l(2/s)^{2^{l-2}}$,

```math
\mathbb E_r\,\delta(r)\le2l^2/p+\Psi+p\,s^{-2^l}.
```

This is the bound for one point in Lemma 11 of the closed merge. Lean proves it as stated here (`MultilinearGauss.mle_zero_gauss`), and shows that for our $p$, $l=11$ and $s=5.86$ the mean is at most $2^{-246}$ (`MultilinearGauss.lemma11_pasta`). The bound falls as $s$ grows.

### Foreign moduli and names

A step may need an equation modulo some other $q'$, such as ML-DSA's. That usually means range-checking a quotient. But $p$ is so large that the crude bounds of the shortness test will do.

**Lemma 4 (foreign modulus).** Let round 1 fix a matrix $A'$ with $m$ columns and vectors $x,t,K$, all of integer polynomials of degree below $d'$, and a vector $Q$ of polynomials over $\mathbb F$, also of degree below $d'$. Let their largest coefficients satisfy $`d'm\,|A'|\,|x|+|t|+q'|K|<p/2`$. If $A'x-t=q'K+(X^{d'}+1)Q$ holds at a later challenge, then $A'x=t$ in $`\mathbb Z_{q'}[X]/(X^{d'}+1)`$, except with probability $2d'/p$.

*Proof.* If some row fails in $\mathbb F[X]$, the first such row is a fixed nonzero polynomial of degree below $2d'$, and all rows hold at the challenge only if it vanishes there. So, outside the stated probability, the identity holds in $\mathbb F[X]$. Modulo $X^{d'}+1$, each coefficient of $A'x-t-q'K$ is an integer below $p/2$ that is 0 modulo $p$. ∎

To get the bounds, add $x$ and the byte cells of $t$, $K$ and a hidden $A'$ to a shortness test, and then bound $x$ exactly. The three-level test of Lemma 2(b) in Appendix B of [release, then absorb](release-then-absorb.md) has slack $2^{69}$, so with 23 base-4 digits for each output it bounds each cell by $2^{114}$. For a 23-bit $q'$, three bytes give about $2^{131}$ for $A'$ and four give $2^{139}$ for $K$. With a short $x$ the lemma's sum is then about $2^{162}$, against $p/2\approx2^{253}$. The test adds its own error, $3/2^{134}$, to the lemma's. Cells bounded this way need not be bytes, so $t$ and $A'$ may be far larger than $q'$, and a value that the step also rounds, compares or must read uniquely needs its own range check.

A step also needs to refer to a column that it does not hold, by a name. Let $\mathrm{dig}(U)$ list range-checked digits of a commitment, such as its bits.

**Lemma 5 (names as wires).** Let a name be $`h'(B'\,\mathrm{dig}(U))`$ for a hash $h'$ and a key $B'$, with the digits tied to a commitment $U$ that is folded or passed on. Two extracted contents that differ but have one name give a collision of $h'$, an SIS solution for $B'$, or a Module-SIS solution of norm $\beta$.

*Proof.* A content is the view of a loose opening of $U$. Different inputs of $h'$ collide. Equal inputs with different digits give a short kernel vector of $B'$. Equal digits give one $U$ with two views, and Lemma L1 applies. ∎

The converse fails, since one content has many expansions and so many names. That is harmless provided that (n1) the protocol is secure for such names, and (n2) consensus and wallets record only names computed outside the circuit.

### A more general closed design

The open merge proof compiles statistically sound protocols that make linear claims about polynomial oracles. We would like to close it in the manner of Part 1, under Conditions 1 to 5 of [folding polynomial oracles](polynomial-oracle-folding.md). All commitments, values $V_j$, headers, the step's identifier and the children's instances go into columns $G_1,\ldots,G_g$. The hash reads only parameters, scalars and the digests $`h_b=B\,\mathrm{dig}(U_{G_b})`$, where the digits lie in $`\{-1,\ldots,2\}`$ and $B$ is the 24-row matrix of Section H there. One public table, the *registry*, holds $B$ and the wiring of every step. A proof carries one claim on it, and a further sumcheck batches that claim with the children's. Define the relations $\mathcal R^c$ and $\mathcal R^c_H$ as we did $`\mathcal R^*`$ and $`\mathcal R^*_H`$.

**Conjecture (closed step).** With the open proof's parameter conditions, correct circuits and uniform challenges, Theorem C holds for this design. From a prover that ends in $\mathcal R^c$, $k+1$ expected runs extract a witness for the named step and, for each child, the base values or a proof in $\mathcal R^c_H$. The error is $3\cdot2^{-134}+k\mu$, plus the sum of the tested degrees over $p$, plus the success of a solver with $(g+1)(k+1)$ expected runs for Module-SIS or for a kernel vector of $B$ with entries in $[-3,3]$.

The evidence is that the open proof is sound, and that steps (0) to (ii) carry over in outline, with Lemma 13(a) there for (0). Steps (iii) and (iv) are open, since no theorem on this page has a registry sumcheck. For hiding, E2 makes this design's digest nearly uniform, as Lemma 2 wants: with 6,600 blinder bits against a digest of 6,096, leftover hashing gives $\chi^2$-divergence at most $2^{-440}$ for all but $2^{-64}$ of keys $B$.

## Part 3: the hiding release

Sections A to D of [the hiding release](../zero-knowledge/hiding-lattice-release.md) motivate this construction, and prove that it hides and that one step is sound. We give the proof of soundness here too, through a lemma that Part 4 uses again.

### 1. One circuit in three modes

To *release* a proof is to hand it to strangers. We want what they receive to depend only on its public part, $\mathrm{pub}$: the set, its name, the header with its opening, and a counter $\mathrm{st}$, the proof's *rank*. How much that hides depends on the header. Part 1's names its children, so a release uses the steps of Section 4 instead, whose header does not, and which include an identity step.

A release makes two proofs. The inner one, in *mode A*, does the real work and never leaves its maker. The outer one, in *mode B*, verifies the first and does nothing else. It needs only half the circuit, which leaves room to mask everything secret. An ordinary, public merge is in *mode P*, and all three modes have the same tables and keys. Mode B shows the commitments that A hashes and some of its challenges, $c$ among them, so these must be independent of the input. Random cells and carries see to the commitments, and shifts to every challenge but $\zeta$. A also has no nonce, because a $c$ that was kept for making the secret fold short says something about the secret. Instead A tests its input once, before any challenge, and goes on only if almost every $c$ will work.

We keep the objects of Part 1, with $b_z^2=2^{42}-1$ and $`\beta=652\,b_z<2^{30.35}`$. Put $\Phi_r(s)=(As,\tilde s(r))$. Two more wire columns make $k=31$, and there are 28 element lanes: 0 to 5 for the stage columns of child 0, 6 to 11 for those of child 1, 12 to 15 for wires and 16 to 27 for S-boxes. Each digest call takes one commitment, so $h_1$ and $h_3$ list one digest for each stage commitment. The *lower* $2^{14}$ constraints verify child 0, and the *upper* ones verify child 1 and the step. The sponge's tags and initial value name $p$ and the dimensions.

The message $\mathrm{mb}$, which $\mathrm{Ver}$ tests for being a bit, is 1 in mode B. The bit $\mathrm{ma}$, hashed with the first digest, is 1 in mode A. A parent verifies child 0 with $\mathrm{ma}$ equal to its own $\mathrm{mb}$, and child 1 with $\mathrm{ma}=0$. Eight edits apply in all modes.

- (e1) *Shifts.* $G_1$ holds $\mathrm{sg}\in\mathbb F^{54}$, which shifts $\eta,\tau,\gamma,x,\alpha,g,\tau',r,\varrho$ and the 21 words of $c$. The challenge $\zeta=H(\mathrm{ma},h_1)$ is not shifted, and no scalar precedes it.
- (e2) *Column 0* joins the fold with coefficient 1, and $G_3$ holds $(U_0,V_0)$.
- (e3) *The gate mask* $`\mathrm{gm}=\sum_{b<15}\sum_{e=1}^6a_{b,e}(X_b^e-1/2)`$ joins the gate summand, and sums to 0 for every $a$. Its 90 coefficients sit in cells of lanes 20 and 21 that no constraint reads. FIN1 now defines a value $\mathrm{gx}$, the last claim minus the closing summand, and $g^{11}(\mathrm{gm}(x)-\mathrm{gx})$ joins the row sumcheck.
- (e4) *The row mask* $g^{12}(\tilde a_0+E\tilde a_1+E^2\tilde a_2)$ joins the row summand, where $E=\prod X_b$ and $a_0,a_1,a_2$ are lanes 14, 20 and 21. Its sum $\sigma$ is sent during the gate sumcheck. No other claim reads the *free cells*, which are row $1^{11}$ of every lane that B reads, and that row's 11 neighbors on the cube in these three lanes.
- (e5) *Seven wires* $u_0,\ldots,u_6$ will mask the $m_t$. They occur in upper constraints only: $u_0=0$, $u_1u_2=u_3$, a group $u_4u_5=u_6$, and $u_0$ added to one S-box input.
- (e6) *A switch.* The upper constraints carry the further weight $1-\mathrm{mb}$.
- (e7) The norm $\nu_J$ is written in binary on 42 Boolean wires. If $\mathrm{mb}=0$, the lanes of $Y$ beyond the first 36 are *idle*, and nothing reads them.
- (e8) *The rank.* Upper constraints put $\mathrm{st}$ and each $`\mathrm{st}-f_J\mathrm{st}_J-1`$ in $[0,2^{40})$. If $\mathrm{mb}=1$, five lower constraints say that child 0 is present, is not in mode B, and has the same header, rank and name.

A *masked column* holds one lane. Its row $i$ is drawn from $\mathcal D_s$, with $s=150$, on the rows $x\in\mathbb Z^{64}$ for which $\sum16^ux_u\equiv e_i\pmod p$.

**Mode A** is mode P's prover with uniform shifts, on an input that the decider accepts and that is admissible in the sense of Section 2. It commits to $G_1$ and $G_3$ as $4+2$ masked columns, with uniform readings in row $1^{11}$. It fills the idle lanes of $Y$ from $\mathcal D_8$, and column 0 with $y_A$ from $\mathcal D_6$. If its response $z_A$ is longer than $b_z$, or its $\tau$ is 0, the release aborts.

**Mode B** takes that proof as child 0, and the constant proof as child 1. It has 22 masked columns. Six are *digit columns* $x_0,\ldots,x_5$, drawn from $\mathcal D_s$ subject to $\sum16^tx_t=z_A$ over the integers. The other 16 are A's six stage columns, lanes 12 to 14 and 16 to 21, and a mask $\mathrm{mk}$. Other lanes are zero. Nine columns are public and canonical: four with the bits of A's seven hashed commitments, two for $S_3$, and $\mathrm{Nm}$, $Q$ and $Y$. The values $\mathrm{sg}$, $u$, $a$ and the $36+7$ free cells that A did not draw are uniform.

The shortness test runs on $z_A$ in 1,024 blocks of 128 cells. Its output is secret, so $Y$ shows $`Y_l=y_l+\mathrm{mk}_l`$ for $`l<2047`$, in 56 lanes, with $`\mathrm{mk}_l`$ uniform on $[-2^{55}-2^{34},2^{55}+2^{34})$.

So the assignment, each link and each row claim has two forms, and the verifier takes $1-\mathrm{mb}$ times the first plus $\mathrm{mb}$ times the second. The first is that of Part 1 with the edits. The second differs as follows, with $z_0=\sum16^tx_t$ and nothing else changed.

- Lanes 0 to 5, 12 to 14 and 16 to 21 are read in base 16 from their masked columns, and the other element lanes read 0.
- For child 0, REC lists $\sum16^tU_t$ over the digit columns, and EVAL and NORM read $z_0$. The links PLINK, Y and PRE cover the six stage commitments and $U_Y$, in the four columns $P$. SLINK ties the child's output set to the commitments of $S_3$.
- REC, EVAL, NORM and SLINK for child 1 are off, and so are OPEN, APP, BASE, $y_1$ and $y_2$.
- The claim at $g^6$ says that $`\sum(Y_l-\mathrm{mk}_l)T^l`$ agrees at $\eta$ with the test's output on $z_0$, and the claim at $g^{10}$ covers the 56 lanes of $Y$.

That leaves B's response. Carries cannot change $\sum16^tx_t$, so the digit columns are centered at $\mathbf g_tz_A/\Vert\mathbf g\Vert^2$, where $`\mathbf g=(16^t)_{t<6}`$. The fold is therefore off center by $`v=c_{\mathbf g}z_A`$, where $`c_{\mathbf g}=\sum\mathbf g_tc_t/\Vert\mathbf g\Vert^2`$. As $\Vert\mathbf g\Vert$ is about $2^{20}$, this offset is small, and rejection sampling removes it.

An *attempt* draws column 0 as $y_B$ from $`\mathcal D_{s_0}`$, with $s_0=8750$, and hashes to $c$. It is dropped unless the words of $c$ are in range, the fold of the 22 masked columns has squared operator norm at most 4,250, and $`c_{\mathbf g}`$ has operator norm at most $32/\Vert\mathbf g\Vert$. It is then kept with probability $`\min(1,\rho_{s_0}(y_B+v)/(M\rho_{s_0}(y_B)))`$, where $M=e^{0.261}$.

A *run* is mode A and then mode B. It *restarts*, with a fresh A, if a hashed word is $2^{254}$ or more, a word of A's $c$ or a value $Y_l$ is out of range, 64 attempts are dropped, B's response is longer than $b_z$, or the output does not parse. The release $\mathrm{Rel}$ is the first output in at most $`R_{\max}=200`$ runs. Cells of $z_A$ or $y_B$ beyond 16 bits, which we call *wide*, are carried exactly. To rerandomize is to release the identity step.

### 2. Lemmas

**When is almost every fold short?** Multiplying by $c_j$ scales each complex embedding of the ring by its own random factor. If the columns spread their weight over many directions, these factors average out, and $\Vert z\Vert^2$ stays near its mean. If a malicious child piles its weight into one, a single unlucky factor decides the norm. So mode A tests a spectrum, and it tests each owner's cells separately, so that one child's verdict does not depend on the other.

Let $\mathbf X_j$ be the matrix of $c_j\mapsto c_js_j$, and $`\mathbf X=(\mathbf X_j)_j`$, so that the fold is $\mathbf Xc$. Split the cells into blocks $J$ by owner, giving $`\mathbf X_j=\sum_J\mathbf X_{j,J}`$. In each column choose positive weights with $`\sum_J1/w_{j,J}\le1`$ over the blocks present, and put $`\mathbf G_J=\sum_jw_{j,J}\mathbf X_{j,J}\mathbf X_{j,J}^\top`$. Let $t_J$ be the sum of the squared entries of block $J$ of $\mathbf X$, let $`f_J=\mathrm{tr}\,\mathbf G_J^2`$, and let $l_J$ be the operator norm of $\mathbf G_J$.

**Lemma S (no retry).** Put $\mathrm{tr}=\sum t_J$, $\mathrm{Fr}=\sum\sqrt{f_J}$, $l=\sum l_J$ and $\psi(u)=(-\ln(1-u)-u)/(2u^2)$. For uniform $c$ and $`0<a<1/(2l)`$,

```math
\Pr\left[\Vert\mathbf Xc\Vert^2>2\,\mathrm{tr}+\frac2a\left(x+4a^2\,\mathrm{Fr}^2\,\psi(2al)\right)\right]\le e^{-x}.
```

This is Lemma 1 of the hiding release.

An input is *admissible* if its three blocks of byte cells meet the caps below. The unit is the squared norm of a column of uniform bytes (its square, for $f_J$), and $d_J\le2$ is the degree of the block's set divided by 4,096. Only the columns $W_0$ and $W_1$ are shared.

| Block | $t_J/64$ | $f_J/64$ | $l_J$ | Weights in $W_0$, $W_1$ |
|-|-|-|-|-|
| 0: child 0 | $6.4+d_J$ | $6.2+1.04d_J$ | 1.5 | 1.5, 10 |
| 1: child 1 | $5.95+d_J$ | $6.0+1.04d_J$ | 1.5 | 4, 1.7 |
| 2: the step and $S_3$ | $1.3+d_J$ | $1.65+1.04d_J$ | 1.5 | 12, 3.25 |

A fourth block consists of the bit columns. Except on a Gaussian tail of mass $2^{-780}$, their contribution is at most 0.14 to $\mathrm{tr}$, 0.1 to $\mathrm{Fr}$ and 0.07 to $l$, and $\Vert y_A\Vert\le6\sqrt N$ (see Section B of the hiding release). Setting $x=131\ln2$ yields the bound $`\Vert z_A\Vert<2{,}086{,}300`$ (computed in [constants.py](../../code/recursion/lattice-proof-node/constants.py)), narrowly below $b_z\approx2{,}097{,}152$. How often an honest proof is admissible is not bounded here, and Parts 4 and 5 bound it for mode A with pads.

The other four lemmas show that each mask does its job. A Gaussian of width $s$ has nearly equal mass on all cosets of a lattice $K$ when $`\rho_{1/s}(K^*)`$, its dual mass, is near 1. The first lemma says that the kernel of "commit and evaluate" is about as good in this respect as the integers themselves. It is Lemma 12 of the closed merge in a form that improves with the width. A Gaussian has *precision* at most $1/w^2$ if its width is at least $w$ in every direction, and $\delta(r)$ is that of Lemma 3 at width $w$.

**Lemma R (regularity).** Let $\mathcal T$ include all 32 positions of one parity, let $`K_{\mathcal T}`$ be the integer columns on $\mathcal T$ with $\Phi_r(k)=0$, and let $w\ge5.88$. For all but $2^{-10000}$ of keys $A$, and all $r$ with $\delta(r)\le1/64$, the map $\Phi_r$ is onto $R_p^4\times\mathbb F^{\mathcal T}$, and any Gaussian of precision at most $1/w^2$ sums over any coset of $`K_{\mathcal T}`$ to $(1\pm\varepsilon)p^{-256-|\mathcal T|}$ times its integral, where

```math
1+\varepsilon=\left((1+\delta(r))^{|\mathcal T|}+2^{-7000}\right)\left(1+2.01e^{-\pi w^2}\right)^{|\mathcal T|n}.
```

Here $`\mathbb E\,\delta(r)\le2^{-246}`$. The same holds for the commitment without the evaluation, with $p^{-256}$ and $\delta=0$, and there 14 positions of one parity suffice at $w=8$.

*Proof.* By Poisson summation $`\varepsilon\le\rho_{1/w}(K_{\mathcal T}^*)-1`$. Draw the cells of $k$ from $\mathcal D_w$. By Poisson summation again, $`\rho_{1/w}(K_{\mathcal T}^*)/\rho_{1/w}(\mathbb Z^{|\mathcal T|n})`$ is the size of the image times $`\Pr[k\in K_{\mathcal T}]`$, and so at most $`\varpi=p^{256+|\mathcal T|}\Pr[k\in K_{\mathcal T}]`$. This $\varpi$ is a sum of nonnegative character means, each falling as $w$ grows, by Jacobi's triple product. Those that ignore $A$ sum to $(1+\delta)^{|\mathcal T|}$.

For the rest, take the least width. Over $A$, $\Pr[Ak=0]=p^{-4(64-j)}$, where $j$ counts the slots at which all rows of $k$ vanish, so their mean is at most $p^{256+|\mathcal T|}\Pr[j>0]$. Let $\mathcal T$ have $t$ positions of one parity, and fix a slot and a row's other cells. Two completions that vanish there differ by an element of a prime over $p$ in $\mathbb Z[X^2]$, up to a factor $X$, so by at least $p^{1/32}>240$ in norm. Hence a row vanishes with probability at most $w^{-t}$ plus a tail, of $2^{-900}$ at $w=5.88$ and $2^{-500}$ at $w=8$. The mean is then [below](../../code/recursion/lattice-proof-node/constants.py) $2^{-86000}$ for $t=32$, and $2^{-20900}$ for $t=14$ without the evaluation. Apply Markov's inequality and a union bound over $2^{2800}$ points. If the map were not onto, $p$ characters would have mean 1, and $\varpi$ would be at least $p$. ∎

**Lemma U (commitments in place of blinder cells).** Let 256 rows of a byte column spell 512 uniform elements. For all but $2^{-9000}$ of keys $A$, its commitment is $2^{-9000}$-close to uniform given the other rows.

This is Lemma 3 of the hiding release. In mode B the column $`G_{1b}`$ holds the shifts, and beside them the commitments of lane 21 and $\mathrm{mk}$, whose carries reach nothing but $h_1$ before the last round. By Lemma R those two commitments are 512 nearly uniform elements, so their carries serve as the blinder in Lemma 2, and edit E2 is not needed. Hence B's challenges up to $r$ are nearly uniform for every $H$. For mode A's challenges, Lemma R without the evaluation does the same.

**Lemma L (three lanes).** Outside the row mask, let the lanes enter the row summand affinely, with public weights of degree at most 11 in $g$. Then the affine map from the 36 free cells of $a_0,a_1,a_2$ to $\sigma$, the 33 coefficients sent in the row sumcheck and the three lanes' values at $r$ is injective, except on a fraction $406/p$ of the pairs $(g,r)$. The exceptional set is fixed by the challenges that B shows.

This is the core of Lemma 4 of the hiding release. A maximal minor has degree at most 396 in $g$, its top coefficient is the minor for the row mask alone, and that minor is nonzero when the first ten coordinates of $r$ are. [Lean](../../lean/recursion/module-sis-closed-merge/) proves the form for all 49 free cells and 16 lanes, which also excludes a zero in the last coordinate and so has $407/p$ (`LaneMaskMaps.three_lanes_pasta`).

**Lemma I0′ (masked shortness test).** Fix $N$ cells and $\mathrm{mk}$ before $\zeta$. If some cell has size above $2^{109}$, all the $`y_l+\mathrm{mk}_l`$ lie in $[-2^{55},2^{55})$ with probability at most $2^{-135}$.

This is Lemma 5 of the hiding release. Again $`N2^{218}<p`$. An honest $y_l$ is at most $`16\sqrt N\,b_z\le2^{33.5}`$, so a $Y$ that lands in range is exactly uniform. It does so with probability $(1+2^{-21})^{-2047}$, whatever $y$ was.

### 3. Theorems

#### Hiding

The hiding theorem has three hypotheses.

- (c) *Completeness.* On valid children and a true step, with the words of $`U_{S_3}`$ below $2^{254}$, both provers' claims are true at all challenges with $\tau\ne0$, for all $u$, $a$ and free cells. A step counts as true only at a rank that (e8) allows. Inputs that the prover turns down for other reasons are excluded: a root of unity in a set being divided out, or a failed rounding check.
- (s) *Sampling.* Samplers, filters and tests are exact, randomness is true, and timing is not observed.
- (t) *Shape.* Assumption (shape) in Part 4 lists what each message may read. Its clause (t4) says that everything in the transcript that the simulator does not draw is computed efficiently from $\mathrm{pub}$ and from what it does draw.

Clause (t4) says that our list of secret-dependent items is complete, which is a fact about a particular circuit. What the theorem adds is that the items on the list, from the commitments to the response, jointly have a distribution that hardly depends on the input.

**Theorem H (hiding).** Assume (c), (s) and (t). There is an unbounded simulator $\mathrm{Sim}$, which may output $\bot$, such that the following holds for every $H$, every digest key and all but $2^{-8000}$ of keys $A$. For all admissible children that the decider accepts, however crafted, and every true admissible step,

```math
\mathrm{SD}(\mathrm{Rel},\mathrm{Sim}(\mathrm{pub}))\le2\,\delta_{\mathrm{run}}\min(R_{\max},1/\rho_{\mathrm{fin}}),\qquad\delta_{\mathrm{run}}\le2^{-130.6}.
```

Here $\mathrm{SD}$ is statistical distance, and $`\rho_{\mathrm{fin}}`$, a function of $\mathrm{pub}$, is the probability that $\mathrm{Sim}$ finishes a run. So the distance is at most $2^{-121.9}$ always, and $2^{-128.5}$ if $`\rho_{\mathrm{fin}}\ge1/2`$. Releases of two such inputs with one public part are within twice that.

*Proof.* This is Theorem 6 of [the hiding release](../zero-knowledge/hiding-lattice-release.md). There the excluded keys are a fraction $2^{-7999}$. With Lemma R in place of Lemma 12 of the closed merge they are below $2^{-8000}$, since the carries have width $(150^{-2}+4250\cdot8750^{-2})^{-1/2}/17>5.88$. The proof fixes a transcript $\mathcal W$, which is B's enlarged by $Y$, $Q$ and A's $U_Y$, and adds up the random tapes that produce it. Later theorems edit its steps, so we list them.

The simulator draws uniformly the 22 masked commitments, A's $U_Y$ and its 50 shown words (all but $\tau,\gamma,g,\tau'$), $\mathrm{sg}$, $Y$, the $m_t$, the sumcheck coefficients, $\sigma$ and the masked $V_j$ subject to FIN2. In an attempt it draws $(U_0,V_0)$ uniformly, applies the filters, and keeps with probability $1/M$. It then draws the response less the fold of the public columns, on its coset of $\ker\Phi_r$, from the Gaussian $`e^{-\pi x^\top\Sigma^{-1}x}`$ with $\Sigma=s_0^2I+s^2C\Pi C^\top$. Here $C$ folds the masked columns, and $\Pi$ projects off $\mathbf g$. The simulator restarts with probability $1-(1+2^{-21})^{-2047}$, as often as a real $Y$ falls out of range, and applies every restart test to $\mathcal W$. Let $f(\mathcal W)$ be the probability that one of its runs outputs $\mathcal W$.

| Step | What it shows | By |
|-|-|-|
| (0) | B's challenges are *bad* ($\tau=0$, some $x_b$ a bit, some $r_b=0$, Lemma L failing, the weight of lane 14 in FIN2 zero, or $\delta(r)>2^{-20}$) with probability below $2^{-225}$ in both worlds | Lemmas 2, 3, R, U |
| (1) | For each value of A's four hidden challenges, one vector of A's shifts fits | (t1) |
| (2), (3) | The idle lanes and $y_A$ range over cosets of nearly constant weight | Lemma R |
| (4) | $\mathrm{mk}=Y-y$ is forced, and is in range | Lemma I0′ |
| (5) | One value of the seven wires $u$ fits the $m_t$ | (t5) |
| (6) | One gate mask $a$ fits the 90 coefficients | (t5) |
| (7) | One value of the 49 free cells fits $\sigma$, the 33 coefficients and the 16 lane values | (c), (t3), Lemma L |
| (8) | The carries and $y_B$ give the Gaussian of the simulator, within $1\pm\varepsilon$ for $\varepsilon\le2^{-132.9}+2^{11}\delta$ | Lemma R |
| (9) | An attempt ends the loop with the simulator's probability; as $\Vert v\Vert\le63.9$, clipping the keep probability at 1 costs $2^{-146}$ | Lemma R |
| (10) | The tapes with $\Vert z_A\Vert>b_z$ weigh at most $1.001\cdot2^{-131}$ | Lemma S |
| (11) | Restarts are events of $\mathcal W$ or have constant probability, so one run's outputs are within $`\delta_{\mathrm{run}}`$ of $f$ in $\ell_1$, its outcome is within $`2\delta_{\mathrm{run}}`$ of the simulator's, and the runs are coupled in turn | |

Steps (5) to (7) force $7+90+49=146$ masking values, and [a script](../../code/zero-knowledge/hiding-lattice-release/hiding_bounds.py) computes the constants. ∎

When the hash behaves randomly, $`\rho_{\mathrm{fin}}\approx0.999`$ (Section C of the hiding release). A malicious hash can cause every run to fail, or leave no input admissible. Distances from several releases add up.

A key $A$ that someone chose freely need not hide. The design expands $A$ from a tag with SHA-256 instead of $H$, relying there on SHA-256 acting as a random function. Nothing is programmed, and trying $q$ tags multiplies the probability of meeting an excluded key by at most about $q$.

As the simulator is inefficient, we rely on the fact that two inputs sharing their public part are indistinguishable. That guarantee is weak when the public part determines the secret, and in that case Lemma Sim of [the design](../systems/lattice-node-design.md) builds an efficient simulator for that design's fold, and for public parts that its identity step can release, given advice and an assumption on its rate of success.

The main thing outside the theorem is a *refusal*, when the prover turns an input down before any run. Blocks 0 and 1 read one child each, so anyone can compute their verdict on a child that is already public. But for a private child or step, a refusal is one bit for whoever can shape its cells, its position or its set. Parts 4 and 5 return to this. Running time also shows which step was taken. Randomness expanded from a seed makes hiding computational, at a price that Section C of the hiding release works out.

#### Soundness

Let $`\mathcal R^*(\mathrm{ma})`$ be $`\mathcal R^*`$ with the edits (e1) to (e8), with $\Phi_r(z)=(U_0,V_0)+\sum c_j(U_j,V_j)$, and with the shifted words of $c$ in range. If $\mathrm{ma}=1$, six stage commitments are opened and read in base 16. The relation $`\mathcal R^*_H(\mathrm{ma})`$ adds that the words under the shifts, and $\zeta$, are read from $H$, which absorbs $\mathrm{ma}$.

**Theorem C′ (one step with modes).** Assume correct circuits for this part, Assumption (tables)(b), and the bound on $\mu$. Fix the tables, both keys and $\mathrm{ma}$, and let $\zeta$ and the words before the shift be uniform. From any prover that ends in $`\mathcal R^*(\mathrm{ma})`$, an extractor with $k+2=33$ expected runs obtains the following.

- If $\mathrm{mb}=0$: the conclusion of Theorem C, with each present child in $`\mathcal R^*_H(0)`$, and with (e8) as field equations in place of the count.
- If $\mathrm{mb}=1$: a child 0 in $`\mathcal R^*_H(1)`$ that has $\mathrm{mb}=0$, the same $\mathrm{vk}$, and the same set, name, header and rank.

The error is at most $`2^{-135}+31\mu+79018/p<2^{-134.5}`$, plus the probability that a solver with 99 expected runs finds a solution. If the prover may try round 5 up to 256 times, the $2^{-134.5}$ [becomes](../../code/recursion/lattice-proof-node/constants.py) $2^{-128.6}$, at up to 256 times the runs.

Section D of [the hiding release](../zero-knowledge/hiding-lattice-release.md) prices the solver's term in strict time, for one try. The price grows as the square root of the number of runs, so 256 tries multiply it by up to 16. For a run of time $2^{27}$ it is then about $2^{-92.4}$ at the estimated block size and $2^{-44.8}$ at the sizes guaranteed there, either of which outweighs the $2^{-128.6}$.

Steps (0), (iii) and (iv) of Theorem C need only be followed through the edits. Step (i) is the new difficulty, because the extractor must know the hidden shift in order to redraw $c_j$ alone. It learns the shift from an independent *reference run*, so that the shift is as good as sent in the clear. We prove this first, in a form that Part 4 can use too.

Fix the tape of $`P^*`$, let the verifier send uniform words, and call a run *accepted* if it ends in the theorem's relation. Let $`\mathrm{St}_1,\mathrm{St}_2,\mathrm{St}_3`$ be the states after the digests of rounds 1, 2 and 5, the last with the nonce. An accepted run *reads* $\omega=(\omega_1,\omega_2,\omega_3)$: the stage commitments of $G_1$ with their views, $U_Y$, and those of $G_3$ with theirs. The last challenges are $\varrho$'s word and the 21 words of $c$. For a given shift, a *$`j`$-line* is a set of $5^{64}$ of them that are in range after shifting, and then differ only in the 64 digits of $c_j$. The $j$-lines partition the challenges in range, and on each of them $c_j$ is uniform on $\mathcal C$.

Why not take the shift from the forked run alone? Let $c_j$ take the top 32 digits of word $w_x$ and the low 32 of $`w_{x+1}`$, and put $m=5^{32}$. Imagine a prover that can open $G_1$ at will. It answers only if $`\lfloor w_x/m^2\rfloor+w_{x+1}\equiv0\pmod{2m}`$, and then with a shift that clears those 64 digits. It succeeds with probability $1/(2m)=2^{-75.3}$. Yet away from wraps modulo $p$, the line for its own shift holds no other accepted point, so that extractor would get neither an opening nor a solution.

In what follows, $\Gamma_1$ is a value of $\omega_1$ with columns $s_j$ for the 30 commitments it lists, and $\Gamma_2$ is a value of $U_Y$ with a column $s_Y$. A run *fits* $(\Gamma_1,\Gamma_2,\omega_3)$ when it is accepted and reads these values, when each $s_j$ is the view of a loose opening of $U_j$ and has $\tilde s_j(r)=V_j$, and when the columns of $S_3$ are the views of the openings in the run's witness. The lemma is conditional on two facts about the protocol.

- *Step (0).* Two accepted runs with the same digest in round 1, 2 or 5 read the same $\omega_1$, $\omega_2$ or $\omega_3$, or give a solution.
- *Steps (iii) and (iv), with error $e_0$.* Let an unbounded party name $\Gamma_1$, $\Gamma_2$ and $\omega_3$ right after $`\mathrm{St}_1,\mathrm{St}_2,\mathrm{St}_3`$. If the run fits them, and the tuple assembled from them and from the openings misses the theorem's conclusion, then one of two events occurs. The first is fixed by $\Gamma_1$, $\Gamma_2$ and the run before round 5, and has probability at most $e_0-e_\varrho$. The second has probability at most $e_\varrho$, given any $`\mathrm{St}_3`$ and $\omega_3$.

**Lemma (reference run).** Assume these two facts, and put $e=e_0+k\mu$, with $k=31$.

(a) There are an extractor with $k+2=33$ expected runs and a solver with 99, such that acceptance without the theorem's conclusion has probability at most $e$ plus the probability that the solver finds a solution.

(b) The same holds with 35 and 102 runs, where solutions for the digest come from the first four expected runs only.

(c) Let the prover try round 5 up to $`t_{\max}`$ times, each time with a new $h_3$ or nonce and fresh challenges, and end with any try. Then (a) holds with $`e+(t_{\max}-1)(k\mu+e_\varrho)`$ and at most $`t_{\max}`$ times the runs.

*Proof of (a).* Run $`P^*`$ once. If it is accepted, rerun from $`\mathrm{St}_3`$ with fresh challenges until acceptance. This reference reads $`\omega^*`$, and if $`\omega\ne\omega^*`$, step (0) gives a solution. Otherwise, for each $j$, draw uniform points of the $j$-line through the first run, for the reference's shift, until one is accepted and reads $`\omega^*`$.

*Cost.* Fix $`\mathrm{St}_3`$, with acceptance probability $\epsilon$. The reference loop is entered with probability $\epsilon$ and costs $1/\epsilon$. Its result is independent of the first run's last challenges, so we may draw it before them. Now fix $j$ and the line through the first run, and let $\pi$ be the share of the line that is accepted and reads $`\omega^*`$. Loop $j$ is entered with probability $\pi$, costs $1/\pi$, and ends in a non-unit difference with probability at most $\mu/\pi$. So the extractor costs $1+1+k$ runs from any state up to $`\mathrm{St}_3`$, and non-units weigh at most $k\mu$.

*Openings.* The two runs of loop $j$ share the shift, and so $r$. They share all the $(U_i,V_i)$, $(U_0,V_0)$ included, and all of $c$ but $c_j$. So $z-z'$ is a loose opening of $U_j$, if $`c_j-c'_j`$ is a unit, and its view has value $V_j$ at $r$. For $S_3$ the views are those of the first run's witness, or Lemma L1 gives a solution. The extractor outputs the tuple of step (iv).

*Fixing the views in time.* Let Bad be the efficiently decidable event that the run is accepted, $`\omega=\omega^*`$, all differences are units, no solution was met, and the conclusion is false. On Bad the extraction gives values $\Gamma_1,\Gamma_2$ that the run fits. Then, for $b=1,2$, the solver repeats the extractor from $`\mathrm{St}_b`$, with fresh challenges and references, until Bad recurs with some $`\Gamma'_b`$. Each loop is entered with the probability of Bad given $`\mathrm{St}_b`$, so it costs 33 runs on average, for 99 in all. If $`\Gamma'_b\ne\Gamma_b`$, step (0) or Lemma L1 gives a solution.

It remains to bound Bad with $\Gamma'=\Gamma$. Draw instead, right after $`\mathrm{St}_b`$, a sample $\hat\Gamma_b$ from the distribution of $\Gamma_b$ given $`\mathrm{St}_b`$ and Bad (zero if Bad is impossible), and draw $`\omega^*`$ right after $`\mathrm{St}_3`$. On Bad these have the joint distribution of $`\Gamma'_1,\Gamma'_2,\omega^*`$. Every word of the first run is uniform given the earlier messages and samples. So Bad with $\hat\Gamma=\Gamma$ is an event in which the run fits $`(\hat\Gamma_1,\hat\Gamma_2,\omega^*_3)`$, named in time, and misses the conclusion. It has probability at most $e_0$. ∎

*Proof of (b).* After an accepted run, rerun from each $`\mathrm{St}_b`$ until acceptance, at one expected run each, and keep $`\omega^*_b`$. A mismatch with $\omega_b$ gives a solution by (0). Each $`\omega_b^*`$ may be drawn right after $`\mathrm{St}_b`$, which gives a prover that sends it in the clear. The line loops run as before, for $1+3+k=35$ runs. On Bad the solver repeats the extractor from $`\mathrm{St}_1`$ and from $`\mathrm{St}_2`$, keeping the references up to that state and redrawing the later ones, at 34 and 33 runs. The runs compared now share their commitments, so any difference is a Module-SIS solution. The rest is as in (a). ∎

*Proof of (c).* Let $`\mathrm{St}_3^t`$ be the state after the message of try $t$, and count a run from it as accepted only if it ends with try $t$. A rerun from $`\mathrm{St}_3^t`$ draws the challenges of later tries afresh. After a run that ends with try $t$, the extractor takes its reference and its lines at $`\mathrm{St}_3^t`$. The account of cost in (a) holds for each $t$, with $\pi$ averaged over the later challenges, so the loops cost at most $`t_{\max}(1+k)`$ runs and non-units weigh at most $`t_{\max}k\mu`$. Draw a sample $`\omega^{*t}`$ right after each $`\mathrm{St}_3^t`$. The first event of steps (iii) and (iv) is the same for all tries, and the second can occur once for each. ∎

*Proof of Theorem C′.* We establish the two facts, with $e_0=2^{-135}+79018/p$ and $e_\varrho=162/p$, and apply parts (a) and (c). The second event is that of item 1 below, and the first collects the others.

(0) Each digest takes the bits of one commitment, with words below $2^{254}$. Equal digests have equal bits, or their difference, padded with zero rows, is a solution. So the commitments agree, and their views agree by Lemma L1. Both runs read the views in the base that $\mathrm{ma}$ fixes.

(iii) Evaluate everything on the named values. The tuple $\Gamma_1$ holds $\mathrm{sg}$ and $\mathrm{mb}$, and its columns hold $a$, $u$, $\mathrm{mk}$ and the free cells. So each challenge in $\mathbb F$, a uniform word plus an entry of $\mathrm{sg}$, is uniform given all that precedes it. A run that fits passes $\mathrm{Ver}$, so we may take $\mathrm{mb}$ to be a bit, which selects one form of the assignment, the links and the row claims before any challenge. As in Theorem C we work backwards, with the degrees in parentheses.

1. The vectors $`\lambda^*,b^*`$ precede $\varrho$ and the output claims are true, so these vectors are right ($99+63$).
2. In either form, each table of the row summand is a linear form in row $i$ of a column, of $\Lambda$ or of $B$, or a weight fixed by challenges and messages. As $V_j=\tilde s_j(r)$, FIN2 uses the true summand. It has degree at most 3 in each variable, the row mask included, so the row sum holds (33).
3. That sum is a polynomial in $(g,\alpha,\tau')$. Its coefficients are fixed earlier: $\sigma$ is sent in the gate sumcheck, and $\mathrm{gx}$ is a function of that sumcheck, the 21 scalars and the messages. So each claim holds ($12+6+2047$). In particular the 21 scalars are right, both key claims are true, and $\mathrm{gm}(x)=\mathrm{gx}$.
4. Hence the last claim of the gate sumcheck equals the true summand plus $\mathrm{gm}$ at $x$. The switch only changes the table of weights, whose extension is multilinear, and $\mathrm{gm}$ has degree 6. So the claimed sum is true (90). The mask sums to 0 whatever $a$ is, which leaves a polynomial in $(\gamma,\tau)$ with coefficients fixed by $\Gamma_1$ ($3+32767$). So both wiring claims are true, the lower constraints and groups hold, and the upper ones hold if $\mathrm{mb}=0$.
5. The challenge $\eta$ follows $\Gamma_1$, $\zeta$ and $\Gamma_2$. So the links hold (8,191), the claim at $g^6$ is an identity of polynomials (2,047), and the cells under the claim at $g^{10}$ are bits (894). If $\mathrm{mb}=0$, APP and BASE are identities too ($16384+2\cdot8191$).

The degrees sum to 79,018. The cells that the shortness test reads, and $\mathrm{mk}$, are in $\Gamma_1$, so they precede $\zeta$. The lanes of $Y$ that the test reads hold bits. So except with probability $2^{-135}$, Lemma I0 bounds the cells of $z_0,z_1$ by $2^{112}$ if $\mathrm{mb}=0$, and Lemma I0′ bounds those of the centered $z_0=\sum16^tx_t$ by $2^{109}$ if $\mathrm{mb}=1$.

(iv) *The case $\mathrm{mb}=0$.* All constraints hold and $`X_{992}=1`$, so Assumption (tables)(b) gives (C1) to (C6) with the edits. (It covers the S-box that reads $u_0$, since a constraint says $u_0=0$.) Step (iv) of Theorem C applies with four changes. A child has four digests, each of one commitment. Its challenge wires are outputs of the sponge, run with $\mathrm{ma}=0$, plus the shifts in its $G_1$, and its 21 shifted words read uniquely as digits in range. Its fold adds the pair $(U_0,V_0)$ in its $G_3$. And 42 Boolean wires put $\nu_J$ in $[0,2^{42}-1]$. So a present child lies in $`\mathcal R^*_H(0)`$, and the upper constraints give the step and the ranges of (e8).

*The case $\mathrm{mb}=1$.* The link MSG gives $`X_{992}=1`$ and puts $\mathrm{mb}$ on its wire. The lower constraints give $f_0=1$, (C1) to (C5) for child 0 with $\mathrm{ma}=1$, and the copying constraints of (e8). Take as the child's stage commitments those of the six masked columns behind lanes 0 to 5, with their loose openings. The relation reads them in base 16, as the assignment does. By CANON, PLINK and Y the columns $P$ hold the unique bits of these six commitments and of the child's $U_Y$, and PRE gives its seven digests. Its challenges and $\mathrm{Ver}$ follow as in the first case. Since $`N2^{218}<p`$, NORM gives $\Vert z_0\Vert^2=\nu_0\le b_z^2$ over the integers. Each view has $As_j=U_j$, so $Az_0=\sum16^tU_t$, and REC, EVAL and (C3) give the fold equation. The child's claims are true by (iii). By SLINK it lists the parent's commitments of $S_3$, whose openings serve for both. ∎

This is Theorem 7 of the hiding release. The proof of the lemma needs only that the line loops yield openings, that two views of one commitment give a solution, and that acceptance is a test on one run. So, given steps (iii) and (iv), it also holds with a cap on the challenges' norms, and with the narrower openings of Lemma 45 of [release, then absorb](release-then-absorb.md). That lemma's second route wants 128 accepted points on each line, counting only those that read the references. Collecting $m$ of them without replacement, the first run included, costs at most $m-1$ expected runs, and lines with fewer carry accepted probability below $m/5^{64}$ for each column. With (b) that makes $4+31\cdot127=3{,}941$ runs.

#### The rank

Given the conclusion of Theorem C′ at every level, the ranks make the tree finite. The child of a proof in mode B is not in mode B, and every other proof has rank at least 1 and a larger rank than its children, over the integers. So a path meets each rank from 1 to $\mathrm{st}$ at most twice, the depth is at most $`2\,\mathrm{st}`$, and by induction from the base every set is nonzero (Lemma 8 of the hiding release). One step alone gives neither, and the limits after Theorem C all remain.

It is a pity to show a counter in a proof that is meant to forget its history. But a public bound on depth leaves no choice, a conflict that [Chakraborty et al.](https://eprint.iacr.org/2025/311) point out for malleable SNARKs (their Section 1.1).

**Proposition M (a depth bound must move).** Suppose that rerandomizing keeps the public part, and succeeds with positive probability on each of its own outputs. Then no function of the public part bounds the depth.

*Proof.* For every $d$, composing $d$ identity steps gives a proof of depth above $d$ with the same public part. ∎

The rank may be any value above the children's, so it need not show the tree's size or depth, but each rule has a price. The least value shows the depth. A clock is not consensus data, and bars two successive releases at one tick. A nearly maximal value blocks all later steps. Under [the stamp rule](lattice-node-stamp-rule.md), public data fix the rank whenever a proof changes hands.

### 4. Steps, a second level and the final proof

A ledger needs more steps, smaller proofs, and something short to put in a block. Sections E to G of [the hiding release](../zero-knowledge/hiding-lattice-release.md) treat each of these.

**Nine steps.** Our toy ledger has nine steps in one circuit, selected by one-hot wires. A header hashes a type, an *anchor*, one further word and a value, and the parent opens it. The anchor is a hash chain over the sets that the ledger has published. APP becomes $S_3S_2^q=S_1^{k_1}S_2^{k_2}(T-a)^{f_a}(T-b)^{f_b}$, with bits as exponents.

- *Identity* changes nothing, *seed* starts a tree, *merge* multiplies two sets, and *unmerge* divides one by another.
- *Close* publishes a set and hashes its name into the anchor. *Lift* moves a proof to the next anchor.
- *Start* and *extend* let a *sync service* prove, one published set at a time, that a note's nullifier has not appeared.
- *Spend* shows that a note's commitment is in $S_1$ and its nullifier is not, takes a service's proof from that anchor onward, and makes an output.

These steps have only the shape of a ledger. There are no signatures, so anyone can redirect value. A note keeps one nullifier forever, and the service's header shows it.

Three faults of our steps matter here, and Section E of the hiding release lists others. An empty service proof, followed by a lift over the set that holds the nullifier, spends a note twice, unless consensus keeps every nullifier. Close ignores the value. And whoever knows an output's opening can unmerge it. Rules F and Lemma W in Part 4 deal with the first two, and Proposition U(ii) in Part 5 with the third.

**A second level.** The lists of the $U_j$ and $V_j$ account for around half of a proof, and folding once more shortens them. The prover lays out the lists as the bytes of five *half columns*, which are zero in all rows from 1,024 onward, and its messages hold their commitments in place of the lists. Once $c$ is known it commits to $z$ as four more, and then to the output of a shortness test on $z$ as a tenth. A ten-round sumcheck proves the fold equations, that this output is right, the norm of $z$ and the readings of the lists that $\mathrm{Ver}$ needs. Then the ten are folded again. The last claim evaluates the new fold in the eleventh variable too, which tests that the upper rows are zero. Without that test a prover can park a vector in rows that nothing reads, and forge a proof. By Proposition 9 of the hiding release, extracting the $U_j$, the $V_j$ and $z$ from this level takes an expected 11 runs, for one try at each of its two nonces. With uniform challenges the error is then at most $2^{-135}+10\mu+4200/p$, plus the probability that a solver with a small constant multiple of those runs finds a solution. The composition with Theorem C′, in which the runs multiply, is a sketch there. Hiding carries over, with one more clause in (t), since the new messages are functions of $\mathcal W$. For that, each of this level's two nonces is the first that works, and a failure at this level restarts the run. A release shrinks to about 253 kB, but our circuit cannot merge it.

**The final proof.** To finish, a hash-based *final proof* commits to $z$, the bytes of $G_1$ and $G_3$ and the bits of the hashed commitments in one BLAKE3 Merkle tree, and shows that they satisfy $`\mathcal R^*_H(0)`$ with every $\bar c=1$. By Proposition 10, Lemma 11 and Lemma (equations) of the hiding release, with the trees treated as oracles and with uniform challenges, the first tree determines a list of at most $2^{10}$ candidates. If none is a witness, the verifier accepts only if some challenge is bad, and each challenge, with its 20 bits of grinding where it has them, is bad with probability at most $2^{-128}$. Corollary 12 there makes it non-interactive, against classical queries and, with a larger loss, quantum ones. It takes the final proof's own keyed BLAKE3 calls as [a random oracle](../systems/hash-modes.md), in a layout that lets an extractor follow each digest back to its call, and its extractor list-decodes in polynomial time.

A final proof takes 83–85 kB and a third of a second (Section H there). It hides only what the proof under it already hides. Its verifier reads both keys and the tables, and must separately check the header's opening, that the set is monic, and the rank.

## Part 4: many steps in one circuit

A real ledger has dozens of steps, with richer identities between sets. Here they all share one region of the circuit, and a selector chooses among them. There is room for 40 steps, and [the lattice-node design](../systems/lattice-node-design.md), which starts from this proof, registers 27. Here we have ten in mind, the nine above and one more. [The design's prototype](../../code/systems/lattice-node-design/) runs the design's steps on a variant of this proof.

### 1. The edits and their lemmas

We edit the proof of Part 3, and mark the new theorems with a double prime. Lemmas V, P, N and W use Assumption (tables) of Section 2. Lemmas V and P are parts of step (iii) of Theorem C″. They concern a run that fits values named in time, as in Lemma (reference run), has $\mathrm{mb}=0$, and meets none of the bad challenges whose degrees they count.

#### The registry (edit V)

The prover puts a selector $t\in\mathbb F^{40}$ in $G_1$, and $\mathrm{Ver}$ tests that its entries are bits with sum $1-\mathrm{mb}$. Every step keeps its wires in lane 15. But the table of step $\mathrm{id}$ is written on a *virtual lane*, with cells $`t_{\mathrm{id}}\,e(i,15)`$, to which nobody commits. All 40 tables are written on the same constraints and simply added. The virtual lanes of the steps not chosen are zero, so only one table contributes.

The verifier gets a virtual lane's value at $r$ for free, as $`t_{\mathrm{id}}`$ times that of lane 15. So the 92 lanes become 132 and $`\lambda^*`$ grows by 40 entries, but there is no new column or challenge.

Common constraints fix $e(0,15)=1$, from which a table gets its constants. They let the chosen table read its *sources*: the children's header words, flags and ranks, openings of sets, words of names, range-checked words and permutation outputs. They also tie its *outputs* to the header, which is now 16 words, to $f_0$ and $f_1$, and to 38 messages. An output left unset is 0. An unregistered step holds the constraint $0\cdot0=1$, and $\mathrm{vk}$ hashes all the tables. Mode B copies the header, and $\mathrm{pub}$ is the set columns, the header and $\mathrm{st}$.

**Lemma V (one table holds).** If $\mathrm{mb}=0$, exactly one $`t_{\mathrm{id}}`$ is 1, and that step is registered. Its table holds on lane 15, with the true sources, and the header, flags and messages are its outputs. The error grows by $40/p$ over that of a circuit with 92 lanes.

*Proof.* The selector is in $\Gamma_1$, so it precedes all challenges. Treat the virtual cells as further variables. The tables over them are fixed, their extensions at $r$ are what the verifier uses, and $`\lambda^*`$ precedes $\varrho$, now at degree 131. So items 1 to 4 of step (iii) in Theorem C′ give every constraint, group and wiring claim over the larger assignment. Forty bits with sum 1 in $\mathbb F$ are one-hot, so the other tables read only zeros, and $e(0,15)=1$ makes the chosen table's constants true and $0\cdot0=1$ false. ∎

#### Set slots (edit P)

One fixed identity between sets no longer serves, so the step now chooses the coefficients of a general one. There are three *set slots*, $L$ and $R$ for the children and $O$ for the output. Each has a low and a high column, and the prover sends all six values at $\eta$. For a set slot $X$, put

```math
X_0=\mathrm{lo},\qquad X_1=w_X\,\mathrm{lo}+(1-w_X+v_XT^{4096})\,\mathrm{hi},
```

with bits $w_X,v_X$ and $v_O=w_O$. If both bits are 0 the two columns are separate polynomials, and if both are 1 then $X_1$ is one polynomial of full size. Let

```math
E_0=\mathbf k_0\cdot(O_0,\,R_0O_0,\,O_1,\,L_0O_1,\,R_0^2,\,L_0R_1,\,L_1R_1,\,R_1O_1,\,L_0O_0)+P_0(T)\,L_0^sR_0^{s'},
```

```math
E_1=\mathbf k_1\cdot(O_1,\,R_1O_1,\,O_0O_1,\,L_0)+P_1(T)\,L_1^sR_1^{s'}.
```

Here the polynomials $P_0(T)$ and $P_1(T)$ have degrees 3 and 6, the exponents are bits, and $L^s$ means $1+s(L-1)$. For example, a merge chooses $E_1=O_1-L_1R_1$. In place of APP and BASE, $\mathrm{Ver}$ tests that $E_0+\tau E_1$ and $k_2(O_0-1)$ vanish at $\eta$. The step makes its choices in 35 messages, and also gets 12 openings at three points. The six values take the weights $g^7,g^8,g^9$ and $g^{13},g^{14},g^{15}$ in the row sumcheck, and those of $L$ and $R$ carry the factor $1-\mathrm{mb}$.

The link SLINK is multiplied by $f_1$ for child 1, and by $1-F_L(1-\mathrm{mb})$ for the low columns, where $F_L$ is a flag. A column whose link is off is a free witness for the step. The parent then holds no opening of the child's column. So we index the relation by the set $\Omega$ of columns of $S_3$ whose commitments are opened in the witness, and write $`\mathcal R^*(\mathrm{ma},\Omega)`$. The decider opens both.

**Lemma P (set identities).** If $\mathrm{mb}=0$, then $E_0=E_1=k_2(O_0-1)=0$ in $\mathbb F[T]$, and the openings are true. If $f_J=1$, the high column of $S_J$ is child $J$'s, and so is the low one unless $F_L=1$. The other columns of $S_J$ are free, but fixed in round 1.

*Proof.* Each of the six values has its own power of $g$, whose degree rises to 15, so item 3 of step (iii) makes them the true values at $\eta$. The messages, the three points among them, and the views precede $\eta$ and $\tau$. The new links take exponents of $\mathrm{IO}$ that meet no other range, and all weights stay multilinear. The first test has degree 16,388 in $\eta$ and 1 in $\tau$, and the second has degree 4,095. ∎

This freedom leaves duties to each step. A type of header must fix whether its set has full size. A free column must be opened to a nonzero value, or have its name matched, before any test of membership. And only the proof that reaches the decider is known to have a monic set.

#### The sponge, digests and names (edits S and Z)

In place of Part 1's wide sponge, $H$ is now the Poseidon sponge of [Grassi et al.](https://eprint.iacr.org/2019/458), at width 5 and rate 4, with 8 full and 56 partial rounds of $x^5$. The transcript is a duplex with a fixed schedule, from a constant state that names $\mathrm{ma}$, the parameters and the schedule. A step's hashes put a 16-byte tag for format and length in the capacity. That is still one word, so we expect the same limits as after Theorem C, near 125 bits against classical queries. A child costs 72 permutations, or 81 in position 0, and the step has 40. [The design's tables](../../code/systems/lattice-node-design/fold-check/tables.out) have 81 and 124, the second with 52 for a rule.

A permutation has 96 S-boxes, which we lay out in three stripes of 32. In half $b$ of the circuit, S-box $32a+k$ of permutation $`h<128`$, for $`k<32`$, is constraint $2^{14}b+2^{12}a+32h+k$. Its output is in row $16h+\lfloor k/2\rfloor$ of lane $16+6b+2a+(k\bmod2)$. The lower half skips the nine values of $h$ whose rows hold mask cells.

**Lemma Kr (three stripes).** The wiring inside the permutations is $\mathrm{diag}(\mathrm{act})\otimes L$, where $\mathrm{act}$ marks those in use and $L$ is one $96\times96$ matrix. Its part of a wiring claim takes $96^2$ products, and a few more for each permutation.

*Proof.* After the first five, the input of an S-box is a round constant plus a fixed combination of outputs. The indices of constraint, row and lane each split into a part for $(b,h)$ and a part for $(a,k)$, so $\mathrm{eq}(x,\cdot)$ and $\mathrm{eq}(r,i)\varrho^s$ both factor. ∎

At rate 4, absorbing a digest's 32 elements would take eight permutations. So we draw the coefficients of $B$ uniformly below $q_0=2^{64}-59$ and compute $h=Bx$ in $\mathbb Z[X]/(X^{32}+1)$, which lets three coefficients share a word. Up to the unit $2^{-256}$, the sponge absorbs $`h_{3j}+2^{81}h_{3j+1}+2^{162}h_{3j+2}`$ for $`j<11`$, with $`h_{32}=0`$, and then a nonce or 0.

**Lemma Z (packed digests).** Different bit strings $x,x'$ with equal words give a ternary solution of $B(x-x')\equiv0\pmod{q_0}$.

*Proof.* The coefficients of the two digests differ by less than $2^{16}\cdot2^{64}$. So a difference of words is below $`2^{243}<p`$, and vanishes over the integers. Reducing modulo $2^{81}$ twice shows that all three of its coefficients vanish. ∎

This is Ring-SIS in the infinity norm, with 2,048 columns of degree 32. The two halves of $B$'s rows are two instances, which loses a factor 2. We take the instance from Table 6 of [Dao et al.](https://eprint.iacr.org/2026/1983), who compress commitments with it in Akita and estimate its block size at 556. ML-DSA-65 has 638.

CANON turns down a word of $2^{254}$ or more, so a few sets would have no canonical name. In $\mathrm{Nm}$ we therefore give bit 254 the weight $-2^{254}$, and let it be set only if bits 192 to 253 are. (Stage commitments keep the old rule, and its failure rate of $2^{-118}$.)

**Lemma N (every set has a name).** Every commitment has bits that pass this test, and the bits determine the commitment.

*Proof.* The coefficient of CANON is a sum of nonnegative integers with total below $2^{16}$, so each term vanishes. The readings then cover $[0,2^{254})$ and $[p-2^{192},p)$, which is everything because $`p-2^{254}<2^{192}`$. ∎

A name binds one set, by Lemma 5. But cells are not range-checked, so a set has many names at no cost. No step may conclude from different names that two sets differ, and consensus must recompute every published name outside the circuit.

#### Constants (edit G)

A 43rd wire for the norm gives $b_z^2=2^{42}-1+13\cdot2^{37}$, and in this part we round $\beta$ up to $`660\,b_z=2^{30.61}`$. We take $s=154$, $M=e^{0.31}$ and $`R_{\max}=16`$. Each set becomes a block of its own. From here on a cap is a triple that bounds $(t_J/64,f_J/64,l_J)$.

| Block | Cap |
|-|-|
| Child 0 | $`(6.2,\ 5.4,\ 1.5)`$ |
| Child 1 | $`(6.0,\ 7.0,\ 1.5)`$ |
| The step | $`(1.5,\ 3.35,\ 1.5)`$ |
| Each of the three sets | $`(d+0.05,\ 1.04d+0.05,\ 1.35)`$ |

The weights are $(1.5,4,12)$ in $W_0$, $(2,2)$ in $W_1$, and $(1.56,2.8)$ in $W_5$ to $W_7$. The caps are sized for columns that resemble uniform bytes, and we have no bound on how often an honest input fails them.

**Lemma S6 (six blocks).** With these caps, the bit columns and tails of Part 3, and $x=140\ln2$, Lemma S gives $`\Vert z_A\Vert<2{,}479{,}800`$, against $b_z\approx2{,}486{,}916$.

*Proof.* Lemma S holds for any number of blocks, and [we compute](../../code/recursion/lattice-proof-node/pads_and_tails.py) its bound. ∎

#### The ledger's rules (edit F)

Consensus would like to keep only a *window* of recent nullifiers, clearing it after each *epoch* of blocks. The double spend of Part 3 lifted a proof over a set that consensus had forgotten. So the anchor now records where epochs end, and a lift may not cross there. These are rules F.

- *Steps.* A header's type is *transaction*, *service*, *closed block* or *opened block*. Seed, spend, merge, unmerge and lift make transactions, and merge, unmerge, lift and close take nothing else. A service proof comes only from start or extend. Extend takes a service proof, whose nullifier and starting anchor it keeps, and spend takes one for its own nullifier. Each also takes a closed or opened block, whose header holds the name of its set. Close advances the anchor to $H(\mathrm{anchor},\mathrm{name},\mathrm{ep},\mathrm{val})$, and lift requires $\mathrm{ep}=0$. Unmerge opens both sets to nonzero values. The tenth step, *open*, has no children and takes any set, and its result can never be closed. It lets a wallet rebuild every closed block from the chain.
- *Consensus (Chain).* A block's header must have the type *closed block*, and its anchor becomes the tip. Its list, read canonically, must agree with its set at a fresh private point. The name is recomputed, $\mathrm{val}$ is the block's public balance, the previous anchor is the tip, and $\mathrm{ep}=1$ exactly if the block ends an epoch. No value may repeat in the block or the window, which is cleared after $\mathrm{ep}=1$. Relays test the anchor, and the final proof's verifier checks that the set is monic, tests the rank against a clock, and checks unused words.
- *Tables.* A ledger's $\mathrm{vk}$ has no tables beyond those of its steps, since any other table may mint. No table may read an absent child's header or set, relate full-size sets when $F_L=1$, or use one tag at two lengths.
- *Provers.* Each child must be admissible in both positions, each set is tested alone, and there is no cap on row norms. The parser checks every word that should be constant, so that a maker cannot use one as a tag. Seeded randomness comes from ChaCha20, which avoids the birthday loss of a 128-bit block cipher, and its seed is a hash, under the prover's secret key, of a tape, the whole request, and an identifier of the code and its floating-point results. Otherwise a repeated tape can reuse masks.

**Lemma W (window).** Assume a ledger's $\mathrm{vk}$, the rule Chain, and extraction down to steps with no children. Assume that $H$ is collision-resistant within and across tags, that a name binds its set, and that no preimage of the first anchor is found. Take a merge of spends at an anchor $a$ of the chain. Then each spend's nullifier lies in no set from its note's up to the last set with $\mathrm{ep}=1$ at or before $a$.

*Proof.* Identity and mode B keep the set and the header. By the types, the path from a spend up to the top has no other steps than merge and unmerge, which take two children at one anchor and keep it, and lift, which adds a link with $\mathrm{ep}=0$. The spend's own anchor $a_1$ is that of its service proof, below which there are only extends and one start. Spend ties the start's anchor to a link that holds the name of the note's set, and opens that set to a nonzero value at the nullifier. Each extend adds a link that holds the name of a set, which it opens in the same way. So $a$ is the end of a chain of links: the note's, those of the extends up to $a_1$, and those of the lifts. Walking back from $a$, collision resistance identifies each with the published $(\mathrm{name},\mathrm{ep},\mathrm{val})$, and the walk cannot pass the first anchor. Names bind, so the sets opened are the published ones up to $a_1$, and every later set up to $a$ has $\mathrm{ep}=0$. ∎

Later sets are in the window, so no set is missed. Chain is needed. A block's prover who may choose $\mathrm{ep}$ brings the double spend back, and without the canonical reading a nullifier plus $p$ passes as a new one. The rank makes extraction end. It can be left out, and Part 5 shows what is then lost.

### 2. Theorems

#### Soundness

Here is what we have meant by correct circuits. The pages that it cites number the children 1 and 2.

**Assumption (tables).**

(a) *Part 1.* Every satisfying assignment with $`X_{992}=1`$ obeys (C1) to (C6) in Section B of [the closed merge](module-sis-closed-merge.md), read on our inputs $X_e$. These give Boolean flags and $f_J\cdot\mathrm{Ver}$, the child's challenges, its folds, its carried claims, the ranges and the step.

(b) *Part 3.* The same holds with (e1) to (e8), which is condition (C′) in Section D of [the hiding release](../zero-knowledge/hiding-lattice-release.md). A row has at most 100 variables, and the exponents of $\mathrm{IO}$ are distinct and below $2^{13}$ in both forms. The lower constraints and groups alone give (C1) to (C5) for child 0, with its own $\mathrm{ma}$ equal to $\mathrm{mb}$ and with six stage lanes and seven digests if $\mathrm{mb}=1$, and the five copying constraints of (e8). The upper ones give (C1) to (C5) for child 1, the step and the ranges of (e8).

(c) *Part 4.* Clause (b) holds with edits V, P, S, Z and G and the reading of Lemma N, and with the ranges of (e8) if there is a rank. A row has 92 variables and 40 virtual ones, and the table of a step reads only its own virtual lane. The exponents of $\mathrm{IO}$ are distinct and below 6,144. The two summands have degrees at most 6 and 3 in each variable, the row sum has degree at most 15 in $g$, and there are seven bit columns. The copying constraints cover the 16 words of the header in place of the header and the name. A child's rank enters multiplied by $f_J$, and no registered table reads an absent child's header or set. With the pads defined below, the tables also read padded lanes less their pads, hold the rows fixed to 0 and any links for pads, and range $\nu_J$ to the stated $b_z^2$.

(d) *Lemma W.* The tables of a ledger's $\mathrm{vk}$ enforce rules F and the facts about steps listed in that lemma's proof.

**Theorem C″ (one step with a registry).** Take the hypotheses of Theorem C′, with clause (c). From a prover that ends in $`\mathcal R^*(\mathrm{ma},\Omega)`$, an extractor with 33 expected runs obtains that theorem's conclusion and those of Lemmas V and P, with four changes. An absent child has rank 0 but an arbitrary header and set. A present child comes with the columns of its set that are linked: both, or the high one if $F_L=1$ and $\mathrm{mb}=0$. A name that a step reads is that of *some* bits of $`U_{S_3}`$, and mode B copies no name. And whether sets are nonzero or monic is up to the step. The error is at most

```math
2^{-135}+31\mu+64725/p+\epsilon_A+2\epsilon_B,
```

whose first three terms make about $2^{-134.6}$. Here $\epsilon_A$ and $\epsilon_B$ are the success probabilities of solvers with 99 expected runs, for Module-SIS at $\beta=2^{30.61}$ and for the problem of Lemma Z.

*Proof.* We establish the two facts of Lemma (reference run), where a run fits if the columns of $S_3$ in $\Omega$ are the views in its witness, and apply part (a). A solution for the digest lies in one half of $B$'s rows, and a solver that plants its instance in a random half loses a factor 2.

(0) Equal packed words have equal bits, or give a solution by Lemma Z. Stage commitments and $U_Y$ keep words below $2^{254}$, so the rest is as in Theorem C′.

(iii) The selector, the messages of edit P and $F_L$ are in $\Gamma_1$, and a run that fits has $t$ Boolean with sum $1-\mathrm{mb}$. Follow the five items of Theorem C′. A virtual lane's table is $`t_{\mathrm{id}}`$ times that of lane 15, and the new factors on links and claims are fixed by messages, so item 2 stands. By clause (c) and Lemmas V and P, the degrees are at most $131+63$, then 33, $15+6+2047$, 90, $3+2^{15}$, 6,143, 2,047, 895 and $16388+1+4095$, which [sum](../../code/recursion/lattice-proof-node/pads_and_tails.py) to 64,725. If $\mathrm{mb}=1$ then $t=0$, and the lower constraints hold. Lemmas I0 and I0′ do not depend on $b_z$.

(iv) Follow Theorem C′. The coefficient of CANON is a sum of nonnegative integers with total below $2^{16}$, so each term vanishes. Hence the columns $P$ hold the unique bits of their commitments, and $\mathrm{Nm}$ holds bits that pass the test of Lemma N and spell $`U_{S_3}`$. PRE gives the products of $B$ with these bits, and the constraints reduce and pack them, so the sponge absorbs the child's words. The 43 Boolean wires, the last of weight $13\cdot2^{37}$, put $\nu_J$ in $[0,b_z^2]$, and $`b_z^2<p`$. For each linked column, SLINK makes the commitment that the child lists equal to the parent's, and the opening from the line loop serves as the child's. If $\mathrm{mb}=1$ both columns are linked, to those of $S_3$. With BASE gone, nothing is claimed of an absent child but what clause (c) says. Lemmas V and P give the step. ∎

Honest outputs of the shortness test still fit, at $2^{34.75}$ against $2^{35}$, and in mode B at $2^{33.75}$ against $2^{34}$. Parts (b) and (c) of Lemma (reference run) apply too.

In strict time the digest, at block size 556, now sets the price of the solvers' terms. Priced as in Section D of [the hiding release](../zero-knowledge/hiding-lattice-release.md), they come to about $2\sqrt{198\,t_P/2^{0.292\cdot556}}$ for one try and runs of time $t_P$. This [reaches](../../code/recursion/lattice-proof-node/pads_and_tails.py) 1/2 at $t_P=2^{150.7}$, and is $2^{-62.9}$ at $t_P=2^{27}$, far above the first three terms. The solver in part (b) of Lemma (reference run) replaces the 198 by 8. With $A$ at the block size 560 that Lemma M+ guarantees, by a reduction that keeps a sixteenth of the probability, $A$'s term is the larger, and the figures for part (a) are $2^{148.5}$ and $2^{-61.8}$.

A column outside $\Omega$ still has a view one level down, when its own proof is extracted, but nothing ties that view to the parent. The next lemma marks how far one step reaches.

**Lemma (reach of one step).** Take the setting of Theorems C′ and C″.

1. The bit $\mathrm{ma}$ is a parameter of both, fixed before the first challenge, and $\mathrm{Dec}$ uses $\mathrm{ma}=0$. Two proofs in one $`\mathcal R^*(\mathrm{ma})`$ with equal digests read the same $G_1,U_Y,G_3$, or give a solution.
2. One step does not put $`\mathrm{st}_J`$ in range. When the parent has $\mathrm{mb}=0$, a present child has $`\mathrm{st}_J<\mathrm{st}`$ over the integers if it meets the theorem's conclusion too, and, when it is in mode B, so does its own child.
3. A nonzero output set does not make the children's sets nonzero.

*Proof.* The first is step (0), with $\mathrm{ma}$ fixing the reading. For the second, $`\mathrm{st}_J=p-1`$ meets the ranges of (e8). But the further levels put $`\mathrm{st}_J`$ in $[0,2^{40})$, and then nothing can wrap. For the third, unmerge's $S_3S_2=S_1$ holds for $S_1=S_2=0$ and every $S_3$. ∎

#### Hiding

This is hypothesis (t) of Theorem H in full. It is read on the tables at hand, virtual lanes included, and any pads of mode A count as input.

**Assumption (shape).**

- (t1) Each scalar that A hashes is a function of the input, $\zeta$ and A's earlier shifted challenges. It reads no carry, free cell, idle lane, shift or $y_A$. A's folded columns are functions of the input, $\zeta$ and the idle lanes.
- (t2) B's readings and scalars depend on its shifts only through its challenges. Its summands read masked columns only through their readings. Only $h_1$ and the final fold read the commitments of lane 21 and $\mathrm{mk}$.
- (t3) In B's row summand no lane multiplies a masked reading. The weights of the lanes are functions of B's challenges and A's shown ones, of degree at most 11 in $g$ outside (e4).
- (t4) Every item of the enlarged transcript that the simulator does not draw is computed efficiently from the drawn items and $\mathrm{pub}$.
- (t5) No constraint or link reads the cells of (e3) or the free cells of (e4), and only upper constraints read the wires of (e5).

**Theorem H″ (hiding with a registry).** Assume (s), (t) and (c″), the form of Theorem H's hypothesis (c) for this part: on valid children and a true step, both provers' claims are true at all challenges with $\tau\ne0$, whatever the words of $`U_{S_3}`$. A true step is a registered one, at a rank that (e8) allows. As in (c), we exclude inputs turned down for a root of unity or a rounding check. For every $H$, every digest key, all but $2^{-8000}$ of keys $A$, all admissible children that the decider accepts and every true admissible step,

```math
\mathrm{SD}(\mathrm{Rel},\mathrm{Sim}(\mathrm{pub}))\le2^{-131.5}.
```

So releases of two such inputs with one public part are within $2^{-130.5}$. A decider that tests at random points adds $65/p$ for each test.

*Proof.* Follow steps (0) to (11) of Theorem H. By (t5), the 146 masking values of (5) to (7) are as before. In mode B the selector and the coefficients of edit P are zero, and the value of lane 15 and every reading of $S_1,S_2$ carry the factor $1-\mathrm{mb}$. A's selector and coefficients are cells of masked columns. The new entries of $`\lambda^*`$, A's wiring claim and the $`m_{J,t}`$ are values of one fixed table at shown challenges, whichever step was taken. By (t3) the terms in $g^{13}$ to $g^{15}$ put no weight on a lane, so Lemma L keeps its top degree 12.

The carries now have width $(154^{-2}+4250\cdot8750^{-2})^{-1/2}/17=5.952$. Lemma R holds at every width from 5.88 for the same keys, and gives $\varepsilon\le2^{-138.1}$. The abort costs $2^{-140}$ by Lemma S6. As $\Vert v\Vert\le75.8$, clipping costs less than $2^{-146.7}$, and an honest $y_l$, at most $2^{33.75}$, leaves $\mathrm{mk}$ in range. So [we get](../../code/recursion/lattice-proof-node/pads_and_tails.py) $`\delta_{\mathrm{run}}\le2^{-137.75}`$, and 16 runs at $`2\delta_{\mathrm{run}}`$ each give at most $2^{-132.75}$, which leaves a bit to spare. ∎

The simulator can still output $\bot$. For a hash that behaves randomly, almost every restart is for a $Y$ out of range. So $`\rho_{\mathrm{fin}}\approx0.999`$, and all 16 runs fail with probability about $2^{-159}$.

Real samplers cut off the Gaussian's tails. An arbitrary hash may force all 64 attempts, but we need not pay 64 times, because a cut matters only in an attempt that could end the loop.

**Lemma (tail cuts).** In Theorem H″, keep true randomness and exact filters and keep tests, and replace the exact samplers as follows.

- (s1) For every input, the Gaussian cells that a run draws outside its attempts are within $\kappa_0$ of exact, jointly with its uniform draws.
- (s2) In an attempt $y_B=x_1+8x_2+64x_3$. Each cell of each $x_i$ independently draws a uniform class $j$ modulo 16, and then a point of that class from $`\mathcal D_{s_1}`$, with $s_1=s_0/\sqrt{4161}$, conditioned on a window that loses mass $\kappa_j$. These losses have mean $\bar\kappa$ and maximum $\hat\kappa\le2^{-100}$.

Then $`\mathrm{SD}(\mathrm{Rel},\mathrm{Sim}(\mathrm{pub}))\le16\,(2\delta_{\mathrm{run}}+\delta_{\mathrm{cut}})`$, where $`\delta_{\mathrm{cut}}=\kappa_0+3.003\,N\max(\hat\kappa,M\bar\kappa)+2^{-220}`$.

*Proof.* Making the cells of (s1) exact costs $\kappa_0$, and bad challenges cost $2^{-225}$. Without windows, $y_B$ follows $`\mathcal D_{s_0}`$ within a factor $1\pm2^{-300}$, by Poisson summation: the classes are smooth as $s_1/16>8.4$, and the fibers of $(1,8,64)$ are cosets of a lattice whose basis has operator norm at most $`9<s_1/15`$.

Fix a state before the attempts, with good challenges and $\Vert z_A\Vert\le b_z$. Let $\phi$ be the share of values $(U_0,V_0)$ that the filters do not drop, counting those that restart the run. By step (9), an attempt without windows ends the loop with probability $b\ge(1-2^{-13})\phi/M$.

Windows raise a probability by a factor of at most $(1-\hat\kappa)^{-3N}$, so the outcomes that end the loop gain at most $`3.001N\hat\kappa\,b`$. They lose at most the probability that some cell is outside its window and $\Phi_r(y_B)$ is not dropped. A given cell is outside with probability $\bar\kappa$. Fix its vector $x_i$ and one other. By Lemma R the third makes $\Phi_r(y_B)$ uniform within a factor $1+2^{-12}$, so the loss is at most $`3N\bar\kappa(1+2^{-12})\phi\le3.003NM\bar\kappa\,b`$.

Couple the loops attempt by attempt. The one without windows makes at most $1/b$ attempts on average, so $b$ cancels. Sum over the runs as in step (11). ∎

**Assumption (samplers).** Every sampler draws from a window that reaches 14.6 standard deviations to each side of the Gaussian's center, and (s2) holds. Outside the attempts, a run makes on average at most $N$ draws at width 6, and $23N$ others, none of which loses more than the worst class modulo 16 at width 154. It agrees with a sampler within $2^{-250}$ of exact, as long as no draw of that one leaves its window.

Then $\kappa_0$ is at most $2^{-250}$ plus the sum of these losses, and [we compute](../../code/recursion/lattice-proof-node/pads_and_tails.py) $`\delta_{\mathrm{cut}}\approx2^{-135.08}`$. So with tail cuts a release is within $2^{-130.6}$ of the simulator, and two inputs are within $2^{-129.6}$. Floating-point filters, the precision of the samplers' tables and timing stay under (s).

#### Refusals and pads (edit H)

Refusals are outside Theorem H″, and they do leak. The step's block reads the witness, copied words, and other people's sets at the step's own points. This lets a set programmed at chosen points make a step's refusal a membership oracle on a private point. [A test](../../code/systems/lattice-node-design/tests/pad_leaks.out) exhibits this on the design's fold with its pads omitted, for a set programmed at 1,000 points and a step that copies the value read to many wires. [Another](../../code/systems/lattice-node-design/tests/steering.out) crafts the words a step hashes until its block exceeds the cap. Similarly, a true step can be refused because it repeats a secret word, and a valid release near its caps may not be rerandomized. Releasing after every step would protect private children, but not the step itself.

The test fails on data with structure, so the cure is to make all data look random to it. A lane $e\in\mathbb F^n$ is now committed as the bytes of

```math
x_i=e_i+\sum_{m<4}a_m\binom im,
```

and its *pad* $a$ is sent in $G_1$. For a uniform pad, any four of the $x_i$ are independent and uniform, whatever $e$ holds. Lemma Wh in Part 5 shows that this is enough to flatten the spectrum. The verifier takes the pad off again, by

```math
\tilde e(r)=\tilde x(r)-\sum_{m<4}a_m\Theta_m(r),\qquad\sum_m\Theta_m(r)\,t^m=\prod_b\left(1-r_b+r_b(1+t)^{2^b}\right).
```

The pads number 160 messages: four go to each of the 28 element lanes and four to each of the 12 set lanes. The pads that a prover draws are zero on the first try and fresh at each retry. In modes P and A these are the pads of lanes 12 to 27 and of the free set columns, and in mode P also those of its own stage lanes, which are not among its own messages. Mode B pads only its own stage lanes, in the runs after its output first fails admission. The pads of what comes from the children, and of $S_3$, are fixed by the input. Every stage lane holds 0 in four rows that avoid the free cells of (e4). The lane's cells then determine its pad, and the relation uses the lane with that pad subtracted. For any stage lanes it inherits, a parent sends their pads in its $G_1$, and its constraints force those rows to be 0. Mode A leaves its stage lanes, which are masked, without pads, and mode B takes no pad off a masked lane. A link carries a set's pad to the parent, and the pad is hashed into its name. The canonical pad is 0 if the set passes its test as it is, and otherwise the first block to pass in one SHAKE256 output on the set. A prover gives $S_3$ this pad at every try, and Chain recomputes a name under it.

Admission becomes part of parsing. A parent inherits seven byte columns from a proof: the low and high bytes of its response, its three stage columns and the two of its set. An integer test $\mathrm{Adm}$ asks that these together meet the cap $(6.02,6.45,1.84)$, and that the set alone meets $(1.97,1.98,1.17)$. The test is the same in both positions, and a maker retries until its output passes. Mode A tests Lemma S on all 24 byte columns as one block, with at most 320 tries. The constants become $b_z^2=2^{42}-1+5\cdot2^{37}$, $\beta=2^{30.47}$ and $M=e^{0.281}$.

**Theorem (with pads).** (a) Theorem C″ holds for the views less their pads, with the same error and the new $\beta$, and with the name also hashing the pad of $S_3$.

(b) Let $S_3$ have a pad, and let $`\varepsilon_{\mathrm{pad}}`$ bound the probability that a run of mode A finds none. Under its other hypotheses, Theorem H″ holds for all children that the decider accepts and *every* true step, with $`16\,\varepsilon_{\mathrm{pad}}`$ added to the distance. The probability that the simulator outputs $\bot$ is a function of $\mathrm{pub}$, for which we have no bound.

(c) Under the hypotheses of Lemma (a pad is found) in [release, then absorb](release-then-absorb.md), $`\varepsilon_{\mathrm{pad}}\le2^{-319}`$.

*Proof.* (a) In step (0), equal views have equal cells in the four rows, hence equal pads and equal readings. In step (iii), the pads are messages in $\Gamma_1$. A padded lane enters each sum as $`x_i-\sum a_m\binom im`$, a linear form in row $i$ less a weight fixed by messages, whose extension at $r$ is the verifier's $\tilde e(r)$. So no degree changes, and by clause (c) the new links take unused exponents below 6,144. In step (iv), a cubic in $i$ is fixed by its values at four rows. So for a present child the pads that the parent sends are those that the child's cells determine, and both read the same $G_1$ and $G_3$. If $\mathrm{mb}=1$, neither side puts a pad on lanes 0 to 5. For a linked set column, the link gives the parent the child's pad.

(b) A's pads and retries precede its challenges and are readings of masked columns, so they count as input. Fix pads that pass. Lemma S is tested on A's actual columns, so the abort still costs $2^{-140}$. The rows fixed to 0 are not free cells, so the 146 masking values are as before. Whether B's output passes $\mathrm{Adm}$, and so whether the next run pads B's stage lanes, is an event of the transcript. The simulator follows it and draws those pads as B does, and a pad shifts the elements of Lemma U by constants. Now $\Vert v\Vert\le68.7$, and clipping still costs less than $2^{-146.7}$. So given pads that pass, a run is within $`2\delta_{\mathrm{run}}`$ of the simulator's, and in all it is within $`2\delta_{\mathrm{run}}+\varepsilon_{\mathrm{pad}}`$.

(c) This is the cited lemma, which builds on Lemma Wh and assumes that the tests err by less than a factor 1.001. ∎

Sets and private proofs in mode P must find pads too. Theorem 3(c) in Part 5 bounds the failure of a try, for random hashes, in a form of these pads whose top cell takes no carry. We expect the same here, but the caps leave too little room for that proof to absorb the carry.

With the design's leaner pads (Appendix C there), no refusal occurs in the same tests. But the leak moves into time. If the first try is unpadded, a stranger can force a retry whose delay reveals the step's secret: a threshold on the time [guesses it](../../code/systems/lattice-node-design/times/pad_leaks_times.out) in 346 to 367 runs of 400. Padding private steps from the first try, under a keyed seed, lowers the count to 197 to 213, no better than chance. Pads should be derived from the seed so that repeats agree; masks must be reseeded after a retry, since a repeated tape otherwise links releases.

Pads come with faults of their own. They let a proof's maker choose 768 bytes, four words in each of its six stage lanes, and these last until the next release. A needless pad is accepted, so it is a visible tag that can reach the block's final proof. A proof's messages do not include the pads on its stage lanes, and the input to a final proof is a proof without them. This means a padded closing proof needs one more merge first, and it stalls if that merge also needs a pad. Appendix C of [the lattice-node design](../systems/lattice-node-design.md) uses a leaner form, in which no proof on the network holds a pad.

Three more faults call for rules, with or without pads. A set's coefficient that is not written canonically gives the set a second name, so verifiers must refuse it. If two notes have the same note commitment, one of them is lost. Finally, a mechanical check of a table against rules F can be evaded, for instance by a table that still copies an absent child's header, so a table's author must ensure that the table keeps the rules.

#### The commitment key at an ordinary modulus

A 255-bit modulus is far from those at which Module-SIS is usually studied. We can trade modulus for module rank, by replacing each coefficient $a$ of the key with the first five balanced digits of $a/p$ in base $q=2^{50}-2687$. A short kernel vector of $A$ is then almost one of the new matrix, and the rounding error is short too.

**Lemma M+ (modulus switch).** Let a solver for Module-SIS with module rank 4, $n$ columns, modulus $p$ and norm $\beta$ succeed with probability $\epsilon$. For any $\theta>0$ it gives a solver for $[A'\mid I]$, with $A'$ uniform modulo $q$, module rank 20 and 3,300 columns in all, at norm $`\beta\sqrt{1+(1+\theta)\,1280/12}`$. This one succeeds with probability at least $`\epsilon\,\theta/(1+\theta)-2^{-142}`$.

*Proof.* With $G=(1,q,\ldots,q^4)$, the map $a\mapsto\lfloor qGa/p\rceil\bmod q$ has fibers of 16 points, or 17 for a share of $2^{-32}$. Keep a column of $A'$ with probability equal to the product of its 256 fiber sizes over $16^{256}(17/16)^5$, or 1 if that is less, and lift it uniformly. The first $n$ kept columns give a matrix $A$ that is uniform within $2^{-143}$.

Draw $`M\in\mathrm{GL}_4(R_p)`$, and run the solver on $MA$ to get $x$. Let $E=qGA/p-\lfloor qGA/p\rceil$. Since $Ax=0$, the vector $y=Ex$ is integral, and $A'x+y=0$ once $x$ is padded with zeros. Given $MA$ and $x$, the matrix $M$ is still uniform, so the columns of $A$ are pairwise uniform within $2^{-200}$. The entries of $E$ are centered, with variance below $1/12$. So $\mathbb E\Vert y\Vert^2\le1280\Vert x\Vert^2/12$, and Markov's inequality ends the proof. ∎

At $\theta=1/15$ the norm grows by $2^{3.42}$, which from $\beta=2^{30.61}$ [gives](../../code/recursion/lattice-proof-node/constants.py) block size 560. Putting a uniform matrix in the form $[A'\mid I]$ costs about $64/q$. An instance of module rank 10 over $X^{128}+1$, restricted to solutions in $\mathbb Z[X^2]$, has this shape with the same number of ring columns. [Klooß et al.](https://eprint.iacr.org/2026/575) use that ring and modulus in RoKoko, and [Dao et al.](https://eprint.iacr.org/2026/1983) estimate in their Table 14 that module rank 10 reaches 128 classical bits at norm $2^{39.9}$, against our $2^{34.0}$. That table counts gates, which charges more than core-SVP, and the same script gives its instance block size 357. To apply the lemma to a key expanded from a seed, we must program the expansion.

### 3. Tests

Assumptions (tables) and (shape) are facts about a large circuit, and the circuits of Parts 1, 3 and 4 are specified here but not built. Thus we test the forms these assumptions take on [the design's prototype](../../code/systems/lattice-node-design/), whose fold departs from the fold here by the changes described in [that design's Appendix G](../systems/lattice-node-design.md#3-one-step-of-the-fold). [Two programs](../../code/systems/lattice-node-design/fold-check/) compare the prototype's tables with that appendix's equations.

For soundness, a deviating prover attacks [43 of the 45 common checks](../../code/systems/lattice-node-design/tests/fold_forgeries.out), including the links, the set slots, the registry and the rows fixed to 0. It does so wherever a check applies: at the top or as child 0, as child 1, and in mode A under a release. Each forgery is accepted once the check that it targets is deleted, and is refused when the check is present, also inside a final proof. Two of the forgeries are partial, since they waive the child's FIN2, and are not put in a final proof. Those two target the test that $\mathrm{mb}$ is a bit and the rule that a release's child is not in mode B. No forgery targets the row mask or the test of the flags; the shortness test is attacked in its form for modes P and A only. [A planted key](../../code/systems/lattice-node-design/tests/large_word.out) exercises Lemma N. A forgery shows that its check is needed but not that the checks suffice.

For hiding, [a mechanical check](../../code/systems/lattice-node-design/tests/shape.out) of the tables confirms (t5), and the map from the 146 masking values to the scalars shown has full rank. [Eleven exact tests](../../code/systems/lattice-node-design/tests/links.out) find no link in 400 releases, even when given the pads of mode A. Switching off any of eleven masks lets its test succeed, in five cases by linking the input and in six by predicting an item of the release from the inner proof. The offset that rejection removes is too small for 400 releases to show, so we test that step alone, at 256 times the offset, and it centers the response. These tests do not cover the extractors, Lemma R at full size, timing, pads on sets, the ranges of (e8), the constant proof for an absent child, the caps by block of Lemmas S and S6, or the steps and the rule Chain of edit F.

## Part 5: termination and refusals

One-step soundness lets an extractor descend the tree, but does not say that the descent ends. Sections 1 and 2 study this for recursive proofs in general. Section 3 returns to our own, and shows why pads work.

### 1. What one step proves

Suppose that identity is a step, and that a cheat shows an accepted proof of a false header $x$. The extractor returns a perfectly good step: $x$ follows from $x$, and here is an accepted proof of $x$. It can go on saying so forever, and never be wrong about a single step.

A *step system* has headers $x$ and an efficient predicate $\phi(x;x_1,\ldots,x_k;w)$, with a bounded number $k$ of children. A step with $k=0$ is a *base* step. The true headers are those with a finite derivation, the least fixed point $\mathrm{lfp}$. Allowing infinite derivations gives the greatest fixed point $\mathrm{gfp}$.

A *scheme* has a verifier $\mathrm{Check}$, a prover $\mathrm{Rel}$, and a public relation $\mathrm{Legal}$ that says which parents may follow which children. We name four properties.

- CMP (completeness). Valid children, whoever made them, and a true legal step give a valid output, except with probability $\gamma$.
- HH (forgetting). The output is $\varepsilon$-close to a distribution $D(x)$ that depends only on its header.
- RER (rerandomizing). Identity is legal.
- KS1 (one-step extraction). An algorithm that prints an accepted proof in time $t$ extends, keeping its randomness, to one that prints a step with accepted children in time $t+\tau$, except with probability $\kappa(t)$.

KS1 is a strong form of the recursion heuristic, and a concrete form of what [Chakraborty et al.](https://eprint.iacr.org/2025/311) call *fast extraction*. For our merge proofs it is an assumption. It adds a fixed time $\tau$, whereas the extractors of Theorems C to C″ make 30 to 33 expected runs of the prover, so that their time multiplies at each level.

The model has no clock, advice or oracle, and $t$ includes all honest work. So it can speak of properties like supply integrity (that no value is created), but not of theft from an honest signer.

A *clause* is a set Bad of headers with an efficient pointer $J$. Any step for a bad header has a bad child $x_J$, except with probability $e_C$. An attacker *walks* if it prints a bad header in time $t$, and then in time $T$ prints $d$ steps, each for the child to which the last one points. Call the probability of this $\mathrm{WALK}(t;d,T)$.

**Theorem 1 (one step and many).** (a) Given KS1, for every $d$, an attacker of time $t$ gets a bad header accepted with probability at most $d(\kappa+e_C)+\mathrm{WALK}(t;d,d\tau)$, where $\tau$ includes the time of $J$, and $\kappa$ and $e_C$ are nondecreasing and taken at time $t+d\tau$.

(b) If every accepted proof has a step with accepted children, then every accepted header is in $\mathrm{gfp}$.

(c) Let $\phi$ read no proofs. Let $C$ be an efficiently decidable set of pairs $(x,u)$, and let $\mathrm{Back}(x,u)$ efficiently give a step for $x$ whose children lie in $C$, or come with proofs in $u$ that $C$ verifies. Take the recursion over any argument $(P,V)$ that is complete and knowledge-sound for every circuit as large as the recursion's own together with $C$. Then there is a verifier $V'$ that accepts every $x$ in $C$, while $(P,V')$ has the same completeness and $\kappa$, with $\tau$ longer by the time of $\mathrm{Back}$. If the argument is witness-indistinguishable for those circuits, statistically or computationally, then $(P,V')$ forgets in the same sense, and if it is zero-knowledge then so is $(P,V')$.

(d) Such a $C$ covers all headers of any type that has identity, or a merge with an empty child. With both merge and unmerge, in either form of Proposition U and with $n\ge2$, it covers all headers whose multiset is not empty. This remains so if the header also carries a counter, provided that for every value one can efficiently find counters of the children that lead to it. An example is an additive counter under Ajtai commitments or Regev or GSW encryption, where nobody holds the key and no step reads the key or the opening.

*Proof.* (a) Apply KS1 $d$ times, following $J$. No base step has a bad header, so unless something fails the result is a walk. (b) Every accepted header follows from accepted headers, and by the Knaster–Tarski theorem $\mathrm{gfp}$ is the largest such set.

(c) On the circuit of steps whose children $V'$ accepts, let $V'$ also accept the special proof $(\top,u)$ whenever $(x,u)\in C$. Otherwise $V'=V$. On a special proof the extractor prints $\mathrm{Back}(x,u)$, which is a true witness for that circuit. The prover is unchanged, and special children are witnesses like any others. For forgetting, let $D(x)$ be the output on the first witness for $x$.

(d) Let $\mathrm{Back}$ be the identity or the empty merge. With unmerge, let it derive $x$ from $(xB,B)$, or from $xB$ alone in form (ii), and $xB$ from $(x,B)$, with $B$ in $C$ too. (Take $B$ to be one element, and derive a header of the full size $n$ as a merge of two nonempty parts. Held as polynomials, the multisets are those that split into linear factors.) Step the counter back, for example by giving a second child the encryption of 0 with zero randomness, and subtracting that of 1. ∎

The verifier $V'$ is contrived, so this is a limit on what KS1 can prove and not an attack on any system. Under (d), KS1 gives only facts about the top steps, and facts that pass downward from the parser, such as ranges. Supply integrity is not such a fact. It is a clause, which part (a) bounds only when walks are hard. Ruling out short cycles is not the point: an additive counter modulo a huge number does that, and falls under (d). Chakraborty et al. meet the same problem in malleable SNARKs, where they leave the depth unbounded and make extraction end by assuming *adversarial one-way functions*.

So hard walks suffice, and an efficient $C$ makes KS1 insufficient. The ground between is open, and includes counters updated by gadget decomposition, a maximum or bootstrapping. The fixed points do not tell us whether walks are hard. If the step is $x=f(x_1)$ for a permutation $f$, then $\mathrm{gfp}$ is everything, yet for a random-looking one-way $f$ we expect nobody to walk back much further than they have computed forward. A counter that falls from $2^{128}$ makes $\mathrm{gfp}=\mathrm{lfp}$, yet allows walks of every feasible length.

### 2. Hidden measures, forwarding and unmerging

The rank of Part 3 rules out long walks, but everyone sees it. Could it hide inside the proof instead? Not if releases forget statistically. Then each header fixes the distribution of the hidden value, and its median is a rank that depends on the header alone.

**Theorem 2 (a hidden rank gives a public one).** Let a *rank* now be any map from the finitely many proofs to a well-ordered set. Take a legal edge from a child $x_J$ to a parent $x$, with a witness and a valid proof for each child.

(i) Suppose that on every valid proof of $x_J$, $\mathrm{Rel}$ has some probability of giving a valid proof of higher rank. Then the highest rank of a valid proof is greater for $x$ than for $x_J$.

(ii) Suppose instead that an honest release of $x_J$ is valid, and $\mathrm{Rel}$ raises its rank, except with probability $\gamma$. Let HH hold statistically, with $`\gamma+2\varepsilon<1/4`$. Then $\mathrm{med}(x)>\mathrm{med}(x_J)$, where $\mathrm{med}(x)$ is the least $a$ such that a draw from $D(x)$ has rank at most $a$ with probability at least $1/2$. Computational forgetting suffices if the holder of two proofs can compare their ranks, given advice.

If either holds on all such edges, they form no cycle, and so RER fails.

*Proof.* (i) Feed $\mathrm{Rel}$ the child of highest rank. (ii) The child is $\varepsilon$-close to $D(x_J)$, and given a valid child the parent is $\varepsilon$-close to $D(x)$. So among independent draws the parent outranks the child with probability above $3/4$. But with probability at least $1/4$ the parent is at or below its median while the child is at or above its own. That is a contradiction if $\mathrm{med}(x)\le\mathrm{med}(x_J)$. ∎

The constant $1/4$ is tight, and is the one known from non-transitive dice. The median need not be efficiently computable. If all merges of sets up to size $n$ are legal, it takes at least $n$ values.

What can replace rerandomizing, then? Often it is enough to pass the proof on as it is.

**Lemma F (forwarding).** Let $G$ be a game over releases that satisfy HH. Suppose that every later use of a shown release either hides, as in HH, or involves no secret, and that neither headers nor refusals depend on which copy is used. Let $G'$ forward a shown honest release wherever $G$ would rerandomize it under the same header. What the attacker sees in $G$ can be simulated from what it sees in $G'$. The converse holds given the *pattern*, which says from which earlier copy each copy was made. The error is at most $2\varepsilon$ for each copy and each later use that hides.

*Proof.* In one direction, rerandomize each forwarded copy. In the other, replace each copy by the original to which the pattern traces it. In both, redo the later uses that involve no secret, and keep the outputs of those that hide. Such an output, like a rerandomized copy, is $\varepsilon$-close to a fresh draw from its $D(x)$ whichever copy it was built on, so changing that copy costs at most $2\varepsilon$. ∎

The pattern is empty when only one party derives the header, as a wallet does unless a retry or a clone shows the same nullifier. Otherwise it shows the route that a proof took. So where public data fix the rank (Theorem 40 of [release, then absorb](release-then-absorb.md)), a proof that others will show again should travel below that value, leaving room for one more release. A mark that its maker leaves in the bytes lasts until the next release.

Even at depth $D$ a tree can have $2^D$ nodes, and we would like to extract only a few paths. Unmerge makes that harder, since it subtracts. Let a header be a multiset $S$ of at most $n$ elements and a value $\mathrm{val}$, and let the depth be bounded by $D$, as with the rank of Part 3. A base step inserts elements, opens each to a weight, and sets $\mathrm{val}$ to their total. Merge adds headers.

**Proposition U (what survives unmerging).** (i) Let unmerge subtract one child's header from the other's, as in Part 3. Apart from the bounds $n$ and $D$, the true headers are all sums and differences of base headers that leave no element with negative multiplicity. From an accepted proof, at most $D+nD(1+u)$ uses of KS1 open its elements to weights that total $\mathrm{val}$, or open one element to two weights. Here $u\le D$ bounds the unmerges on a path.

(ii) Instead let each element be the digest of a whole balanced base step, let headers have no value, and let unmerge take one child and output any nonempty part of its multiset (a monic divisor of positive degree). Then merges alone give the same true headers, and $D$ uses of KS1 extract the base step behind any chosen element.

*Proof.* (i) To derive a combination, merge its positive terms and then unmerge the negative ones. An element of a set lies in a child's set, so $D$ uses follow it down to a base step that opens it. Keep the first weight found for each element. The *excess* of a header, $\mathrm{val}$ less the total of these weights, is additive, so a nonzero excess passes to a child. To see which, a merge needs no new weights and an unmerge needs those of $S_2$. At a base step a nonzero excess gives two weights for one element. For sets held as polynomials, follow irreducible factors, and treat the leading coefficient as one more value. (ii) Follow the element. ∎

The 40-bit rank allows depths up to $2^{41}$, where form (i) makes up to about $2^{95}$ uses of KS1 for sets of $2^{13}$ elements. If $\tau=2^{27}$ and $\kappa(t)=t\cdot2^{-134.6}$, the bound on the summed errors reaches 1 at a depth just above $2^{20}$. [Release, then absorb](release-then-absorb.md) works this out after its Theorem 40, along with the term $d\kappa$ of Theorem 1(a).

Form (ii), a design on paper, repairs the third fault of Part 3's steps, since an output can no longer be removed without the rest of its payment. It shows which elements belong together, and the sets that sync services read would have to be rebuilt outside the circuit.

### 3. Admission without refusals

Theorem H holds for every admissible input. So randomness that is drawn, tested and redrawn *before* A's challenges costs nothing in that theorem, and this is where pads live. It remains to see why four random elements can flatten a lane of 2,048.

At each complex embedding $w$ of the ring, a block of $m$ columns becomes an $n\times m$ matrix. The caps bound three features of its Gram matrix: the mean over $w$ of its trace, the mean of the trace of its square, and its largest eigenvalue. A fourth moment controls the last two, and a fourth moment sees only four rows at a time.

**Lemma Wh (whitening).** Suppose that the 32 cells of a uniform element are independent, and each uniform on an interval. At one embedding, let $Z$ be $m$ columns with uniform pads, less their mean, and let $V$ be the variance of an entry. Let $Y$ be any fixed columns, and put $`G=Y^*Y/n`$ and $`C=Y^*Z/n`$. Whatever the lanes hold,

```math
\mathbb E\,\mathrm{tr}\left(\frac{Z^*Z}{nV}-I\right)^4\le\frac{2m^3+m}{n^2}+\frac{105m^4+m}{n^3},
```

```math
\mathbb E\,\mathrm{tr}\,(CC^*)^2\le\frac{V^2}{n^2}\left(m^2\,\mathrm{tr}\,G^2+m\,(\mathrm{tr}\,G)^2\right),\qquad\mathbb E\Vert C\Vert_F^2=\frac{Vm\,\mathrm{tr}\,G}n.
```

*Proof.* The four binomials are a basis of the cubics and $`n<p`$, so any four rows of a lane are independent and uniform. Lanes are independent. An entry of $Z$ is $z=\xi+w^{32}\xi'$, where $\xi$ and $\xi'$ come from the column's two lanes and have one distribution. As $w^{64}=-1$, this gives $\mathbb Ez^2=0$. Centered cells are symmetric, with even moments below a Gaussian's, and $|z|^{2j}$ is an average of powers of real linear forms in them. So $k=\mathbb E|z|^4/V^2\le2$, and a row $z_i$ has $\mathbb E\Vert z_i\Vert^8\le105m^4V^4$.

The matrix $`M_i=z_i^*z_i/V-I`$ has mean 0, and $`\mathbb E[M_iKM_i]=\mathrm{tr}(K)I+(k-2)\,\mathrm{diag}\,K`$ for any fixed $K$. Expand $\mathrm{tr}(\sum M_i)^4$. Terms in which some row appears only once vanish. The patterns $iijj$ and $ijji$ give at most $m^3$ each, $ijij$ at most $m$, and $iiii$ at most $105m^4+m$. The columns $C_j$ of $C$ are independent, with covariance $VG/n$ and $`\mathbb E\Vert C_j\Vert^4\le V^2((\mathrm{tr}\,G)^2+\mathrm{tr}\,G^2)/n^2`$, which gives the other two. ∎

The hypothesis holds within $2^{-127}$ if we keep only 254 bits of a word, and write them as 31 cells in $[-128,127]$ and a top cell in $[0,63]$. Centering the bytes can instead push the top cell up to 64, which Lemma (a pad is found) of [release, then absorb](release-then-absorb.md) handles for the pads of Part 4.

Here we apply the lemma to the proof of Part 3, with the top cell kept below 64 and with pads drawn at every try.

- A proof's own lanes, 12 to 27, get fresh pads. Modes A and P redraw them until Lemma S gives $b_z$.
- Stage lanes get fresh pads in modes P and B, and none in mode A. As in Part 4, a proof sends in $G_1$ the pads of all the lanes that it reads. The parent fixes four readings in each stage lane of its children to 0, away from row $1^{11}$. A proof also fixes four in each lane of its own output set, and of its children's sets unless $\mathrm{mb}=1$, so a set has room for 16 fewer coefficients. The relation and the decider read through these rows, and mode B reads no pad on a masked lane.
- A set's pad is 0 at first, and then comes from an extendable-output function $H_n$ of the set and a counter. We take the first that passes the set's test with words below $2^{254}$. Names and anchors are recomputed outside the circuit, since free pads would give second anchors.
- In mode P, column 0 is uniform bytes. The decider includes $\mathrm{Adm}$, in place of its caps on single columns, exact over the integers and with the caps of Part 4, and a maker restarts until its output passes. There is no cap on row norms.

**Theorem 3 (no refusal at admission).** Make these changes, with $b_z^2=\lceil1.05\cdot2^{42}\rceil$, one more wire for the norm, and at most $`R_{\mathrm{pad}}`$ tries with fresh pads. Take the hypotheses of Theorems H and C′, read on the changed circuit.

(a) Theorem C′ holds for the views less their pads. Its error grows by $96/p$, and $\beta$ by 0.035 bit.

(b) For every $H$ and all children that pass $\mathrm{Adm}$, if the output set passes its test, a run of mode A finds no pad with probability at most $`2^{-R_{\mathrm{pad}}}`$. Theorem H holds for such inputs, admissible or not, when the decider accepts the children and the step is true, with $`2^{-R_{\mathrm{pad}}}`$ added to $`2\delta_{\mathrm{run}}`$, and with a simulator that also tests $\mathrm{Adm}$ on its output.

(c) Model $H$ and $H_n$ as random functions, each try's digests as new to $H$, and the words of hashed commitments as uniform. A set fails one try with probability at most 0.41, so one found with $q$ classical queries fails all its padded tries with probability at most $`(q+1)\,0.41^{R_{\mathrm{pad}}}`$. For quantum queries the factor $q+1$ becomes $8(q+1)^2$. For children and an output set as in (b), a try in mode P fails with probability at most $p_f=0.77$, independently of other tries. The output of a simulated run is too long or fails $\mathrm{Adm}$ with probability at most 0.66.

*Proof.* (a) Argue as in part (a) of Theorem (with pads). Here the rows fixed to 0 are links, four for each of the 12 stage lanes and the 12 lanes of the three sets. They make each pad a function of the cells, the same for child and parent, and raise the degree of $\mathrm{IO}$ by at most 96.

(b) Sum Lemma Wh over the 32 embeddings, apply Markov's inequality, and add the mean back. [We compute](../../code/recursion/lattice-proof-node/pads_and_tails.py) that, with probability at least $1/2$, the eight wire columns meet the cap $(7.85,7.90,1.65)$, while their cross block $C$ with the children and the set has operator norm at most 1.13 and root mean square Frobenius norm at most 0.9. For the two blocks together, $f$ is the sum of theirs and $2\Vert C\Vert_F^2$. And $l$ is at most the top eigenvalue of the $2\times2$ matrix with their $l$ on the diagonal and 1.13 off it. Lemma S then gives $b_z$.

For hiding, condition on pads of A that pass, which precede its challenges and are readings of masked columns. B's pads join the transcript as uniform words, and $\mathrm{Adm}$ is an event of the transcript, as step (11) needs. Clipping now costs $2^{-139.5}$, which keeps $`\delta_{\mathrm{run}}\le2^{-130.6}`$, and an honest $y_l$ is still below $2^{34}$. A run with no such pads aborts.

(c) For a set, the same computation puts its two padded columns within $(1.97,1.98,1.17)$ except with probability 0.41. For quantum queries, read all the padded tries of a set as one value of a random function, and apply Lemma 4 of [the page on address handles](../delivery/sealed-address-handles.md) with one more query for the check.

For a proof, write its response as $z=x+y$, where the low bytes $D_0$ of $z$ are uniform given $x$. In mode P, $y$ is column 0 and $x$ is the fold of the other 31 columns, under a challenge that is independent of $y$ and of the pads. In the simulator, split the Gaussian of the response as a convolution: draw a real vector with covariance parameter $\Sigma-1510^2I$, then $y$ of width 1,510 on the coset that remains, and let $x$ add the fold of the nine public columns. By Lemma R this changes nothing beyond a factor $1\pm\varepsilon$, and since $1510/256>5.88$ the lattice $256\ker\Phi_r$ is smooth at that width, so $D_0$ is uniform. In both cases the stage lanes are padded independently of $x$ and $y$ (the rows fixed to 0 fix readings, and their cells carry the pad), and $D_1=x/256+(y-D_0)/256$.

Given $x$, apply Lemma Wh to the block $Z$ of $D_0$ and the three stage columns, each divided by its own deviation, with the set and $x/256$ as the fixed columns. Three tail bounds supply the rest. Lemma S bounds the norm of a fold. At one embedding $w$, the value $c_j(w)$ has $\mathbb E\,e^{\langle\xi,c_j(w)\rangle}\le e^{32\Vert\xi\Vert^2}$ for $\xi$ in the plane. So a fold of columns whose Gram matrix has trace $T$ and norm $l$ has the moment generating function of its squared length bounded by that of $128\,l$ times a sum of $T/l$ unit exponentials. And the same argument bounds the squared length at $w$ of a column with subgaussian cells by a sum of $n$ exponentials, which covers $y$ and the simulator's Gaussian.

In mode P, given that the pads pass Lemma S, the events of (b) hold with probability at least $1/2$. Then $T\le41.4$ and $l\le5.3$, and $x/256$ has squared length at most 0.26 at every embedding. The block of the set and $D_1$ has $l$ at most the sum of theirs, and $(y-D_0)/256$ adds at most its length times $\Vert Z\Vert$ to the cross block with $Z$. Combining the blocks as in (b), [we compute](../../code/recursion/lattice-proof-node/pads_and_tails.py) that the seven columns are within $(5.99,6.26,1.81)$ and $\Vert z\Vert^2<0.6\cdot2^{42}$, except with probability 0.54. So a try succeeds with probability at least 0.23. For the simulator the figures are $(6.02,6.37,1.82)$ and $0.9\cdot2^{42}$, except with probability 0.66. ∎

For proofs, the model of part (c) is a heuristic, since the circuit computes $H$. Releasing every private proof, at [about 60 ms](../../code/systems/lattice-node-design/times/tables.out) extra per proof, would leave none in mode P. By (b), the failures in (c) would then depend only on the public part, for every $H$, with only $H_n$ random. The figure $2^{-121.9}$ stands if $`R_{\mathrm{pad}}\ge140`$. At that value, (c) bounds the failure of all tries in mode P only by $0.77^{140}\approx2^{-52.8}$, and $2^{-128}$ [takes](../../code/recursion/lattice-proof-node/pads_and_tails.py) 340 tries. The cap $`R_{\max}`$ on runs must suit the rate at which outputs fail $\mathrm{Adm}$, and the bound of Theorem H for an arbitrary hash grows with it. At 0.66, all of 200 runs fail with probability below $2^{-119}$.

So pads remove the refusals that come from admission, though not those excluded in hypothesis (c). The number of retries still depends on the input, and a prover who can be timed must hide that too.
