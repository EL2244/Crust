# A block proof of 28–31 kB that commits to every carry first

In [Tachyon](../../01-tachyon.md), one proof covers all the payments in a block, and with curves it takes [17.7 kB](../../code/shared/tachyon-sizes). Our [recursive design](../systems/recursive-design-specification.md) does the same job with hash-based proofs that anyone can merge. Its 81 kB variant, named for the size of those proofs, ends each block with a 60 kB proof that we call the *seal*. How much shorter can that last proof be, without bringing in another hash function?

A block proof is never merged again, so no circuit has to verify it. We can therefore prove the seal's statement in a second proof system, still on BLAKE3 but tuned for length. It spreads its data over very long Reed–Solomon codewords, so that about a dozen opened positions suffice. It also commits to every carry of every addition inside the hash, which leaves a single layer of quadratic constraints to check.

The result, the *commit-first proof*, takes 28–31 kB, about half the seal and under twice Tachyon's proof. The price is time. On one core, our prover finishes a block in 1.1 s at 31 kB and 3.0 s at 29 kB, against 0.60 s with the seal. Checking takes about 13 ms, against 9. We prove the interactive proof knowledge sound, and bound classical attacks on the non-interactive one, assuming that its own hash calls are ideal and used nowhere else.

## 1. Two ideas and the main theorem

### Opening few columns

A [hash-based proof](../../06-short-proofs.md) arranges its witness in a table, encodes each row as a polynomial of degree below $k$ evaluated at $n$ points, and commits to the $n$ columns with a Merkle tree. The verifier opens a few columns at random. Much of the proof consists of these columns and their paths, so we want each one to count for as much as possible.

Suppose that we can extract a witness whenever $a$ of the $n$ columns would pass. A cheater then has fewer than $a$ good columns, and each opening is worth $\log_2(n/a)$ bits. The usual analyses stop at the Johnson radius, where $a$ is about $\sqrt{nk}$. Our 29 kB proof has $k$ near 7,000 and $n$ near 15 million, so that would mean about 324,000 columns, and 5.5 bits for each opening.

Our [projected-quotient test](projected-quotient-testing.md) checks a quotient with values in a huge field through a short random projection of it. It needs only 16,374 columns to pass, which makes an opening worth 9.8 bits. Eleven openings and a proof of work then reach 132 bits. With so little agreement, the list of tables that could explain the tree may be exponentially long. So the verifier first asks for values at many random points outside the code's domain. The answers *pin* the table: they single out one candidate from the list.

The test has two long messages, these answers and a polynomial. At the same parameters they would take over 52 kB, far more than we hope to save. The prover therefore commits to them in a second, much smaller table, and opens that by the same test. There are three Merkle trees in all: one for the witness, and one for each message.

### Committing to every carry

The circuit that we prove verifies another proof, so it consists mostly of BLAKE3 calls. BLAKE3 is built from XORs, rotations and 32-bit additions. The first two are linear over $`\mathbb{F}_2`$, and an addition becomes linear once its carries are known. In $011+001=100$, for example, the carries into the three positions are $110$, and the sum is $011\oplus 001\oplus 110$. If the table holds all the carries, then every intermediate value of the hash is an XOR of committed bits. One quadratic constraint checks each carry, as in the adder of [Diamond and Posen](https://eprint.iacr.org/2023/1784).

This is not the cheapest choice, since carries fill almost nine tenths of the table. Our *four-layer proof* commits to every fourth carry and recomputes the others in four layers of gates. At about the same proving time it is 1–2 kB shorter.

The reason to commit to them all is the Fiat–Shamir transform. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how to prove false statements in a standard argument that leaves a circuit's inner wires uncommitted. Their circuit is deep enough to compute the Fiat–Shamir hash, so its wires can depend on the very challenges that will test them. That deserves attention here, where the circuit is made of the hash that draws the challenges. Among their suggested countermeasures is to commit to intermediate values, and like the seal we leave only one level of products uncommitted. They leave open whether such measures suffice, and ours too is a heuristic guard, which none of our bounds uses.

### What we prove

**Main theorem.** Let the layout of the seal's circuit in the table pass the checker of Lemma 6.

- (a) With uniform challenges, the commit-first proof is round-by-round knowledge sound for that circuit (Theorem 8). At the parameters of Appendix A, every round has error at most $2^{-132}$, counting its proof of work.
- (b) If the flags of each hash call are constants, as in our layout, then the constraints have degree at most 2 in the committed bits. On a satisfying table, every wire of every hash call is an XOR of committed bits and constants (Lemma 7).
- (c) Unless one of the first two challenges is bad, at most one table is pinned before any challenge tests a constraint (Lemma 9′). Before all challenges only a list is fixed. At our parameters it has about $2^{11}$ tables, and the pinned table of an accepted run lies in it except with probability $2^{-82}$ per attempt (Lemma 9).
- (d) Model as ideal the keyed BLAKE3 calls that make the proof's trees and challenges. Take the hypotheses of Theorem 10, which include the *separation hypothesis*, that no circuit and no other ledger code makes such a call, and the *rotation assumption*, on how BLAKE's column symmetry is counted. Then with $C$ classical queries by all parties, extraction of a satisfying assignment from an accepted proof fails with probability at most about $C2^{-132}+C^22^{-257}$.

The 132 bits rest on our own theorem for the test. Published coding bounds give the same protocol a much weaker guarantee (Section 6).

Part (d) serves supply integrity, the guarantee that no value is created, and it covers the last proof only. The recursion underneath [assumes extraction](../../07-recursion.md), just as it does under the seal, so the second proof system adds to what the design relies on and removes nothing. Section 6 describes the heuristics that join the two. It also proves extraction for an idealized, non-succinct twin of the whole recursion with this proof on top, against classical queries and under hypotheses on the twin's round errors, hash layout and circuits (Proposition 11).

## 2. Setting and measurements

### The statement

The recursive design's circuits verify one another's proofs, and we call this recursion the *cycle*. To verify a proof in full, a circuit would have to evaluate the constraint matrices of the circuit below it, which is expensive. It takes the values as hints instead, and folds them into a running claim, the *accumulator* $\text{acc}=(a,\text{val})$, of 1,320 bytes. The claim is that the multilinear extension of all the registered matrices has the value val at the point $a$. A digest, the *registry key*, identifies those matrices. Whoever checks the last proof *decides* the accumulator by computing that value, once, outside any circuit.

Each proof in the cycle travels with its accumulator, its circuit's id, a small number called its rank, and a root that commits to what it proves. The proofs that wallets and miners pass around are *mergeable*, and are masked to hide their witnesses. The *block circuit* $\mathsf{c}$ verifies one mergeable proof and folds its matrix claims into acc, in 1,957 hash calls. Its statement is a four-word digest $\mathsf{h}$ of id, rank, registry key, root and acc, and its rank is 3. We write $\mathsf{Sat}(\mathsf{h};z)$ when the 64-bit words $z$ satisfy the constraints of $\mathsf{c}$, with every hash call computed correctly, and with public words $(1,\mathsf{h},\text{id},3,0)$.

To *close* a block, its prover [rerandomizes](../../08-zero-knowledge.md) the last mergeable proof, making a fresh one, and then proves $\mathsf{Sat}$. We compare four ways to prove it.

- The *seal* uses [the cycle's own proof system](../recursion/self-verifying-proof-format.md), with the parameters called Seal there. It rests on the [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md).
- The *commit-first proof* comes in three *shapes*, or parameter sets, which we call fast, middle and short. A fourth shape has one tree, and sends the two long messages in the clear. The theorems below treat three trees, and a Lean theorem covers the one-tree shape (Section 7).
- The *four-layer proof* uses the layers of [the flat wallet proof](flat-wallet-proof.md), Section 4.1, with one tree and with SHAKE128 as its oracle. The end of Section 5 defines it and states its bound.
- A [*terminal*](recursive-backend-block-proof.md) proves $\mathsf{c}$ in a first layer that stays hidden, and proves that layer's openings in one or two more. Section 5.3 of that page joins it to the cycle.

### Sizes and times

All figures are for the 81 kB variant, on the real block circuit. The table gives [median times](../../code/short-proofs/commit-first-block-proof/block/times.out) on one core of a Xeon Platinum 8375C, for a block of two payments, with [those of the terminals](../../code/short-proofs/recursive-backend-block-proof/recursive-design), whose sizes and checks are means. Each closing time includes about 0.3 s for rerandomizing. The *depth* counts the levels of products above the committed bits, in each layer of the block proof. It says nothing of the recursion below, where the [proofs that a note is unspent](recursive-inner-proofs.md) keep uncommitted layers.

| Block proof | Depth | Size, kB | Closing time, s | Check, ms |
| --- | --- | --- | --- | --- |
| Seal | 1 | 59.8 | 0.60 | 9 |
| **Commit-first, fast** | 1 | **30.8** | 1.1 | 13 |
| **Commit-first, middle** | 1 | **28.8** | 3.0 | 13 |
| **Commit-first, short** | 1 | **28.1** | 7.5 | 14 |
| Commit-first, one tree | 1 | 40.5 | 1.3 | 13 |
| Four-layer proof | 4 | 28.6; 27.7 | 1.3; 3.0 | 11; 13 |
| Terminal, two layers | 2, 8 | 17.7; 17.0 | 2.4; 4.7 | 31 |
| Terminal, three layers | 2, 2, 8 | 15.1; 14.6 | 4.0; 7.7 | 47; 51 |

Semicolons separate figures for two shapes. Most of the work parallelizes: with eight cores, the three commit-first proofs themselves need 0.13, 0.38 and 0.92 s. A large block makes little difference. Listing 4,095 payments adds 0.02 s to rerandomizing and 2–3 ms to a check.

Checks are timed warm. For the commit-first and four-layer proofs, 10–11 ms of the check goes to deciding the accumulator. The seal's check decides it too, within its 9 ms, but with the cycle's own program, which stores the matrices differently. The verifier's fixed data, its *circuit files*, take 22–27 MB, and a cold check takes 0.11–0.15 s.

Since the seal can also trade time for length, the fair comparison is at equal time. We [retuned it](../../code/short-proofs/commit-first-block-proof/block/seal_shapes.out) across seven shapes, not necessarily the best ones. It is 52.7 kB at 1.1 s, 48.7 kB at 2.3 s, 47.4 kB at 3.3 s and 46.8 kB at 4.4 s, with checks of 8–9 ms throughout. For the same closing time, then, the commit-first proof is about 0.6 times the size of the seal.

![Block proof size against closing time. The retuned seal falls from 60 to 47 kB, the commit-first and four-layer proofs lie near 29 kB, and the terminals lie between 14 and 18 kB.](figures/commit-first-block-proof-1.svg)

*Figure 1. Size against [closing time on one core](../../code/short-proofs/commit-first-block-proof/tools/size_figure.py). The dashed line is Tachyon's block proof.*

### What the shorter proofs assume

The terminals are shorter still, and they assume more. Start from the extraction that the design assumes for the seal. Every other row of the table then needs a heuristic about the seal's challenges (Section 6), and further uses of the random-oracle heuristic: one for the commit-first and four-layer proofs, and two or four for the terminals. The commit-first proof adds no hash function, the four-layer proof adds one, and the terminals add two.

All of them rest on the projected-quotient test. Published coding bounds alone guarantee at most 47 bits for the weakest round of our three-tree shapes, and at most 39 for the one-tree shape and the four-layer proof. We have no such figure for the terminals.

### When the block is smaller than Tachyon's

A block pays for its proof once. Take a payment with two inputs and three new notes: one for the payee, one for change, and one that returns unused fee. Without memos, it adds [352 bytes](../systems/recursive-design.md) to our block. For Tachyon's [we count](../../conventions.md#costs) 947 bytes, beside its block proof. So [our block is the smaller one](../../code/shared/tachyon-sizes/crossings.out) from 18–23 payments, where with the seal it takes about 70. If Tachyon alone puts the change in the fee's note, its payment adds 755 bytes, and the counts rise to 26–33 and 105.

Our scanning wallet, which tries to decrypt every payment, gives up this gain. Each payment then carries an ML-KEM-1024 ciphertext and takes [2,272 bytes](../systems/recursive-design.md), so Tachyon's block is smaller at every size, as long as its memos average under about 1.3 kB per payment (1.5 kB with two new notes).

## 3. Tools

We write V for the verifier and P for the prover. Letters are local to a subsection unless we say otherwise.

A protocol is *round-by-round knowledge sound* if two things hold. First, each prefix of a transcript, with the committed columns, fixes a set of *bad* values for the next challenge, whose density is at most that round's *error*. Second, an efficient extractor that reads the columns and the transcript finds a witness in every accepted run with no bad challenge. This is the notion that survives Fiat–Shamir in the random-oracle model, where a cheater can retry any one round.

### 3.1 The projected-quotient test

Suppose that P claims $f(\xi)=y$ for a committed row $f$, where $\xi$ lies in an extension field. If the claim is true, the quotient $(f(x)-y)/(x-\xi)$ is a polynomial in $x$. With many claims there are many quotients, and V compresses them by a random linear map $\gamma$ down to the small field of the code. P sends the polynomial $z$ that should result, and V compares it with the opened columns. This one comparison tests that the rows are close to the code, that the early answers were true, and that a later linear claim is true as well.

The test does not quite force the rows to be polynomials. Take the row $1/(x-b)$, which is far from every polynomial of low degree, and answer with its true value $1/(\xi-b)$. The quotient is a constant times $1/(x-b)$. A projection to a field of $2^{32}$ elements kills that constant with probability $2^{-32}$, and then $z=0$ passes. That is far too likely to ignore. So the extractor accepts *fractions* with denominators of small degree, and Section 3.3 reads a table from any of them.

**Parameters.** Let the field $F$ have $Q$ elements. The *oracle*, meaning the committed columns, defines at most $n$ points $(x,v)\in F\times F^w$. For an honest prover they are the values of $w$ rows of degree below $k=d+1\ge 2$. A set of points always has distinct $x$. Fix a number $\eta$ of projections with $n\le Q^{\eta}$, an agreement $a$, and a bound $s_0$ on denominators. Put $m=a-d$.

**Fractions.** The *norm* of a pair $(p,g)\in F[X]^{1+w}$ is $\max(\deg p,\deg g-d)$. A *fraction* is a pair with $p$ monic and with no common factor, and it *fits* a point if $g(x)=p(x)v$; otherwise it *misses* the point. Honest rows $f$ are the fraction $(1,f)$, of norm 0.

**Claims.** A *claim* of gap $D\ge 2$ consists of a finite $F[X]$-module $\mathcal{R}$, weights $\psi\in\mathcal{R}^w$ and a value $y\in\mathcal{R}$, where the minimal polynomial of $X$ on $\mathcal{R}$ has no factor of degree below $D$. It asserts that $\sum f_i\psi_i=y$. In the example above, $\mathcal{R}$ is the extension field and $X$ acts as $\xi$. The claim's *defect* at $(p,g)$ is $\sum g_i\psi_i-py$, and its *quotient* at a point is $(x-X)^{-1}(\sum v_i\psi_i-y)$.

**The test.** V draws a *sample* $`(\mathcal{R}_0,\varphi)`$, and P completes it to a claim by answering $y$. Later any final claim $(\mathcal{R},\psi,y')$ is fixed, with gap $D'$ and defect $\Delta$. V draws a uniform linear map $`\gamma:\mathcal{R}_0\oplus\mathcal{R}\to F^{\eta}`$. P sends $`z\in F[X]_{<d}^{\eta}`$, which *agrees* at a point if $z(x)$ is $\gamma$ of the two quotients there. For a set $E$ of $a$ points, let $N(E)$ hold the pairs of norm below $m$ with $g=pv$ on $E$ and with both defects zero. The extractor finds this space by linear algebra. A fraction *passes* on $E$ if some $z$ agrees on $E$, and $N(E)$ is nonzero and consists of multiples of that fraction.

**Samples.** Each of $\ell$ samples evaluates a random combination of the rows at a random point. Let $[K:F]=D$, and let $K^{\circ}$ be a set of generators of $K$ over $F$. Draw all $\xi_j\in K^{\circ}$ and $a_j\in K$ uniformly; $K^{\circ}=K$ serves if V refuses non-generators. Then $`\mathcal{R}_0=K^{\ell}`$, with $X$ acting as $\xi_j$ on factor $j$, and $`\varphi_i=(\beta_ia_j^{e_i})_j`$. The exponents $e_i$ are below $w'$, and rows that share an exponent have $\beta_i$ that are independent over $F$.

**Theorem 1 (projected-quotient test).** Outside a set of samples of density $\varepsilon_1$, each answer $y$ pins at most one fraction $`\pi^{*}`$, with the following property. For every final claim, outside a set of $\gamma$ of density $\varepsilon_2$, if some $z$ agrees on a set $E$ of $a$ points, then $`\pi^{*}`$ exists, has norm at most $s_0$, and satisfies $`\Delta(\pi^{*})=0`$ and $`0\ne N(E)\subset F[X]\pi^{*}`$. The errors $\varepsilon_1$ and $\varepsilon_2$ are given below.

This combines Theorems 1G and 4 and Lemma 6 of [the page on the test](projected-quotient-testing.md), which has the proofs. Only the numerical bounds need the formulas that follow.

Fix a cut-off $1\le t_0\le m$ and error shares $\alpha>0$ and $`0<\mu\le\bar{\mu}\le\mathsf{e}`$, where $\mathsf{e}=\exp(n/Q^{\eta})$. For $`s+u<t_0`$, the number of fractions of norm $s$ that fit $a-u$ points, with $u\ge 0$ least, is at most

```math
\Lambda(s,u)=\min_{s<j\le\min(2s+1,m-u)}\frac{Q^{2s+2-j}-1}{Q-1}\binom{n}{d+j}\Big/\binom{a-u}{d+j}.
```

Each pole and each missed point makes a fraction less likely to pass, so it has the weight $\mathsf{w}(s,u)=\min(\bar{\mu},\mathsf{e}Q^{-\eta(s+u)}n^u/u!)$. The probability that the samples fail to tell two fractions apart is governed by $`\mathcal{E}(j,c)=\prod_{i<\ell}((j+Di)/|K^{\circ}|+c)`$. Assume that $\mathsf{o}=Q^{-\eta D}\mathsf{e}/\bar{\mu}$ is at most 1, and put $c_0=(w'-1)/|K|+\mathsf{o}$. For each $`\rho<\min(t_0,m-1)`$, fix $`j_{\rho}`$ with $`\rho+2\le j_{\rho}\le m`$, and put

```math
\mathsf{s}_{\rho}=(\ell+1)(\rho+2)\Big(\frac{Q}{Q-1}\Big)^{\ell+2}Q^{\max(\rho,3\rho-j_{\rho}+2D^2-2D+1)}\,\mathcal{E}(j_{\rho},w'/|K|).
```

Summing over these $\rho$ and over $`s+u<t_0`$ and $`s'+u'<t_0`$, the errors are

```math
\varepsilon_1=\sum\frac{(\Lambda\mathsf{w})(s,u)\,(\Lambda\mathsf{w})(s',u')}{\mu^2}\,\mathcal{E}(d+s+s',c_0)+\sum\frac{\mathsf{s}_{\rho}}{\alpha Q^{\eta\rho}}\binom{n}{d+j_{\rho}}\Big/\binom{a-\rho-2}{m-j_{\rho}},
```

```math
\varepsilon_2=Q^{-\eta t_0}\binom{n}{d+t_0}\Big/\binom{a-t_0}{d}+\alpha+\mu+\mathsf{e}Q^{-\eta\min(s_0+1,D')}.
```

We also need to know that the pinned fraction misses few of the agreeing points. For a fraction fixed before $\gamma$, and for $j\le n$, the probability that it passes on some set where its norm and its misses add up to $j$ or more is at most $`\mathsf{w}_0(j)=\mathsf{e}Q^{-\eta j}n^j/j!`$. This is Lemma (fractions and misses) in Section 3.1 of [the flat wallet proof](flat-wallet-proof.md). In the non-interactive proof, the samples and $\gamma$ must be expanded from a full 256-bit state.

### 3.2 Three kinds of round

From here on the fields are $`F=\text{GF}(2^{32})\subset L=\text{GF}(2^{64})\subset K=\text{GF}(2^{128})=\mathbb{F}_2(\varpi)`$, and $D=D'=4$. We write $y^{(t)}$ for $y^{2^t}$, and $\text{eq}(r,c)=\prod_b(1+r_b+c_b)$.

A round marked $\langle j\rangle$ has error at most $j/|K|$. To *grind* $g$ bits is to give the challenge $g$ extra bits that V requires to be zero, a proof of work that divides the error by $2^g$. Every marked round is ground by $4+\lceil\log_2 j\rceil$ bits, so its error is at most $2^{-132}$.

V keeps a running claim, whose claimed value is $v$. Each of the following rounds halves the sum that the claim is about.

- $`\mathsf{E}_e(\tau)`$ is a sumcheck round for one bit of $\sum_c\text{eq}(\tau,c)P(c)$, where $P$ has degree $e$ in that bit. P sends the coefficients $h_1,\ldots,h_e$ of the round's polynomial, since $v$ determines the constant one. V draws $r$ and adds $\sum_j(r^j+\tau)h_j$ to $v$. It is marked $\langle e\rangle$.
- $\mathsf{H}$ halves an inner product $\langle A,B\rangle$. P sends the cross terms $`c_0=\langle A_{lo},B_{hi}\rangle`$ and $`c_2=\langle A_{hi},B_{lo}\rangle`$. V draws $x\ne 0$ and adds $c_0/x+xc_2$ to $v$. The new vectors are $`A_{lo}+xA_{hi}`$ and $`B_{lo}+B_{hi}/x`$. It is marked $\langle 2\rangle$.
- $`\mathsf{S}_h`$ halves a sum $`\sum_{t<2h}Q_t`$. P sends $`\epsilon=(\sum_{t\ge h}Q_t)^{(-h)}`$. V draws $b$ and adds $\epsilon^{(h)}+b\epsilon$ to $v$. The new terms are $`Q_t+bQ_{t+h}^{(-h)}`$ for $`t<h`$. It is marked $\langle 1\rangle$.

Any other terms of the claim pass through a round with coefficient 1.

The rounds $\mathsf{S}$ are there because constraints speak of bits, while the table holds elements of $K$. If $e_u$ and $`e_u^{*}`$ are trace-dual bases and $`\Omega=\sum e_u\text{bit}_u`$, then $`\text{bit}_u=\sum_t(e_u^{*}\Omega)^{(t)}`$. So a linear claim on bits is a sum of 128 terms $Q_t$, each linear in the conjugates $\Omega^{(t)}$. Seven halvings leave only $Q_0$, which is linear in the elements themselves.

**Lemma 2 (a false claim stays false).** Fix a table, and let $\text{err}$ be $v$ plus its true value on that table. If $\text{err}\ne 0$ before one of these rounds, then $\text{err}\ne 0$ after it, outside a set of challenges of the marked density.

*Proof.* As in Lemma 4 of [the flat wallet proof](flat-wallet-proof.md), write $\delta$ for a sent value plus the true one, and $\text{err}'$ for the new error. For $\mathsf{E}$, the polynomial $\text{err}'(X)=\text{err}+\sum(X^j+\tau)\delta_j$ has degree at most $e$, and it is nonzero because $`(1+\tau)\,\text{err}'(0)+\tau\,\text{err}'(1)=\text{err}`$. For $\mathsf{H}$, $`x\,\text{err}'=\delta_0+x\,\text{err}+x^2\delta_2`$ has at most two roots. For $\mathsf{S}$, $\text{err}'=\text{err}+\delta^{(h)}+b\delta$ has one root if $\delta\ne 0$, and none otherwise. ∎

### 3.3 The opening

A proof has two parts. Its *front* reduces the relation to one linear claim on the table, and its *opening* commits to the table and proves that claim. Our opening is that of [the flat wallet proof](flat-wallet-proof.md), Sections 3.2, 4.1 and 4.3, with the same bases and without the masks that hide a wallet's witness. We specify it up to the order of positions and bytes.

**The table.** A *table* has *symbols* $`\Omega_{icj}\in K`$, for $`i<w`$, $`c<\kappa`$ and $`j<J`$. Each symbol holds two *slots*, which are 64-bit words, read as elements of $L$. Row $i$ is the polynomial

```math
f_i=\sum_cX_c\,f_{ic}(\sigma)\in F[X]_{<k},
```

where $X_c$ and $\sigma$ are fixed polynomials of degrees $c$ and $\kappa$. This splits a long row into $\kappa$ short components $`f_{ic}`$, so that a linear claim can be stated by one short polynomial.

Take $k=4\kappa J+1$. Let $M\in F[Y]$ be the minimal polynomial of a generator of $K$ over $F$, evaluated at a fixed polynomial of degree $J$. It has degree $4J$, its roots have degree at least 4, and $F[Y]/M$ is an algebra over $K$. The symbols $`\Omega_{icj}`$ are the coordinates of $`f_{ic}`$ in a fixed $K$-basis of that space. The component $c=0$ has one further coefficient, its *tail*. A fraction of norm at most 3 also gives a table, because its components have a denominator of degree at most 3, which is a unit modulo $M$. Finally, there is a $K$-linear form $\lambda_0$ on $F[Y]/M$ such that any weights $B$ on the symbols lift to polynomials $`\hat{B}_{ic}`$ of degree below $4J$, with $`\lambda_0(\sum\hat{B}_{ic}f_{ic})=\langle B,\Omega\rangle`$.

The exponent of row $i$ in the samples is $\lfloor i/4\rfloor$, and the four rows with a common exponent have independent $\beta_i$.

The *second table* has the same form without the tail. Its letters are primed, and it has $\eta=s_0=2$. Its rows come in two parts. Part A holds the answers $y$, and its rows have $w_A$ exponents. Part B holds the test's polynomial, in a form $\hat{z}$ defined below. The first table and the two parts have a tree each, made of a few Merkle trees side by side.

**The protocol.**

1. *Commit.* P sends the roots of the first tree, and V draws $\ell$ samples. P commits to its answers $y$ in tree A. V draws $\ell_A$ samples on that tree, and P sends their answers $y^A$.
2. *Reduce.* The front reduces the relation to a claim $\langle B,\Omega\rangle=v$, with public weights $B$.
3. *Fold.* P sends $`h=\sum\hat{B}_{ic}f_{ic}`$, of degree below $8J$. V checks that $\lambda_0(h)=v$, and draws $\zeta\in K\setminus L$ and $\gamma$. P commits to $\hat{z}$ in tree B. V draws $\ell_B$ samples on the whole second table, and P answers them. V draws $q$ positions $x_s$ of $H$ bits each, and requires $`x_s<n`$, where $n\le 2^H$.
4. *Open.* P opens those $q$ columns. V computes their quotients, less the terms in $y$, and absorbs them into the transcript. It draws $\rho$, which joins the $q$ tests of agreement and a *residue claim* into one linear claim on the second table. That claim is opened by two rounds $\mathsf{S}$, a fold, two test polynomials in the clear and $q'$ positions.

It remains to define $\hat{z}$ and the residue claim, which check $h$ at the random point $\zeta$. Work in the ring $K[X]/(\sigma+\zeta)$, and let $`X_c^{*}`$ be the basis dual to $X_c$ under the top coefficient. Put $`\psi_i=\sum_c\hat{B}_{ic}(\zeta)X_c^{*}`$. For an honest prover, the top coefficient of $\sum f_i\psi_i$ is then $h(\zeta)$.

Sending all of this value would cost about $\kappa$ elements. P instead takes the final claim to be $(\psi,0)$, whose quotient has poles, and clears them by the minimal polynomial $`m_{\zeta}`$ of $\zeta$. So $\hat{z}$ is $`m_{\zeta}(\sigma)`$ times $\gamma$ of the two quotients, and has degree below $k^{+}-1$, where $k^{+}=k+4\kappa$. The unsent value survives as its residue in the ring. On that ring $\gamma$ is given by an element, which V requires to be a unit. The residue claim says that the residue, divided by this unit, has a certain public multiple of $h(\zeta)$ as its top coefficient.

**Theorem 3 (the opening).** Let the front read no column. Suppose that for every fixed table outside the relation, each prefix has a set of bad challenges, and the front ends in a false claim unless one of its challenges is bad. Fix a number $U$ of misses, and let $t_0\ge U+4$, $`t'_0\ge 3`$ and $n'\ge 3$. Then the protocol is round-by-round knowledge sound with the errors below. Outside the bad sets, $y^A$ pins the table. In an accepted run that table is read from a fraction, the *accepted fraction*, which has norm at most 3 at the dimension $k$ and misses at most $U$ points of each agreeing set.

| Challenge | Error before grinding | Bits ground |
| --- | --- | --- |
| The $\ell$ samples | $`\vert K\vert\,\varepsilon_1(k^{+})+\big(\vert K\vert\sum_{s\le 3,u\le U}\Lambda(k^{+})\big)^2\big((k^{+}+4\kappa+4+w')/\vert K\vert\big)^{\ell}`$ | none |
| The $\ell_A$ samples | $`\big(\sum_{s+u\le 2}\Lambda'\big)^2\big((d'+3+w_A)/\vert K\vert\big)^{\ell_A}`$ | none |
| Those of the front | the front's own | as marked |
| $(\zeta,\gamma)$ | $`(8J+4\kappa+5)/\vert K\vert+\varepsilon_2(k^{+})+\mathsf{w}_0(U+1)+\mathsf{e}Q^{-4}+4\ell/\vert K\vert^2`$ | $g$ |
| The $\ell_B$ samples | $`\varepsilon'_1`$ | none |
| The $q$ positions | $((a-1)/2^H)^q$ | $g_q$ |
| $\rho$, two rounds $\mathsf{S}$, the second fold | $\langle q\rangle$, $\langle 1\rangle$, $\langle 1\rangle$, $\langle 8J'+1\rangle$ | as marked |
| The second $\gamma$ | $`\varepsilon'_2+\mathsf{w}'_0(3)`$ | $g'$ |
| The $q'$ positions | $((a'-1)/2^{H'})^{q'}$ | $`g'_q`$ |

Here the first table has $\eta=1$, $s_0=3$ and $w'=\lceil w/4\rceil$, and an argument $k^{+}$ means that a quantity of Section 3.1 is taken at that dimension.

*Proof.* With masks, this is Corollary 3 and Theorems 9 to 11 of [the flat wallet proof](flat-wallet-proof.md), together with their proofs. That page takes $U=10$, and its proof works for any $U$. The errors of A's samples and of the second $\gamma$ come from its Lemma (second table). The next lemma removes the masks. ∎

**Lemma 4 (no mask).** The soundness proofs of the flat wallet proof remain valid without its salts, pads, mask rows and helper messages, and with only one tail in each row.

*Proof.* Our verifier is that page's verifier after a public map on strings, which fills in masks, pads and known symbols, and bad sets pull back along such a map. Deleting a mask row amounts to extending each column by 0. The remaining rows are renumbered, which Theorem 1 allows, and the fold's degree bound is unchanged. That page's conditions that relate $k$, $J$, $\kappa$ and $\ell$ to $q$, and its prover's tests on challenges, serve only hiding. Its helper messages prove values that our V computes for itself. V still checks the hash states that P sends, and still refuses a zero challenge in $\mathsf{H}$, a sample or $\zeta$ in $L$, a non-unit in $\gamma$, and a position $x_s\ge n$. ∎

The helper messages may also stay, with rounds marked $\langle 6\rangle$ as in Theorem 7 of that page. Our code and the Lean proofs keep them in the transcript. They cost no bytes, since the decoder fills them in.

## 4. One committed layer

### The constraints of a call

A BLAKE3 compression makes 336 additions, counting a sum of three words as two. Each has 31 carries $`\mathsf{k}_1,\ldots,\mathsf{k}_{31}`$, so there are 10,416 carries, and they fill 163 words of 64 bits. A *call* consists of these words, a counter, flags $\mathsf{F}$, a message and a key $`\mathsf{K}_{0..3}`$. It also has five words $\mathsf{X},\mathsf{Y},\mathsf{c},\mathsf{c}',\mathsf{a}$, which give the circuit one 64-bit addition and one AND for its own use. In all a call has at most 256 words.

The state starts from the key, the IV times bit 56 of $\mathsf{F}$, the counter, and bytes 0 and 4 of $\mathsf{F}$. An addition of $p$ and $p'$ is computed as $p+p'+\mathsf{k}$, where from now on $+$ is XOR. So every bit of the state, through to the last state $`v_{0..7}`$, is an XOR of bits of the call's words.

All calls share one list of expressions $AB+C$. It has positions $64j+z$ for $`j<192`$ and $`z<64`$, in three parts of 4,096, and holds the following.

- The 10,416 *adder constraints* $`(p_i+\mathsf{k}_i)(p'_i+\mathsf{k}_i)+\mathsf{k}_i+\mathsf{k}_{i+1}`$ must vanish, for $`i<31`$ and with $`\mathsf{k}_0=0`$.
- The *check constraints* on the five extra words must vanish. They are $`(\mathsf{X}+\mathsf{c})_z(\mathsf{Y}+\mathsf{c})_z+\mathsf{c}_z+\mathsf{c}_{z+1}`$ with $`\mathsf{c}_{64}=\mathsf{c}'_0`$; then $`\mathsf{c}_0+\mathsf{c}'_1`$ and $`\mathsf{c}'_z`$ for $z>1$; and $`\mathsf{X}_z\mathsf{Y}_z+\mathsf{a}_z`$.
- The 512 *output bits* are those of $`o_w=v_w+v_{4+w}`$ and $`o_{4+w}=\mathsf{F}_{63}(\mathsf{K}_w+v_{4+w})`$, for $`w<4`$.
- Up to 64 positions hold the products in the glue constraints, which come next. An output bit or a product takes its weight from the glue constraint that reads it.

**Lemma 5 (carries; Protocol 5.3 of Diamond and Posen).** The adder constraints hold if and only if every carry is correct. In that case, if bit 56 of $\mathsf{F}$ is 1, then $v$ is BLAKE3's last state on the call's inputs.

*Proof.* On bits, $(p+\mathsf{k})(p'+\mathsf{k})+\mathsf{k}$ is the majority of $p$, $p'$ and $\mathsf{k}$, which is the next carry. Induct over the additions, and within each over the bits. ∎

### Layouts

A *layout* turns a circuit into calls $`I<2^N`$ on one table. It gives the slots distinct places in the table, and specifies four things.

- Each word $W(I,u)$ of call $I$ is a constant plus an XOR of slots and of bits of slots times constants. In particular, carry words may be constants, or be shared between calls.
- Each call has sixteen *glue constraints*, which do the circuit's arithmetic in the 192-bit field $L[\Upsilon]/\mathsf{m}$, where $\mathsf{m}=\Upsilon^3+\Upsilon+1$. Four are sums of eight products, four are single products, five are linear, and three read the call's outputs, in the form $ab+c+\sum\Upsilon^{t\bmod 3}o_t(I)$. Their operands are $L$-affine forms in slots and bits.
- Those of the outputs $o_1,o_2,o_3$ that the circuit does not use carry a public factor 0 in their glue constraint.
- Four more forms must equal the words of $\mathsf{h}$.

The relation $\mathsf{Rel}(\mathsf{h})$ holds the slot values that satisfy all the constraints and these four equations. The non-interactive proof hashes the list $AB+C$ together with the layout.

The *layout checker*, given in Appendix B of [the flat wallet proof](flat-wallet-proof.md), compares a layout with its circuit, using hints that say where each word of the circuit went.

**Lemma 6 (the layout implies the circuit).** Take that checker with $M_6+3$ in place of $M_6$ in its test (C1), since our public words include the rank 3. Suppose that it passes on the block circuit, any hints, and a layout that uses none of that page's selectors, uncommitted gates or spare words. Then every table in $\mathsf{Rel}(\mathsf{h})$ gives words $z$ with $\mathsf{Sat}(\mathsf{h};z)$.

*Proof.* This is Lemma 6 of that page. Its proof reads the public words only through the tests (C0a) and (C1), and asks nothing of the carry words but Lemma 5. With no selectors in the layout, every block that makes a call passes by (C4b) to (C4d). ∎

[Our program](../../code/short-proofs/commit-first-block-proof/tools/layout_check.py) for this check compares glue constraints by 64-bit fingerprints, and we have matched it to the checker only by inspection.

**Lemma 7 (commit first).** Let $\mathsf{F}$ be a constant in each call, as it is in our layout. Then every constraint has degree at most 2 in the bits of the slots. On a table in $\mathsf{Rel}$, each wire of each call is an $`\mathbb{F}_2`$-affine form in those bits.

*Proof.* The words of a call, carries included, are affine in the bits, and its wires are XORs of their bits. A constraint is a sum of products of two affine forms, plus an affine form. ∎

As in the seal, the products in a glue sum and in $`o_{4+w}`$ are not stored one by one. They are the one uncommitted level.

### The front

The front takes a random combination of all the constraints, and halves it until only a linear claim on the table is left. Below, $x(\cdot)$ and $x'(\cdot)$ are the tensor products of $(1,x)$ and of $(1,1/x)$ over the challenges of the rounds $\mathsf{H}$.

**(0) Weigh the constraints.** After $y^A$, the transcript's hash chain runs four empty steps, which put more hashing between the commitment and the challenges. V then draws $r\in K^N$, $c'$, $c''$, and eight challenges whose tensor product is $\lambda(\cdot)$. These are drawn in batches of eight, each marked $\langle 10\rangle$. The adder or check constraint at position $64j+z$ has weight $\mathsf{U}=c'\lambda(j)\varpi^z$, glue constraint $j$ has weight $c''\lambda(j)$, and call $I$ has weight $\text{eq}(r,I)$. The weighted sum $\Phi$ is a polynomial in $\Upsilon$, and the claim is that $\Phi\equiv 0\bmod\mathsf{m}$.

**(1) Remove the modulus.** P sends the quotient $\mu_0+\mu_1\Upsilon$ of $\Phi$ by $\mathsf{m}$. V draws $\theta$, marked $\langle 4\rangle$, and sets $v=\mathsf{m}(\theta)(\mu_0+\theta\mu_1)$. Glue constraints are now read at $\Upsilon=\theta$. Bit $z$ of $o_t$ takes its constraint's weight, times $\theta^{t\bmod 3}$ and the $z$-th basis element of $L$.

**(2) Remove the products.** Run $N$ rounds $`\mathsf{E}_2`$ on the bits of $I$, and then twelve rounds $\mathsf{H}$ on $\langle A,\mathsf{U}B\rangle$. Each of the three parts is now a single product. P sends the three left factors $`A_s^{*}`$, which makes the claim linear. V draws $c_0,c_1,c_2,c_4,c_5,c_6$, marked $\langle 4\rangle$ and numbered as in the flat wallet proof. To check the factors, it adds $`\sum c_sA_s^{*}`$ to $v$. To check the statement, it adds form $i$ to the claim, and $`\mathsf{h}_i`$ to $v$, with weight $c_4c_5^{i_0}c_6^{i_1}$, where $i_0,i_1$ are the bits of $i$. The weights on $A$, $B$ and $C$ are now $c_sx(\cdot)$, $`A_s^{*}x'(\cdot)\mathsf{U}`$ and $\mathsf{U}$. V pulls them back through the XORs to the bits of $W$, and pulls the glue weights back to slots and bits.

**(3) Pass from bits to symbols.** Run eight rounds $\mathsf{H}$ on the word index $u$, whose spare values carry the weights on slots and bits. This leaves one vector of weights on the bit position $z$. Substitute slots for words, and move the constants into $v$. Then run $\lceil\log_2 2\kappa J\rceil$ rounds $\mathsf{H}$ on a slot's place in its row, followed by $`\mathsf{S}_{64},\mathsf{S}_{32},\ldots,\mathsf{S}_1`$.

At our shapes the front sends 98 elements of $K$.

**Theorem 8 (soundness).** For every such layout and every $\mathsf{h}$, both fixed before the challenges of step (0), the protocol of Theorem 3 with this front is round-by-round knowledge sound for $\mathsf{Rel}(\mathsf{h})$. Its marked rounds have error at most $2^{-132}$.

*Proof.* The answers $y^A$ pin the slots, and the rounds before them do not read the layout. If the slots lie outside $\mathsf{Rel}(\mathsf{h})$, then a constraint or one of the four equations is false.

Suppose that a constraint is false. Then $\Phi\bmod\mathsf{m}$, which is multilinear in the challenges of step (0), has a nonzero coefficient, because the $\varpi^z$ are independent over $`\mathbb{F}_2`$ and the $\lambda(j)$ are distinct monomials. It has degree at most 8 in each batch of challenges. Step (1) compares two polynomials of degree at most 4, so it leaves $\text{err}\ne 0$ outside its bad set.

In step (2) the summands are $AB$, $C$, or a public factor times $C$, since the outputs $o_1,o_2,o_3$ that carry such a factor have no product. Each has degree at most 2 in each bit of $I$, so Lemma 2 applies. After the round on $`A^{*}`$ the error is

```math
\text{err}+\sum_s\delta_s(c_s+B_s)+c_4\sum_ic_5^{i_0}c_6^{i_1}\,\text{err}_i,
```

where $\delta_s$ is the error in $`A_s^{*}`$, $B_s$ is the true right factor, and $`\text{err}_i`$ is the error in equation $i$. Its monomials are distinct, so it is a nonzero polynomial if any of these errors is nonzero. This also covers a false equation.

The pull-backs transpose XORs that are the same for all $I$. They and the substitutions of step (3) are identities on bits, and Lemma 2 covers the remaining rounds. ∎

An honest prover is accepted unless V refuses one of the challenges. Lean proves this as `fc_complete`. Section 7 bounds how often it gives up on decoded transcripts, and Section 6 counts the caps of Appendix A too.

### How early is the table fixed?

Committing to every wire is a guard only to the extent that the commitment binds before the challenges are known. Here the roots alone do not single out a table. They do fix a short list, at a weaker error than the rest of the proof.

**Lemma 9 (early list).** Let $D_0=k+5$, and choose $A$ with $A^2>nD_0$. At most $\mathsf{L}=n(A-D_0)/(A^2-nD_0)$ fractions of norm at most 3 fit $A$ columns, and this list is fixed by the roots of the first tree. In an accepted run, the pinned table comes from the list unless a challenge lies in a bad set of Theorem 8, or in one more set, of density $2^{-g_q}((A+U)/2^H)^q$. Here the bad sets from $\rho$ onward apply whenever a test that they carry is false on the second table.

*Proof.* For two distinct fractions, $gp'+g'p$ is nonzero of degree at most $D_0$, so they fit at most $D_0$ common columns, and Johnson's count gives $\mathsf{L}$. The accepted fraction misses at most $U$ points of each agreeing set, and hence at most $U$ of all the agreeing points. If it fits fewer than $A$ columns, then fewer than $A+U$ points agree, and every position $x_s$ must hit one of them. ∎

Take $A$ to be 1% above $\sqrt{nD_0}$. At our three shapes [the list](../../code/short-proofs/commit-first-block-proof/tools/figures.py) then has between $2^{10}$ and $2^{11.6}$ tables, and the extra set gives 82–86 bits. A smaller $A$ gains less than one more bit. Beyond that, our bound on the list is the sum of the $\Lambda(s,u)$, which exceeds $2^{60000}$ and leaves room for whole calls to be chosen after the samples. The full 132 bits arrive with the answers.

**Lemma 9′ (pinned first).** Two challenges precede $y^A$. Their bad sets depend only on the columns and the shape, and not on the layout, on $\mathsf{h}$ or on any constraint. Outside these sets, the roots, the samples and $y^A$ pin at most one table, nine or more compressions before the first challenge that tests a constraint.

*Proof.* These are the bad sets of the first two rounds in Theorem 3. At least one compression absorbs $y^A$, and the four empty steps take eight. ∎

So step 1 of Section 3.3 is a two-round commitment, whose binding is a fact about codes. The binding is existential: we know no efficient way to find the pinned table before tree B.

The seal makes a different trade. With uniform challenges, its root fixes [a list of 223 tables](../recursion/self-verifying-proof-format.md) before any challenge, at the full 132 bits, but only its last challenges pick one of them. The commit-first proof has a weaker list at the start, and a single table before any constraint is tested. Neither guard implies the other.

## 5. The oracle and the non-interactive proof

So far the challenges have been uniform. The real proof draws them, and builds its trees, with BLAKE3, the very function that the block circuit computes. A random oracle has no circuit, so we cannot model all of BLAKE3 as one. But each compression takes a 64-bit counter, and the block circuit uses only values below 32. We give the proof's own calls enormous counters, model only these calls as ideal, and leave the rest of BLAKE3 as ordinary code.

### Tagged calls

Let $\mathrm{G}(\text{cv},\text{blk};t)$ be output block $t$ of keyed BLAKE3, under the key cv, on the 64 bytes blk. This is one compression with counter $t$, and it returns eight 64-bit words $`o_{0..7}`$. The counter serves as a tag,

```math
t=i+2^{32}j+2^{44}\,\text{kind}+2^{48}\,\text{lane}+2^{52}u+2^{54}\cdot 4.
```

Its top ten bits hold the *prefix* 4. The *kind* says what the call is for, and $i$ and $j$ say where it sits. The *lane* can keep different shapes apart, and is 0 here. In a tree, $j$ is 256 times the tree's number plus a height or a place in a chain. The fields can be read back from $t$ only if they stay in range, with $`i<2^{32}`$, $`j<2^{12}`$, $`u<4`$, kind and lane below 16, and heights and places below 256. We require these ranges of every shape, and our four shapes keep them.

Twenty words $`x_{0..19}`$ are hashed in two compressions, $`\mathrm{G}(\mathrm{G}(x_{0..3},x_{4..11};u=0),x_{12..19};u=1)`$, where $`o_{0..3}`$ of the first is the key of the second. The calls have five uses.

- A *column* is hashed by a chain of such pairs, of kind 2. Here $j$ gives the tree and the place in the chain, and $i$ is the column's position $x$. A short last call has kind 13.
- A tree *node* is $\mathrm{G}(\text{IV},\text{left}\Vert\text{right})$, of kind 3, tagged by tree, height and index. With $n=b2^h$ columns there are $b$ binary trees side by side. Digests keep all 256 bits.
- *Step* $j$ of the transcript, of kind 1, hashes the state and the next message. It has $i=0$, except that at $u=1$ this field holds the nonce of the proof of work. It returns the new state $`o_{0..3}`$, a challenge $(o_4,o_5)$, and in $o_6$ the bits to be ground.
- Further challenges and positions are *squeezes* $\mathrm{G}(\text{state},\text{fill})$, on a fixed block of unequal words. They are tagged by the step's number, an index, and either $u\ge 2$ or the kind 4 or 14.
- The *format digest* hashes the shape, the network, the *branch* (which identifies a network upgrade), the circuit and the expanded layout. It is a chain of calls of kinds 7, 8, 10 and 0, and the circuit files hold it as a constant.

Padding, packing and the fill are fixed by [the code](../../code/short-proofs/commit-first-block-proof/src/oracle.h).

A validator receives a block's list of payments with a string $(\text{acc},\pi)$, and makes three checks.

1. It checks the string's exact length and the ledger's rules, and computes the list's root.
2. It decides acc, and computes the statement $\mathsf{h}=H(\text{id},3,\text{key},\text{root},\text{acc})$ with the cycle's keyed header hash $H$.
3. It decodes $\pi$ into a full transcript, and runs V on $\mathsf{h}$. The first steps absorb the format digest, $\mathsf{h}$ and the roots of the first tree.

### The model

In a BLAKE3 compression, the message block selects a permutation of a 512-bit state, and we call this family of permutations the *cipher*. A *slice* is a sparse set of the cipher's inputs, picked out by a tag. Ours holds the inputs of $\mathrm{G}$ with prefix 4, apart from the format digest's four kinds. We model the cipher on the slice as a random function, which can also be queried backward, by look-up. Off the slice it may be any fixed code.

This model is an assumption of ours. Our calls use data and states as keys, carry tags in the counter and are read to 64 bytes, and we assume that [such keyed calls](../systems/hash-modes.md) act as random. We need two more hypotheses.

**The rotation assumption.** The prefix, the length, the flags and four IV words fix 202 bits of the state, so the slice has density at most $2^{-202}$. But BLAKE has a symmetry, which Appendix A of [the one-proof design](../systems/one-proof-design.md) explains with its sources. When all the words of a block are equal, as they are in our empty steps, the permutation commutes with rotating the four columns of the state. A rotated input is no BLAKE3 call, since its IV words are out of place, yet a query on it gives the same information. We assume that it is enough to count the four rotations as one point, which raises the density to $\nu=2^{-200}$.

**The separation hypothesis.** No circuit and no other ledger code makes a call in the slice.

For circuits, [a mechanical check](../../code/short-proofs/commit-first-block-proof/tools/counter_census.out) tests this. All 16 registered circuits of the 81 kB variant pass, once we clear the idle calls that no constraint reads. The decoder gives those calls the flags 0, which puts them off the slice. In $\mathsf{c}$, 794 calls have the same length and flags as ours, so the counter alone keeps them apart.

For code outside the circuits the prefix is reserved only by convention, which any proof made on a signing device must keep too. In [a run of our test chain](../../code/short-proofs/commit-first-block-proof/tools/counter_scan.out), with its wallets, signers, provers and validators, no call uses it. That chain does not encrypt memos and has only a stand-in for the transparent pool, so for their code the hypothesis is untested. Provers for some of our other designs do use the prefix, and could not share a ledger with this proof. We count the wallets' retrieval code and the devices' assembly code as part of the adversary, who may query anything. That costs nothing for supply integrity, where every wallet may be malicious anyway, and it is why the theorem serves that goal alone.

### Extraction

We compare the real ledger with an ideal game $\mathcal{U}$, in which the third check ignores $\pi$ and asks for a witness. Whoever submits a block must hand in words $z$ with $\mathsf{Sat}(\mathsf{h};z)$. When an honest party makes a proof in $\mathcal{U}$, the adversary sees $z$ and may abort the attempt, so the comparison says nothing about privacy or liveness.

**Theorem 10 (extraction with an ideal slice).** Model the slice as ideal, and take the rotation assumption and the separation hypothesis. Suppose also the following.

- The circuit files come from a finite set, fixed independently of the slice, with one verifier for each format digest.
- Each choice of files has at most $2^{30}$ columns, keeps every field of every tag in its range, passes the checker of Lemma 6, and has error at most $2^{-132}$ in every round, after grinding.
- The honest prover tests $z$ and runs V on its own proof, and the honest parties query the slice only to make and check proofs.

Then there is a straight-line simulator $\mathcal{S}$ for $\mathcal{U}$, which runs the adversary once and hands in some $z$ whenever a proof is accepted. If all parties, honest provers and verifiers included, make at most $C$ classical queries of one compression each, then the probability that some $z$ of that run fails $\mathsf{Sat}$ is at most

```math
C2^{-132}(1+2^{-18})+C^22^{-257}+C\nu+2^{-128}.
```

Moreover, let an event on the honest parties' view have probability $\eta$ on the ledger with the ideal slice. Then with probability at least $\eta$ less this bound, the event holds in the run of $\mathcal{S}$ and no $z$ fails.

The bound reaches 1/2 at about $2^{127.9}$ queries, mostly through the collision term. At the short shape, the costliest of the three, an honest prover makes [about $2^{29.5}$](../../code/short-proofs/commit-first-block-proof/tools/figures.out) per proof, in its trees and its searches for positions. The format digest does not cover V's code, so nothing enforces one verifier per digest, and $m$ verifiers for one digest multiply the first term by $m$.

The idea is to read the witness off the log of queries. A query's tag gives it a *class*, which is its place in a proof: this node of this tree, or that step. Its input *names* digests of lower classes, as a node names its two children. Following names back through the log from a step, which we call a *walk*, recovers the transcript and the committed columns. A *clash* is a new output that equals an earlier digest or name of its class. Without clashes, everything behind a step is fixed before the step's challenge is drawn.

[The analysis of a short tower of proofs](../recursion/short-proof-tower.md) does this in general. Its Theorem 1 replaces a round-by-round knowledge-sound proof by a request for its witness, provided that the table can be decoded without querying the slice. Its Lemma 4(a) bounds the clashes and bad challenges. Its Lemma Q shows that squeezed challenges are as good as uniform ones, up to the factor $1+2^{-18}$ and the term $2^{-128}$, if each bad set can be described in fewer than $2^{86}$ bits.

*Proof of Theorem 10.* Follow the proof of the tower's Theorem 1, with statement $\mathsf{h}$ and witness $z$, counting the validator's first two checks as part of the game. Given cv, the output of $\mathrm{G}$ is a bijection of the cipher's output. A backward query lands in the slice with probability at most its density, which the rotation assumption counts as $\nu$. The simulator samples the whole slice as it is queried, squeezes included, so its run departs from the ledger's only when a backward query lands on a point not yet queried. This costs $C\nu$ once, since $\nu$ counts the squeezes too, and the other terms bound a failure within that run.

The class of a query is $(\text{lane},\text{kind},j,i,u)$, except that for a step it is $(\text{lane},1,j,u)$ with $`u<2`$, whatever the nonce. In a pair of compressions, the query with $u=1$ names the one with $u=0$ by its cv. Squeezes have no class, and neither have queries of no such form. What a query names must be read from the query alone, whatever the shape. A step's message has four places for a digest. Each list of roots starts a fresh step, except that the first comes right after $\mathsf{h}$, so the place of root $i$ of a given tree depends only on $i\bmod 4$. We let every step name, in that place, the nodes of index $i$ of that tree at all heights. Other last blocks of columns fall in other classes. Ranking columns below nodes, nodes below steps, and each kind by its height or number, we get the rules (T1) and (T2) of the tower's layouts: an earlier query gives each class at most one value to clash with. Its Lemma 4(a) uses only these two rules, through the fact (F) there. The third rule, (T3), bounds the cost of measuring walks in superposition, and plays no part for classical queries. Once a walk has reached the format digest, the extractor knows the shape and follows only the names that V follows.

Without clashes, the walk from a step is fixed when the step is made. It ends at step 0, whose cv names nothing. If that cv is the format digest of some circuit files, it selects the bad set, and the challenge is fresh. A bad set is described by the files, $\mathsf{h}$ and a prefix. The tags allow $2^{12}$ steps, and 256 pairs of compressions for each of $2^{30}$ columns in a tree, so this takes far fewer than $2^{86}$ bits. Different states and indices give different squeezes, so Lemma Q, in Appendix A there, covers them, for each value of the step's own challenge. The decoder's queries count in $C$. Finally, on an accepted proof with no bad challenge, Theorem 8 extracts a table and Lemma 6 turns it into $z$. By the separation hypothesis, neither queries the slice. ∎

The simulator keeps a log of at most $C$ queries, indexed for look-ups and walks. For each accepted proof it extracts the second table, tests agreement at up to $n$ columns of the first, and solves a linear system in $a-k^{+}+1$ unknowns. At our three shapes that is 6,436 to 10,380 unknowns, and [we estimate](../../code/short-proofs/commit-first-block-proof/tools/figures.out) under $2^{45}$ multiplications in $F$ per proof, by direct methods.

Applying Theorem 10 to the real BLAKE3 is one use of the random-oracle heuristic. It is of the kind that assumes the most, since the circuit contains the code of the same compression function. Section 3.5 of [the page on terminals](recursive-backend-block-proof.md) compares the kinds.

### The four-layer proof

The four-layer proof keeps the statement, the validator's first two checks and the game $\mathcal{U}$. Its $\pi$ is the one-tree proof in Section 4.1 of [the flat wallet proof](flat-wallet-proof.md), on a layout of $\mathsf{c}$ with public words $\mathsf{h}$. It uses the gates, bits, dropped outputs and uniform positions of Section 4.2 there. It has no mask, salt or key: $k=4\kappa J+1$, P sets the one tail to zero, and the decoder fills in zeros for the pads and mask rows.

Every fourth carry is committed, and four quadratic layers recompute the rest. That shrinks the table from 351,448 slots to [108,056](../../code/short-proofs/commit-first-block-proof/block/run.out). In exchange, a gate in layer $`l<4`$ has degree up to $2^{l+1}$ in the committed bits, and Lemma 7 does not apply.

The oracle is SHAKE128 on one block, under a tag of its own, with the classes of that page's Proposition 15. These inputs form a slice of Keccak-f of density at most $\nu_0=2^{-264}$. The separation hypothesis now asks that no registered circuit compute Keccak-f, and that other code use other tags or padding, which is again a convention. The check and the run above look only at BLAKE3 counters, so this form of the hypothesis is untested. The recursion does prove twelve-round Keccak, the permutation of [TurboSHAKE](https://eprint.iacr.org/2023/342) (Bertoni et al.). A longer sponge call on chosen data can pass through the slice, so this result too serves only supply integrity. Our two shapes use the same tag, so a chain allows only one of them.

**Proposition (four-layer proof).** Model this slice as ideal, and take the separation hypothesis for it. Take the three conditions of Theorem 10, with a single shape, and with the checker in Appendix B of the flat wallet proof, reading $M_6+3$ for $M_6$ in its test (C1). Honest parties may also query the slice to compute format digests. Then the conclusion of Theorem 10 holds for the four-layer proof, with $\nu_0$ in place of $\nu$, where $C$ counts the forward queries on the slice and all backward queries to Keccak-f.

*Proof.* Theorems 7 and 9 of the flat wallet proof, with our Lemma 4, give round-by-round knowledge soundness at $\mathsf{h}$ for the relation of its Section 4.2. Here V still refuses challenges $`r_b\in\{0,1\}`$. That page's checker, and the proof of its Lemma 6 in Appendix B, treat gates, bits and dropped outputs, and so apply to this relation. As we saw in proving our Lemma 6, the checker stays sound with the changed test, so it gives $z$ with $\mathsf{Sat}(\mathsf{h};z)$. The constraints call only BLAKE3, and neither the extractor nor this decoding calls Keccak.

The format digest is now a chain on the slice, under a tag of its own, which is computed first and counted in $C$. With a single shape and a single digest for each choice of files, barring a collision that the term $C^22^{-257}$ covers, the first step holds it as data. The first steps absorb it, $\mathsf{h}$ and the roots before any challenge. With no salt, every name is read off one query, at places that its class and the shape fix, so an earlier query gives each class at most one value. The decoder's queries count in $C$, and Lemma Q covers the squeezes, since a bad set is described by fewer than $2^{86}$ bits. As in Theorem 10, a witness then fails only after a clash or a bad challenge, which the tower's Lemma 4(a) bounds. ∎

## 6. What the block proof rests on

### From an assignment to the payments below it

[The recursive design](../systems/recursive-design-specification.md) assumes that an extractor can unfold any accepted proof of the cycle into a finite acyclic graph of satisfying assignments. Section 7 of [the cycle's proof system](../recursion/self-verifying-proof-format.md) states this assumption, which comes with no numerical bound. Theorem 10 gives us a satisfying assignment $z$, where the assumption wants an accepted proof. Two routes bridge this gap. On either, the assumption must cover machines that run $\mathcal{S}$, whose cost Section 5 estimates.

**Route 1: make a seal.** Run the seal's prover on $z$, and hand the seal to the extractor. The catch is that $z$ comes from the adversary, who might choose it so that the seal's verifier keeps refusing the challenges. [The page on the seal's completeness](seal-completeness.md) shows that $z$ extends to a table $W(u)$ for every value of four free words $u$ (Lemma W), and that the seal's prover succeeds on it unless its challenges are unlucky (Lemma CS). So we need the heuristic **(Cb)** of that page: except with probability $\epsilon_b$, the real challenges are unlucky for at most half of all $u$.

Take the hypotheses of Theorem 10, grant one use of the random-oracle heuristic for the event below, and assume also that page's (t1), (t2), (t4) and (t5), with this proof in place of the terminal: the seal's code follows its protocol, both proofs treat the same circuit, header and rules, and the circuit passes the check of Lemma W. Suppose that a feasible classical attacker, who plays all wallets and devices, causes a public event, in that page's sense, with probability $\eta$ within $n_s$ accepted blocks, on a chain that it names and that spans no upgrade. The heuristic step returns an attacker against the ideal slice, and $\mathcal{S}$ turns it into a machine that samples the slice for itself and hands in $z$ at each acceptance. The validator's second check has decided acc. Let $\mathcal{M}$ run this machine and, at each acceptance, run the seal's prover on up to 128 independent uniform $u$. Nothing else reads these runs. So the event holds, and $\mathcal{M}$ outputs an accepted seal for each block, with probability at least $\eta-n_s(\epsilon_b+2^{-128})$ less the bound of Theorem 10. The design's assumption is then applied to $\mathcal{M}$.

**Route 2: go down one level.** The assignment already contains a proof, the *child* that $\mathsf{c}$ verifies. Assume **(F)**, that the circuit is correct: its constraints express the verifier and the fold. Then Lemma 3 of [the cycle's proof system](../recursion/self-verifying-proof-format.md) turns $z$ and a decided accumulator into one of three things:

- a collision of $H$;
- a child that the cycle's verifier accepts, with true hints and a true accumulator (that page's $\mathrm{Check}^{\circ}$, which is the check on mergeable proofs without its test of the rank);
- a *bad fold*, that is, explicit messages that fold a false claim into a true one.

On this route the assumption must cover every object that passes $\mathrm{Check}^{\circ}$. The heuristic **(FF)** says that nobody finds a bad fold. It is Fiat–Shamir for the fold, which the cycle needs in any case. With BLAKE3 ideal and one child, that page's Theorem 2 and the proof of its Theorem 3(b) bound the probability by about $C2^{-191}$ plus collisions. That bound does not reach the fold inside $z$, whose hash the circuit computes.

### An idealized twin

A circuit that computes its own challenge hash leaves the random-oracle model, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument in that model handles all circuits that query the oracle. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) offer a way to reason about such recursion anyway (their Section 2.3). Give up succinctness: list every hash call of the circuit in a public *record* $R$, and let the verifier check the list against the oracle. We call the resulting scheme a *twin*. It can be analyzed with a random oracle, and one may conjecture that attacks on the real recursion do no better than attacks on its twin.

Our cycle folds its claims, so it lies outside their setting. [The page on twins](../recursion/proof-cycle-twins.md) adapts their recipe in five ways, (T1) to (T5). The *adapted conjecture*, that the real cycle is as sound as these twins, is therefore an informal heuristic of our own. For the twins themselves, that page proves extraction at any depth, with an error $\kappa(Q)$ against $Q$ classical queries to the twin's oracle $O$. It assumes bounds on the round errors and a layout of the hash calls, (R1) to (R3), and correct twin circuits, (F\*). A commit-first proof can close such a twin.

In that page's terms, a *gate* is a run of calls that evaluates one hash. The twin $\mathsf{c}^{*}$ of the block circuit reads the outputs of its gates from spare words, and requires the inputs and outputs of all gates to equal the record $R$. We need a layout for $\mathsf{c}^{*}$ that fits the real shapes. The carries supply the room: once a gate's hash is cut out, its carry words are free, and on an idle call Lemma 5 forces them to be zero.

**The twin layout.** In a hashed twin the child carries the digest of its own record and a third hint $v_0$, which is among the parent's gate words. So here and in Proposition 11, $\mathsf{c}$ runs that page's verifier for such a child. Start from a layout of $\mathsf{c}$ with constant flags. For each call $I$ in a gate, V computes from $R$ the counter, message and key words $\mathrm{in}(I,u)$ and eight outputs $`\mathrm{out}_t(I)`$. For an inner call, V runs BLAKE3's compression function as code, under the call's constant flags, to get the outputs $o_t$ as Section 4 defines them. The first four are the key of the next call in the chunk or, at the end of a chunk and at an inner parent call, half the message of the parent call above. All other counters, messages and keys come from the point that the gate evaluates. The outputs of a gate's last call are read from $R$, except that $`\mathrm{out}_{4+w}`$ is 0 where $`\mathsf{F}_{63}=0`$. At least 147 of a call's 163 carry words hold 64 carries each, since only 16 of their bits are unused. Change the layout of call $I$ in three places.

1. Its counter, flags, message and key become the constant 0.
2. Thirteen full carry words become $W(I,u)+\mathrm{in}(I,u)$, for the counter, message and key words $W(I,u)$ of the old layout. In one such call, three more become the layout's forms for the words of $v_0$ plus their values in $R$. The other carry words become 0.
3. Each glue constraint that reads an output $o_t(I)$, with factor 1, gains the constant $`\Upsilon^{t\bmod 3}\mathrm{out}_t(I)`$.

The result, $\mathsf{Lay}(R)$, has the same calls, slots and glue constraints as the old layout, and $R$ enters only its constants. The *twin closing proof* is the commit-first proof for $\mathsf{Lay}(R)$, with its calls $\mathrm{G}$ answered by $O$ and the format digest a fixed string. One more step, anywhere before step (0) of the front, absorbs the record's digest $\lambda$.

**Proposition 11 (closing a twin).** Take the hypotheses of Theorem 1 of the page on twins, for a hashed twin. Let a layout with constant flags pass the checker and meet the other hypotheses of Lemma 6 on $\mathsf{c}$, with the twin's constants in its public words, and let its shape have error at most $2^{-132}$ in every round. Then every accepted twin proof that ends in the twin closing proof unfolds, except with probability

```math
\kappa(Q)+Q2^{-132}+Q^22^{-257}.
```

Here $Q$ counts the queries of the closing proof's provers and verifiers too.

*Proof.* We check the three properties in Corollary 2 of [the supplement on twins](../recursion/proof-cycle-twins-census.md).

*Tags and names.* A call $\mathrm{G}(\text{cv},\text{blk};t)$ is the point of $O$ with key cv, message blk and output block $t$. The top ten bits of $t$ hold 4. The cycle's own hashes have output blocks below 1,024, and those of [the history formats](recursive-inner-proofs.md) hold 12 in these bits, so no gate and no other class uses our tags. Take the classes in the proof of Theorem 10, with fewer names. There the shape could vary. Here it is fixed in advance, so we let a step name only the roots of the trees and $\lambda$, at places that the shape fixes, and at most one of each class. A node holds one digest from each of two lower classes, and a later call in a column's chain or in a step holds the digest before it as its key. So every class but the last step's has one parent class and one place in it. The format digest and $\mathsf{h}$ precede all challenges, and the format has no mask on column indices. This is the first property, and the squeezes of Section 5 have the form that the second asks for.

*Rounds.* The words of $\mathsf{Lay}(R)$ are still constants plus XORs of slots and bits, and its glue constraints keep their forms, so it is a layout in the sense of Section 4. It is fixed once the step that names $\lambda$ has been made, since the record that matches this name is older. By Lemma 9′ the bad sets of the earlier rounds do not read it. Theorem 8 holds for every layout that is fixed before step (0). With the hypothesis on the shape, each round has error at most $2^{-132}$, and an accepted transcript with no bad challenge gives a table in $\mathsf{Rel}(\mathsf{h})$ for $\mathsf{Lay}(R)$. The extractor reads the committed columns and the messages that precede the last positions.

*From the table to the twin circuit.* Take a call $I$ in a gate. All its inputs are 0, so by Lemma 5 all its carries are 0, and so are its outputs. Hence $W(I,u)=\mathrm{in}(I,u)$ for the thirteen words, the table's $v_0$ is the one that $R$ lists, and the glue constraints of the old layout hold with $`\mathrm{out}_t(I)`$ in place of $o_t(I)$. Now follow the proof of Lemma 6. It uses a call's carries only to learn that the values read as its outputs are the true ones. For calls outside the gates that still holds, and for the inner calls of a gate it holds by the choice of out, since the checker makes the constant flags those of $\mathsf{c}$. For the last call of a gate, give the values $`\mathrm{out}_t(I)`$ to the spare words that $\mathsf{c}^{*}$ reads in place of the outputs. The twin circuit keeps the blocks of its gates, so fill in each of them from its inputs and flags. The inner ones then output the values out, and nothing reads the last one. All constraints of $\mathsf{c}^{*}$ then hold, and its gate words are those of $R$. This is the third property, with $`\epsilon_{\mathrm{c}}=2^{-132}`$. ∎

The published recipe absorbs the record first, and the proposition covers that order. It needs no separation hypothesis, since the calls that remain in $\mathsf{c}^{*}$ are code and do not query $O$. The proof never uses Lemma 7, and would accept any argument with round-by-round knowledge soundness whose bad sets do not read the layout before it is fixed. So the twin cannot tell us what committing to every carry is worth.

### Counting the assumptions

How much a shorter proof adds depends on what one already assumes for the seal. The table gives three starting points, which are alternatives. In it, a *heuristic* is one use of the random-oracle heuristic.

| Starting point | Seal | Commit-first proof | Four-layer proof |
| --- | --- | --- | --- |
| The adapted conjecture | One instance of it | Another instance; no heuristic or hash added | A heuristic and a hash added |
| A heuristic for the last proof, then Route 2 | For BLAKE3 under derived keys, with no separation hypothesis | Replaced by that for Theorem 10 | Replaced by that for SHAKE128, which $\mathsf{c}$ does not compute |
| The design's extractor | That assumption | Restate it for this proof, or add a heuristic and (Cb) | Add a heuristic and (Cb) |

We know no implication between the two instances of the conjecture. In the first row, only the hash formally distinguishes the last two columns, since four layers on tagged BLAKE3 would be one more instance. Holding uncommitted layers against a proof is a matter of judgment, and a stricter rule, that everything be fixed before any challenge, would count against the commit-first proof too.

From every starting point, soundness still depends on the cycle's proof system, its fold and the decision of the accumulator. It now also depends on Theorems 1 and 3, Lemma 6, the decoder and a second verifier.

### Circuits that compute their own challenges

One might hope that a fixed circuit escapes the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), since the attacker does not choose $\mathsf{c}$. But $\mathsf{c}$ takes the registry key as part of its witness and defers the matrix values to the accumulator, so $\mathsf{Sat}$ can hold over any child circuit of the right shape. Our guard is instead Lemmas 7 and 9′: the key, the hints and the child all lie in the pinned table, with one level of products above them. We also hash $\mathsf{h}$ and the expanded layout at the start. This is in the spirit of [Fenzi](https://eprint.iacr.org/2026/1838), who extends the attack to statements generated by a program, and counters it by hashing the generated statement.

No such guard is proved to work here. The attacked protocol also fixes its committed data first, and our four empty steps enter no error bound. The countermeasure that Khovratovich, Rothblum and Soukhanov suggest asks only that the uncommitted depth stay below that of the hash, which the four-layer proof meets as well. [Arnon and Yogev](https://eprint.iacr.org/2025/329) take a different approach, and change the Fiat–Shamir transform itself.

### What published coding bounds give

Both of our tables need Theorem 1 for their 132 bits. At the Johnson radius, the rounds that draw positions [would give](../../code/short-proofs/commit-first-block-proof/tools/figures.py) 76 to 87 bits. The weaker round is the projection $\gamma$. It maps to a single row over a 32-bit field, so published bounds guarantee at most 32 bits for it, plus the 15 that are ground. That is the 47 of Section 2, a weaker guarantee for the same protocol. The cycle is in a similar position: without the polynomial-multiplier test, the unique-decoding bound of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) guarantees [31 to 43 bits](../recursion/self-verifying-proof-format.md) per round for the last levels of its proofs.

To rest on published bounds, one can [change the cycle's proof system](self-verifying-proof-coding.md): send its last row in the clear, and resize it for the Johnson radius. Seals sized that way take [66 kB](../../code/short-proofs/self-verifying-proof-coding/search.out), or 78 kB at equal modeled proving time, and mergeable proofs take 104 kB. A commit-first proof of that cycle's block circuit takes [32.6 or 30.2 kB](../../code/short-proofs/commit-first-block-proof/block/johnson.out), and brings Theorem 1 back.

### Hiding and admission

The commit-first proof has no mask, and its prover uses no randomness. The prover sets to 0 the words that no constraint reads, apart from a count of its earlier attempts. Then, whatever the hash function, the proof's bytes and its aborts are a public function of the circuit files, the list of payments and the mergeable proof being closed. So a block reveals no more than that mergeable proof does. As with the seal, privacy thus rests on the mergeable proof being [witness indistinguishable](../zero-knowledge/proof-cycle-node-hiding.md), and on the assumptions behind that. We have not proved the block proof zero knowledge. Anyone who holds the mergeable proof can recompute the block proof and recognize it, so the mergeable proof must be freshly rerandomized and kept private.

For uniform challenges, an attempt [aborts](../../code/short-proofs/commit-first-block-proof/tools/abort.out) with probability about $2^{-29}$ in the fast and middle shapes and $2^{-22.7}$ in the short one, whose 28-bit search for positions can exhaust its 32-bit nonce. An unused slot counts the attempts, so that the next one gets new challenges. A statement thus has many valid proofs. The block header binds $\pi$, and no other identifier may depend on it.

The hypotheses of Theorem 10 translate into rules for our ledger's validators. Validators fix the circuit files and the registry key, keep one shape in use for each lane, and check a proof only under a valid block header. They *admit* new circuit files, which any new circuit needs, only after testing the files themselves, the layout, the ranges of the tags, the round errors, the separation hypothesis, and the computations that decide acc and give the root. A changed verifier needs a new branch in the format digest, and a branch that also accepts seals rests on both proofs.

## 7. Open problems, tests and related work

### Open problems

The proof is no more reliable than the circuits its files describe. [A test](../../code/short-proofs/commit-first-block-proof/block/forge.out) deletes two constraints from a circuit below the block circuit and leaves the registry key unchanged. The files still load, and they accept a forged block that the genuine files reject when they decide the accumulator. Admission has to reject files like these. It does this by hashing the circuits to the registry key and by testing at random points that the tables which decide acc agree with the circuits. Neither test feeds into the format digest, and the key is only as good as the circuits that were registered. Ideally, something stronger than admission would bind the digest to the registry key.

Several other questions are open.

- Can these sizes be reached from published coding bounds alone?
- Does Theorem 10 hold for quantum attackers? Theorem 1 of [the short tower](../recursion/short-proof-tower.md) has a bound for quantum queries, but we have not shown that it applies to our layout of hash calls.
- Can the routes of Section 6 be completed into one theorem that covers both the block proof and the real recursion?
- How often does an honest prover abort with the real challenges?

### Tests

[The tests](../../code/short-proofs/commit-first-block-proof/tests/run.out) compare the oracle with the BLAKE3 specification, and attack the verifier on a small circuit and a small shape. It rejects every flipped bit and every cheating prover that they try, and most of the cheats succeed once a single check is removed. On the block circuit, [all six shapes](../../code/short-proofs/commit-first-block-proof/block/run.out) close a block of two payments and refuse every flipped bit that we try. Of the ledger's rules, that program checks only the form of the list and its root, and it runs V before it decides acc, which does not change the verdict. The tests for admission are separate programs, and only the digest of the files ties the check's program, the tables and the key together.

### Lean

[The Lean proofs](../../lean/short-proofs/commit-first-block-proof) cover Theorems 3 and 8, with Theorem 1 in a form with larger constants, and Lemma 6 for a layout checker written in Lean. They also cover Lemma 9, Lemma 9′ apart from its count of compressions, and the first half of Lemma 7. They give soundness for the block circuit with three trees (`fc_seal`) and with one (`fc1_seal`). Both take Theorem 1's conclusion at the shape's parameters as a hypothesis. The kernel proves it for the four shapes and checks that every round of the opening has error at most $2^{-132}$ after grinding (`shapes_certified`). With the grinding of the executable verifier below, the same bound holds for every round, including those of the front (`rounds_shapes`, `rounds_oneTree`). The layout is assumed to pass the checker and, for the last two, to have [the shape's dimensions](../../code/short-proofs/commit-first-block-proof/demo.out). [A compiled run](../../code/short-proofs/commit-first-block-proof/tests/lean_agreement.out) finds that it passes on the block circuit at all four shapes, so at this point we trust Lean's compiler.

Lean also treats the proof as bytes, with an executable verifier. With the circuit files fixed first and $\mathrm{G}$ a random function, extraction from the log of queries fails with probability at most $C2^{-132}+C^22^{-254}$ (`fc_step`). At the three shapes, `step_shapes` states this for an assignment of the block circuit, assuming only that the layout has the shape's dimensions and passes the checker. Counting clashes by class sharpens the bound to $C2^{-132}+C(C+5)2^{-257}$, for a conclusion that goes on to the three cases of Route 2 (`node_stepC`). As before, $C$ includes the verifier's calls. There a test on all the circuit files of the cycle takes the place of (F). An ideal cipher queried in both directions adds about $C2^{-202}$ (`node_icC`). These results are narrower than Theorem 10: the circuit's own calls stay real BLAKE3, independent of that cipher, the cipher has no rotation symmetry, and the extractor has no bound on its running time.

These bounds would also hold for a verifier that rejected every input. For decoded transcripts, on which the caps of Appendix A have no role, Lean proves that an honest prover is accepted and aborts with probability at most $2^{-52}$, $2^{-51}$ and $2^{-21}$ at the three shapes (`honest`, `hon_rows`). The decoder is covered by a test, not a theorem. In that same run, the Lean verifier accepts the bytes produced by the C++ prover at all four shapes, and the two verifiers reject the same altered proofs.

Finally, `fc_chainN` restates the recursive design's theorem on chains with this verifier in place of the seal, for a test ledger with constant issuance. It assumes that the log of real hash calls pins the table and has no bad event below it, and gives no probability for that. This amounts to assuming extraction, so what the theorem adds is the passage from the extracted tables to the ledger's rules. The theorem also takes as a hypothesis that the chain's parameters and circuit files pass a test (`mixF`), which fixes a hash constant of a test network. For the four-layer proof, Lean covers only Lemma 6, and [the compiled run](../../code/short-proofs/commit-first-block-proof/tests/lean_agreement.out) finds that both layouts of the block circuit pass its checker.

### Related work

Our front is close to [Setty's](https://eprint.iacr.org/2026/1656) BinarySpartan, which also proves one layer of quadratic constraints over a binary field. The ring-switching of [Diamond and Posen](https://eprint.iacr.org/2024/504) turns claims on bits into claims on packed field elements, the job of our rounds $\mathsf{S}$. In Ligerito, [Novakovic and Angeris](https://eprint.iacr.org/2025/1187) commit to a test's long message instead of sending it, as our second table does.

Pinning a codeword by its values outside the domain is the idea of DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Arnon, Chiesa, Fenzi and Yogev use it in [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586), as do [Szepieniec](https://eprint.iacr.org/2024/1752) and [Zhang et al.](https://eprint.iacr.org/2026/1561) Commitments that bind only to a list, as ours does at first, are studied by [Kattis, Panarin and Vlasov](https://eprint.iacr.org/2019/1400).

Finishing with a proof in another system is familiar from rollups: see [Linea's prover](https://eprint.iacr.org/2022/1633), the recursion of [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072), and the benchmarks of [Chaliasos et al.](https://eprint.iacr.org/2024/889) [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370) compress Nova's accumulator in this way, and [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) bring accumulation to hash-based commitments.

## Appendix A. Shapes

The three shapes share $N=11$ and [a table](../../code/short-proofs/commit-first-block-proof/block/run.out) of 351,448 slots, of which 311,673 hold carries. The first table has $\kappa=128$, $k=4\kappa J+1$, $U=12$, $g=15$ and $H=\lceil\log_2 n\rceil$. Its $w$ rows include four zero rows, which are hashed but not sent. The second table has $w''$ rows in A and B together, with $\kappa'=8$, $J'=4$, $k'=128$, $g'=7$ and $w_A=\lceil\ell/128\rceil$.

The number of digests sent, which are the siblings along the Merkle paths and the roots that no path reaches, depends on the positions. So that every proof has the same length, P grinds until it is at most a cap, $D_1$ for the first tree and $D_2$ for each of A and B.

| First table | Bytes | $J$ | $w$ | $n$ | $\ell$ | $a$ | $q$ | $g_q$ | $D_1$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Fast | 30,788 | 14 | 103 | $7\cdot 2^{19}$ | 1,145 | 14,116 | 14 | 17 | 234 |
| Middle | 28,760 | 14 | 103 | $7\cdot 2^{21}$ | 1,490 | 16,374 | 11 | 22 | 214 |
| Short | 28,084 | 13 | 110 | $6\cdot 2^{22}$ | 1,525 | 17,548 | 10 | 23 | 205 |

| Second table | $w''$ | $n'$ | $\ell_A$ | $\ell_B$ | $a'$ | $q'$ | $`g'_q`$ | $D_2$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Fast | 96 | $5\cdot 2^{18}$ | 31 | 32 | 175 | 9 | 10 | 136 |
| Middle | 107 | $6\cdot 2^{19}$ | 34 | 34 | 181 | 8 | 16 | 132 |
| Short | 104 | $5\cdot 2^{19}$ | 33 | 34 | 181 | 8 | 16 | 130 |

The length of [the full string](../../code/short-proofs/commit-first-block-proof/tools/figures.py), in bytes, is

```math
1396+16(\ell_A+\ell_B+107)+4(8J+8J'+2k'-12)+4q(w-4)+32D_1+q'(4w''-8)+64D_2.
```

The 1,396 bytes hold acc, two hash states and the nonces. The 107 elements of $K$ are the front's 98, two from the rounds $\mathsf{S}$ and seven from the second fold. The $-12$ and $-8$ stand for symbols that V solves for. In the middle shape, Merkle paths take 15.3 of the 28.8 kB, and the opened columns 7.7.

Meeting the caps and avoiding refused positions adds to P's work. Its two searches for positions cost 25.4 and 26.0 bits in the middle shape, where V requires 22 and 16 zero bits, and 28.0 and 27.9 in the short one. Proving times therefore have geometric tails.

The last table gives each unmarked round's error in bits, for uniform challenges and after grinding. [We compute them](../../code/short-proofs/commit-first-block-proof/tools/certify.out) from a form of Theorem 1 with larger constants (compare Theorem A1 of [the page on short hash-based proofs](short-hash-proofs.md)).

| Shape | $\ell$ samples | $\ell_A$ samples | $(\zeta,\gamma)$ | $\ell_B$ samples | $q$ positions | Second $\gamma$ | $q'$ positions |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Fast | 147 | 144 | 133.1 | 249 | 132.01 | 132.6 | 132.01 |
| Middle | 150 | 196 | 133.1 | 178 | 132.01 | 132.4 | 132.07 |
| Short | 246 | 144 | 133.1 | 247 | 132.01 | 132.5 | 132.07 |

Theorem 1 itself, [evaluated in floating point](../../code/short-proofs/commit-first-block-proof/tools/figures.py), gives these figures or better. For that we take $\mu=4\alpha=2^{-126}$. The first tables have $\bar{\mu}=\mathsf{e}$, with $t_0$ equal to 2,981, 3,871 and 3,955, and the second tables have $\bar{\mu}=\mu$, with $t_0$ equal to 39, 43 and 42.

The one-tree shape has $\kappa=32$, $J=17$, $w=328$, $n=5\cdot 2^{19}$, $\ell=364$, $a=4{,}869$, $q=12$ and $g_q=15$. It grinds 7 bits at $\gamma$, and its samples, $\gamma$ and positions give 132.5, 132.4 and 132.01 bits.

In the four-layer proof, the 27.7 kB shape sets $n=2^{22}$, $\kappa J=256$, $w'=55$, $\ell=234$ and $a=2{,}351$. It grinds 7 bits at $\gamma$ and 24 for its ten positions. [Obtained the same way](../../code/short-proofs/commit-first-block-proof/four-layer/certify.out), the figures for its samples, $\gamma$ and positions are 175.9, 132.4 and 132.02 bits. The 28.6 kB shape has $n=3\cdot 2^{19}$, $\kappa J=288$, $\ell=201$ and $a=2{,}579$, grinds 16 bits for twelve positions and gives 192.5, 132.3 and 132.02.
