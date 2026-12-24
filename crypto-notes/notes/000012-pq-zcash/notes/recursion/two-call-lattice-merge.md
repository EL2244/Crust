# Merging lattice commitments with two challenges and a height test

Tachyon, the proposed next protocol for Zcash, [merges accumulators](../../07-recursion.md), which are committed claims left to be checked later. It can do so at any depth because every preimage of a Pedersen commitment is a valid opening. The lattice counterpart, Ajtai's commitment $A(M)$ for a random linear map $A$ modulo $q$, binds only short $M$. So a lattice merge has to keep its inputs short, and the published schemes that we compare with pay for this with logarithmically many challenges, a separate range proof or tens of megabytes. How little can a merge get away with?

Here is a merge with two challenges, one oracle query each, and no range proof. It gives up on showing that its inputs are short integers. It shows that they are fractions of small *height*, a measure that multiplies denominator by size. That is enough to bind, under Module-SIS with a norm bound that is the same at every depth.

For witnesses of $2^{20}$ coefficients, a merge leaves a record of 123 kB, against 944 kB for the witness that it removes. The verifier reads these records, whereas Tachyon's merges keep none. Our proofs cover classical attackers in the random-oracle model, and they guarantee less for deeper trees because the reduction takes longer.

## The idea

**Folding gives fractions.** To *fold* commitments $U_1=A(M_1)$ and $U_2=A(M_2)$, draw small random $c_1,c_2$ and keep only $c_1U_1+c_2U_2$, whose opening is $z=c_1M_1+c_2M_2$. An honest prover stops $z$ from growing by first splitting each $M_i$ into small digits. The difficulty is in the security proof. The extractor reruns the prover with $`c'_1`$ in place of $c_1$, gets $z'$, and takes $`W=(z-z')/(c_1-c'_1)`$ as the opening of $U_1$. With a cheating prover, this division need not come out even. One level further down the extractor divides again, and denominators and sizes compound until the opening binds nothing.

**A test that large fractions rarely pass.** Fix a row $W$ of rational numbers, and draw a column $\psi$ of integers from a very wide Gaussian. Ask that $W\psi$ be an integer, and about as small as an honest row would make it. If $W=(1/3,2/3)$, then $W\psi$ is an integer about one time in three. If $W$ is a thousand times as long as an honest row, then $W\psi$ is spread a thousand times too widely, and is small about one time in a thousand. A row with both faults passes about one time in 3,000. So the test measures a single quantity, denominator times excess size, and that is the height.

Over the integers this is of little use to us. An error of $2^{-130}$ would let through heights near $2^{130}$, and the modulus would have to be larger still. The ring $R=\mathbb{Z}[X]/(X^{256}+1)$ changes that. There the integral multiples of $W$ form a lattice of rank 256, and the height bounds its covolume, up to a fixed scale. Our bound on the probability of passing still falls with the whole height, but the bound on the shortest integral multiple of $W$ grows only with its 256th root. We allow heights up to about $2^{176}$, and the 256th root of that is 1.6.

So two different openings of small height give a short Module-SIS solution: subtract them and clear the denominators. And since every merge tests its own inputs, the bound on the height is restored at each level, and nothing compounds.

**One vector, three jobs.** Arrange each witness as a matrix $M$ over $R$. Once the commitments are fixed, the prover receives a Gaussian column $`\psi^{*}`$, the *test challenge*, and reveals $`v=M\psi^{*}`$. The first job of $v$ is to be integral and short. That is the height test.

Someone must still check that $v$ really is $`M\psi^{*}`$. This claim is linear in $M$, and all inputs share $`\psi^{*}`$, so it folds along with the commitments under the second challenge, the *fold challenge* $c$. The second job of $v$ is thus to become the claim of the output.

The third is to settle the claim that an input brings from its own merge. Merges alternate between columns and rows, so that claim has the form $\psi^{\top}M=u$, and the verifier can compute $`\psi^{\top}M\psi^{*}`$ in two ways:

```math
\psi^{\top}v=u\psi^{*}.
```

If $v$ is right and the old claim is false, this equation fails for almost every $`\psi^{*}`$. So claims never pile up, however deep the tree.

## What it gives and costs

Each commitment and claim is tagged with a *level*, and a merge has a higher level than its inputs. The inputs' claims must all be on the same side, rows or columns. Otherwise one input has to be turned first, at the cost of a level or a third challenge (Section E).

Take the binary merges of Lemma 7(i). A witness has $N\le 2^{20}$ integer coefficients and norm at most $\beta=68\sqrt{N}$, and is split into two digits in base 13. An honest merge of two such inputs, with any valid witnesses, passes each of its two rounds with probability at least $1/5$, and the prover retries a round that fails.

**Main result (Theorem 1, for these parameters).** Let a prover make $Q$ oracle queries and output a tree of merges with at most $L$ levels, and a witness for its root. The verifier checks that witness and every merge. An extractor runs the prover at most $3\cdot 6^L(Q+2)$ times in expectation. If the tree is accepted, then up to a small error it finds one of three things:

- for every input of the tree, an opening that satisfies the input's claim, with height at most $2^{176.2}$ and a denominator of algebraic norm at most $2^{130}$;
- a collision of the hash that digests the messages;
- a Module-SIS solution of norm at most $2^{8.67}\gamma\beta$. We call this bound the *radius*, and it does not depend on $L$.

The error is at most $2^{-129.9}(Q+1)$ for each input position, and there are fewer than $2^{L+1}$ positions. To extract along one fixed path, $3\cdot 3^L(Q+2)$ runs suffice.

The *algebraic norm* counts the residues of $R$ modulo the denominator. The integer 2 already has algebraic norm $2^{256}$, so these denominators are very small.

To rule out the other two outcomes, we assume that Module-SIS and collision resistance hold against attackers that run in expected time. The factor $\gamma$ measures the quality of the lattice reduction that clears denominators. Only the security proof runs it, once, in dimension 256. An exact shortest vector gives $\gamma=2^{2.5}$, and costs about $2^{75}$ by the usual heuristic estimate for sieving. Slide reduction with block size 64 gives $\gamma=2^{6.45}$.

The table takes $\gamma=2^{2.5}$ and a 40-bit modulus. Its module ranks are the least for which, by the core-SVP estimate, solving Module-SIS needs a BKZ block size of at least 638, the figure for ML-DSA-65. That is a classical cost of $2^{186}$. With $\gamma=2^{6.45}$, all three sizes need rank 6 and commitments of 7.7 kB.

| | $N=2^{16}$ | $N=2^{18}$ | $N=2^{20}$ |
| --- | --- | --- | --- |
| Radius | $2^{25.3}$ | $2^{26.3}$ | $2^{27.3}$ |
| Module rank | 4 | 5 | 5 |
| Commitment | 5.1 kB | 6.4 kB | 6.4 kB |
| Record of one merge | 36 kB | 66 kB | 123 kB |
| Witness | 59 kB | 236 kB | 944 kB |
| Witness with its commitment and claim, as handed on | 72 kB | 260 kB | 986 kB |
| Checking two inputs and merging them | 1.3 ms | 7.3 ms | 36 ms |
| Verifying a merge | 0.14 ms | 0.27 ms | 0.50 ms |
| Checking a leaf's witness directly | 0.21 ms | 1.7 ms | 9.4 ms |

The [sizes](../../code/recursion/two-call-lattice-merge/costs.out) and [times](../../code/recursion/two-call-lattice-merge/costs_times.out) are those of [our prover and verifier](../../code/recursion/two-call-lattice-merge/README.md) for the protocol of Section C. The times are medians on one core, and include decoding and encoding. Section I has more figures.

The radius is free of depth, but the guarantee is not. Even for one merge, the extractor reruns the prover about $Q$ times, which halves those 186 bits. With 64-byte digests, and if no solver of expected time $t$ succeeds with probability above $t/2^{186}$, the proof guarantees 91 bits for one merge, and 77 for extracting all leaves at depth 12. It gives nothing past about 71 levels, or 116 for one path. Adding inputs one at a time costs a level each, and anyone can raise a level by cheap merges, so whoever merges must refuse inputs above some level of their choosing.

Allowing fractions also changes what a commitment means. A cheating prover can really get a fraction accepted, so values must be read modulo an ideal with large primes, and never as integers (Proposition 17). Our theorems are for a verifier outside any circuit. Inside one, over a finite field, every $v$ would need range checks after all (Section I). And the merge is not hiding: each $v$ leaks part of the witness, and levels are visible. Section J sketches how to mask a witness.

The same test extends in three directions. An input can take on further linear claims modulo an ideal that is chosen after the commitment, if all its primes have algebraic norm above $2^{130}$ (the *late openings* of Section C). One more norm check gives up to 680 folded matrices a common denominator, and then quadratic claims fold too, for suitable fold challenges (Section F). And a test can send less by contracting the witness along two, three or four indices, which we compute to cost 1.2, 2.1 or 3.0 bits of radius. Section G proves a merge with such a test for two indices, on inputs that have not been merged before.

## Related work

Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247) keep extracted witnesses short by a range proof at every fold. Cyclo, by [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359), checks ranges only on new inputs, and [Osadnik](https://eprint.iacr.org/2026/1809)'s PikkuFold replaces those checks by random projections. SALSAA, by [Kuriyama, Lai, Osadnik and Tucci](https://eprint.iacr.org/2025/2124), bounds witnesses in the Euclidean norm, as we do, checks that norm by a sumcheck, and reports a fold of 73 kB at $2^{28}$ coefficients. Lova, by [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964), proves exact norms with one challenge. ProtogaLattice, by [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/1317), folds in a constant number of rounds, beside a range proof that uses a sumcheck. [Chen](https://eprint.iacr.org/2025/1905)'s Symphony folds many statements in one step, as our wide merge (Section C) does. Section I compares sizes. Our record grows as $\sqrt{N}$, and [we compute](../../code/recursion/two-call-lattice-merge/sizes.py) 1.4 MB at $2^{27}$ coefficients, where five of these schemes need only 5.5 to 100 kB at that size or above.

Our $v$ is a random projection in the block form of [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220), and [Geng and Plançon](https://eprint.iacr.org/2026/2146) develop projections with a tensor structure. Random tests of fractions over $\mathbb{Z}$ are analyzed by [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) and by [Bünz and Fisch](https://eprint.iacr.org/2022/458), whose analysis [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) extend to some other rings of integers. Rational openings are read modulo another ideal, at a single level, by [Hwang, Seo and Song](https://eprint.iacr.org/2024/306), by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), and by [Osadnik and Seiler](https://eprint.iacr.org/2026/2103). [Campanelli and Hall-Andersen](https://eprint.iacr.org/2024/1548) instead extract integer openings, and read them modulo a random prime. [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) show how to fork a multi-round Fiat–Shamir proof with a loss linear in $Q$. Opening each piece by changing one coordinate of the fold challenge is the coordinate-wise special soundness of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who trace the strategy to [Baum et al.](https://eprint.iacr.org/2018/560); Lova extracts in the same way. [Wang and Fu](https://eprint.iacr.org/2026/1962) study how an extractor should clear denominators.

## A. Heights and binding

This section defines the height and shows that openings of small height bind. Throughout, $\mathrm{e}$ is Euler's number, and letters introduced inside a lemma or proof are local to it, apart from the constants $k_j$ of Lemma 1 and $\gamma$ of Lemma 2. [The Lean files](../../lean/recursion/two-call-lattice-merge/) prove separate algebraic steps, which we name where they stand. The height test, clearing, forking and the theorems themselves are proved on paper.

**The ring.** Let $d=256$ and $R=\mathbb{Z}[X]/(X^d+1)$, with field of fractions $K$. This field has $d/2$ *places* $\mathrm{v}$: each evaluates an element at a complex root of $X^d+1$, one from each conjugate pair. For a vector, matrix or tensor $W$ over $K$, we write $`W_{\mathrm{v}}`$ for the entrywise evaluation and $`|W_{\mathrm{v}}|`$ for its Frobenius norm. The Euclidean norm of all the coefficients is $\Vert W\Vert$, and $`\Vert W\Vert^2=\mathrm{mean}_{\mathrm{v}}|W_{\mathrm{v}}|^2`$.

The algebraic norm, written with an upright $\mathrm{N}$, is $`\mathrm{N}(a)=\prod_{\mathrm{v}}|a_{\mathrm{v}}|^2\le\Vert a\Vert^d`$ for $a\in K$, and $\mathrm{N}I=|R/I|$ for an ideal $I\ne 0$. The prime $`\mathfrak{p}_2=(1-X)`$ has norm 2, and $`\mathfrak{p}_2^d=(2)`$. Every other prime has norm $1\bmod 2d$, hence at least 7681, the least prime power that is $1\bmod 512$.

**Height.** The denominator of $W$ is the ideal $`\mathrm{den}\,W=\prod_{\mathfrak{p}}\mathfrak{p}^{e_{\mathfrak{p}}(W)}`$ of all $x\in R$ for which $xW$ is integral, that is, has entries in $R$. More generally, for an ideal $J\ne 0$ we call $JW$ integral if $aW$ is integral for all $a\in J$, and put $`\mathrm{den}(JW)=\{x\in R:xJW\text{ integral}\}`$. The *height at scale* $b>0$ is

```math
H_b(W)=\mathrm{N}(\mathrm{den}\,W)\prod_{\mathrm{v}}(1+|W_{\mathrm{v}}|^2/b^2).
```

A place where $W$ is well below the scale contributes about 1, and a place where it is well above contributes the square of the excess. The height depends only on the list of entries. For rational $b^2$ it is rational, since the product is a norm from the real subfield, and Hermite normal forms compute it exactly in polynomial time, without factoring.

Fix an integer $P$ and put $B=\lceil P\mathrm{e}^{d/8}\rceil$, with $P$ large enough that $B\ge 2^{d/2}$. We call $W$ *tight* at scale $b$ if $`\mathrm{N}(\mathrm{den}\,W)\le P`$ and $H_b(W)\le B$, and *loose* otherwise. Our concrete parameters aim at an error of $2^{-128}$ per query, that of [profile P1](../../conventions.md#security-bounds). They take $P=2^{130}$, so $\log_2B=176.17$.

**Reading a fraction modulo an ideal.** The fraction $1/3$ can be read modulo 7, as 5, but not modulo 3. A tight $W$ has a small denominator, so it can be read modulo anything whose primes are all large. Call an ideal $\mathfrak{a}\ne 0$ *rough* if every prime containing it has norm above $P$. Let $`R_{(\mathfrak{a})}`$ be the ring of those $x\in K$ with $`\mathrm{den}\,x+\mathfrak{a}=R`$. Reduction $`R_{(\mathfrak{a})}\to R/\mathfrak{a}`$ sends $x$ to $x_1x$, for any $`x_1\in\mathrm{den}\,x`$ with $x_1\equiv 1$. This is a well-defined ring homomorphism that extends $R\to R/\mathfrak{a}$.

**The commitment.** Let $q$ be an odd prime with $qR$ rough, and $R_q=R/qR$. The primes over $q$ are its *slots*. Witnesses are $n_1\times n_2$ matrices, with $N=dn_1n_2$ coefficients, and $n=\max(n_1,n_2)$. The map $A:R_q^{n_1\times n_2}\to R_q^{\mathsf{k}}$ is a uniform $R_q$-linear map, and $\mathsf{k}$ is the *module rank*. For $W$ over $`R_{(q)}`$, the commitment $A(W)$ means $A(W\bmod q)$, and $W$ is an *opening* of it.

A *kernel vector* is a nonzero $x$ over $`R_{(q)}`$ with $A(x)=0$. For $`\rho<q`$, a *$`\rho`$-solution* is an integral kernel vector with $\Vert x\Vert\le\rho$. Module-SIS says that nobody finds one. Our extractors work for every $A$.

**Lemma 1 (basic bounds).**

(i) $`H_b(W)\le\mathrm{N}(\mathrm{den}\,W)(1+\Vert W\Vert^2/b^2)^{d/2}`$. Since $B\ge 2^{d/2}$, an integral $M$ with $\Vert M\Vert\le b$ is tight.

(ii) If $\mathfrak{a}$ is rough, a tight $W$ has entries in $`R_{(\mathfrak{a})}`$, and every proper ideal containing $\mathfrak{a}$ has norm above $P$.

(iii) For $x_1,\ldots,x_j\ge 0$, $\sum_ix_i\le k_j\prod_i(1+x_i^2)^{1/2}$, with $k_1=k_2=1$, $k_3^2=4/3$ and $k_4^2=27/16$.

*Proof.* (i) is the inequality of arithmetic and geometric means over the $d/2$ places.

(ii) A proper ideal containing $\mathfrak{a}$ lies in a prime containing $\mathfrak{a}$, whose norm divides its own. If $`\mathrm{den}\,W+\mathfrak{a}`$ were proper, its norm would exceed $P$ and divide $`\mathrm{N}(\mathrm{den}\,W)\le P`$.

(iii) With $x_i=\tan\vartheta_i$, the ratio of the sum to the product is $`\sum_i\sin\vartheta_i\prod_{l\ne i}\cos\vartheta_l`$, which is continuous on $[0,\pi/2]^j$. It is at most 1 where some $\vartheta_i=\pi/2$, and by induction at most $`k_{j-1}`$ where some $\vartheta_i=0$. At an interior maximum $x_i+1/x_i=\sum_lx_l$ for all $i$. So every $x_i$ is $r$ or $1/r$ for one $r\le 1$, and the sum is $r+1/r$. If some $x_i=1/r$, the others sum to $r$, so $j=2$ and the ratio is 1. Otherwise $jr=r+1/r$, and the squared ratio is $(j-1)^{j-1}/j^{j-2}$. ∎

Lean proves that a fraction has exactly one reading modulo an ideal prime to its denominator (`red_exists`, `red_unique`), the inequality in (i) (`heightSq_le`), and the two steps about ideals in (ii) (`proper_norm_gt`, `coprime_of_norm_le`). It also proves that $qR$ is rough at $P=2^{130}$ for the modulus of Section I (`rough_q_cyclotomic`).

The extractor will meet kernel vectors that are sums of up to four terms, each a small multiple of something tight. The next lemma turns such a vector into a short integral one, at the cost of only $B^{1/d}$ per term.

**Lemma 2 (clearing).** Let $x=x_1+\ldots+x_j$ be a kernel vector, with $j\le 4$. Let $Z_1,\ldots,Z_j$ over $K$ have $`H_{b_i}(Z_i)\le B`$, $`\mathrm{den}\,Z_i\subseteq\mathrm{den}\,x_i`$ and $`|x_{i,\mathrm{v}}|\le E_{\mathrm{v}}|Z_{i,\mathrm{v}}|/b_i`$ at every place, and put $`E^2=\mathrm{mean}_{\mathrm{v}}E_{\mathrm{v}}^2`$. Take an algorithm that finds a nonzero vector of norm at most $`\gamma\,\mathrm{covol}^{1/d}`$ in any lattice of rank $d$. One call of it gives a $\gamma k_jEB^{j/d}$-solution, if that bound is below $q$.

*Proof.* Let $`I=\prod_i\mathrm{den}\,Z_i`$. For $a\in I$, the multiple $ax$ is integral and $A(ax)=aA(x)=0$. A nonzero entry of $x$ is nonzero at every place, so the lattice $Ix$ has rank $d$. The form $`\Vert ax\Vert^2=\mathrm{mean}_{\mathrm{v}}|x_{\mathrm{v}}|^2|a_{\mathrm{v}}|^2`$ on $R=\mathbb{Z}^d$ has eigenvalues $`|x_{\mathrm{v}}|^2`$, each twice, so the covolume of $Ix$ is $`\mathrm{N}I\prod_{\mathrm{v}}|x_{\mathrm{v}}|^2`$. By Lemma 1(iii), $`|x_{\mathrm{v}}|^2\le k_j^2E_{\mathrm{v}}^2\prod_i(1+|Z_{i,\mathrm{v}}|^2/b_i^2)`$. So the covolume is at most $`k_j^dB^j\prod_{\mathrm{v}}E_{\mathrm{v}}^2\le(k_jE)^dB^j`$. ∎

**Binding.** Two different openings of one commitment, both of height at most $B$ at scale $b$, give a $\gamma bB^{2/d}$-solution, if that is below $q$. Apply Lemma 2 to their difference, with $j=2$ and $`E_{\mathrm{v}}=b`$.

The prover chooses the lattice, so we need a worst-case value of $\gamma$. [Gama and Nguyen](https://doi.org/10.1145/1374376.1374408)'s slide reduction with block size $\mathsf{b}\mid d$ guarantees $`\gamma=((1+2^{-10})\gamma_{\mathsf{b}})^{(d-1)/(2(\mathsf{b}-1))}`$, where $`\gamma_{\mathsf{b}}`$ is Hermite's constant. [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound $`\gamma_{\mathsf{b}}\le\frac{2}{\pi}((1+\mathsf{b}/2)!)^{2/\mathsf{b}}`$ then gives $\log_2\gamma\le 2.50$, $4.09$, $6.45$ and $9.76$ for $\mathsf{b}=256$, $128$, $64$ and $32$.

The first is the exact shortest vector, whose cost is $2^{0.292\cdot 256}\approx 2^{75}$ by the core-SVP estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092). That estimate is a heuristic for lattices that look random, so the figures at $\gamma=2^{2.5}$ assume that on the prover's lattice too the call costs far less than the $2^{186}$ of Section I. For every lattice, [Aggarwal, Dadush, Regev and Stephens-Davidowitz](https://arxiv.org/abs/1412.7994) prove a time of $2^{\mathsf{b}+o(\mathsf{b})}$ for a shortest vector in dimension $\mathsf{b}$, and slide reduction makes its calls in that dimension only. With block size 128, all three sizes of Section I take rank 5.

## B. The height test

We now show that a loose matrix almost never passes the test (Lemma 5), and that an honest one often does (Lemma 6).

Let $\varrho_s(x)=\exp(-\pi\Vert x\Vert^2/s^2)$, and let $\chi$ be the discrete Gaussian on $R$ with mass proportional to $\varrho_s$. Its size at each place is about $\tau$, where $\tau^2=ds^2/2\pi$, since $`\varrho_s(x)=\exp(-\sum_{\mathrm{v}}|x_{\mathrm{v}}|^2/\tau^2)`$. Define $N_0\ge 1$ by $`s=\frac{1}{2}\sqrt{d}\,N_0^{1/d}`$. Our bounds will improve with the height until it reaches $N_0$. They carry a small factor $1+\epsilon=1/(1-C^d)$, where $`C=\frac{1}{2}\sqrt{2\pi\mathrm{e}}\,\mathrm{e}^{-\pi/4}`$, so that $\epsilon\le 2^{-22}$ at $d=256$.

We assume exact sampling. A sampler of $\psi$ whose distribution is pointwise at most $2^{\omega}\chi^n$ multiplies every upper bound on a probability below by $2^{\omega}$. A bound on statistical distance helps only if it is as small as those probabilities.

The main tool is Poisson summation. For a full lattice $\Lambda$ of dimension $D$, with dual $`\Lambda^{*}`$, it gives $`\varrho_s(\Lambda+x)\le\varrho_s(\Lambda)=s^D\det(\Lambda)^{-1}\varrho_{1/s}(\Lambda^{*})`$. In particular $\varrho_s(R^n)\ge s^{nd}$. First we see that $\chi$ is nearly uniform modulo every ideal of norm up to $N_0$.

**Lemma 3 (the Gaussian modulo an ideal).** Let $I\ne 0$ be an ideal.

(i) For weights $`a_{\mathrm{v}}>0`$ with $`\mathrm{N}I\prod a_{\mathrm{v}}^2\le N_0`$, we have $`\varrho_{1/s}(a^{-1}I^{*})\le 1+\epsilon`$, where $a^{-1}$ scales place $\mathrm{v}$ by $`1/a_{\mathrm{v}}`$.

(ii) Under $\chi$, a class modulo $I$ has mass at most $(1+\epsilon)/\min(\mathrm{N}I,N_0)$, a point has mass at most $(1+\epsilon)/N_0$, and $I$ itself has mass at least $1/\mathrm{N}I$.

*Proof.* (i) $R$ is self-dual for $\mathrm{Tr}(x\bar{y})/d$, so $`I^{*}=\overline{I^{-1}}`$, and a nonzero $`y\in I^{*}`$ has $\mathrm{N}(y)\ge 1/\mathrm{N}I$. By the inequality of means, $`\Vert a^{-1}y\Vert^2\ge(\prod|y_{\mathrm{v}}|^2/a_{\mathrm{v}}^2)^{2/d}\ge N_0^{-2/d}`$. So $`\Lambda'=sa^{-1}I^{*}`$ has no nonzero vector shorter than $\sqrt{d}/2$. The rest is [Banaszczyk](https://doi.org/10.1007/BF01445125)'s argument. For $r^2=\pi/2\ge 1$, Poisson summation gives $\varrho_r(\Lambda')\le r^d\varrho_1(\Lambda')$, and $\varrho_1(y)\le\mathrm{e}^{-\pi d(1-r^{-2})/4}\varrho_r(y)$ for nonzero $y\in\Lambda'$. Hence $\varrho_1(\Lambda')-1\le C^d\varrho_1(\Lambda')$.

(ii) Let $N'=\max(\mathrm{N}I,N_0)$ and $`s'=\frac{1}{2}\sqrt{d}\,(N')^{1/d}`$. Then $`\varrho_s(I+x)\le\varrho_{s'}(I)\le(s')^d(1+\epsilon)/\mathrm{N}I`$, by (i) for $(s',N')$. Divide by $s^d$, and use $N'/(N_0\mathrm{N}I)=1/\min(\mathrm{N}I,N_0)$. A point lies in a class of an ideal of large norm. The zero class is the heaviest of the $\mathrm{N}I$ classes. ∎

The next lemma shows that the penalties for denominator and for size multiply, as they did over the integers. Smallness is measured by a Gaussian weight on the result. For a first reading, take $J=R$, $y_0=0$ and every $`t_{\mathrm{v}}=1/(\tau b)^2`$, which makes $\mathsf{h}$ the height $H_b(W)$. Section G needs the general form.

**Lemma 4 (weighted height test).** Fix $W\in K^{n\times m}$, $y_0\in K^m$, an ideal $J\ne 0$ and weights $`t_{\mathrm{v}}\ge 0`$. Let $\psi\sim\chi^n$, $y=y_0+\psi^{\top}W$ and $`\mathsf{h}=\mathrm{N}(\mathrm{den}(JW))\prod_{\mathrm{v}}(1+t_{\mathrm{v}}\tau^2|W_{\mathrm{v}}|^2)`$. Then

```math
\mathbb{E}\Big[1(Jy\text{ integral})\,\mathrm{e}^{-\sum_{\mathrm{v}}t_{\mathrm{v}}|y_{\mathrm{v}}|^2}\Big]\le(1+\epsilon)^n/\min(\mathsf{h},N_0).
```

*Proof.* *The denominator.* We share it out among the rows $W_1,\ldots,W_n$, and confine each $\psi_i$ to one class modulo its share. Put $D_i=\mathrm{den}(J(W_i,\ldots,W_n))$, $`D_{n+1}=R`$ and $`I_i=D_iD_{i+1}^{-1}`$. Each $I_i$ is an ideal containing $D_1$, and $\prod\mathrm{N}I_i=\mathrm{N}D_1$. If $Jy$ is integral, so is $`D_{i+1}J(y_0+\sum_{l\le i}\psi_lW_l)`$. Suppose that $\psi_i$ and $`\psi'_i`$ both satisfy this for the same predecessors. Then $`(\psi_i-\psi'_i)D_{i+1}`$ clears $JW_i$ and lies in $`D_{i+1}`$, so it lies in $D_i$, and $`\psi_i-\psi'_i\in I_i`$. By Lemma 3(ii), integrality has probability at most

```math
(1+\epsilon)^n/\prod_i\min(\mathrm{N}I_i,N_0)\le(1+\epsilon)^n/\min(\mathrm{N}D_1,N_0).
```

This proves the case $\mathrm{N}D_1\ge N_0$. The same count, for $y_0=0$ and $\psi$ uniform modulo $D_1$, shows that the lattice $`\Lambda=\{\psi\in R^n:J\psi^{\top}W\text{ integral}\}`$ has index at least $\mathrm{N}D_1$. It contains every vector with entries in $D_1$.

*The size.* Let $`\mathrm{N}D_1<N_0`$. The $\psi$ with $Jy$ integral form a coset of $\Lambda$, if there are any, and the weight narrows the Gaussian on that coset. By continuity choose $\iota\in[0,1]$ such that $`a_{\mathrm{v}}^2=1+\iota t_{\mathrm{v}}\tau^2|W_{\mathrm{v}}|^2`$ satisfies $`\mathrm{N}D_1\prod a_{\mathrm{v}}^2=\min(\mathsf{h},N_0)`$. Lowering $t$ to $\iota t$ only raises the expectation. Write $`\psi_{\mathrm{v}}`$ as a row and put $`F_{\mathrm{v}}=1+\iota t_{\mathrm{v}}\tau^2W_{\mathrm{v}}W_{\mathrm{v}}^{*}`$. Completing squares gives, for some $`z_{\mathrm{v}}`$,

```math
|\psi_{\mathrm{v}}|^2/\tau^2+\iota t_{\mathrm{v}}|y_{\mathrm{v}}|^2\ge(\psi_{\mathrm{v}}-z_{\mathrm{v}})F_{\mathrm{v}}(\psi_{\mathrm{v}}-z_{\mathrm{v}})^{*}/\tau^2.
```

If $`F_{\mathrm{v}}`$ has eigenvalues $1+\lambda_i$, then $`\det F_{\mathrm{v}}\ge 1+\sum\lambda_i=a_{\mathrm{v}}^2\ge 1+\max\lambda_i`$. Let $\mathsf{T}$ be the self-adjoint map $`\psi_{\mathrm{v}}\mapsto\psi_{\mathrm{v}}F_{\mathrm{v}}^{1/2}`$, whose real determinant is $`\prod\det F_{\mathrm{v}}`$. The weighted sum over the coset is at most

```math
\varrho_s(\mathsf{T}\Lambda)\le s^{nd}\Big(\mathrm{N}D_1\prod a_{\mathrm{v}}^2\Big)^{-1}\varrho_{1/s}(\mathsf{T}^{-1}\Lambda^{*}).
```

Since $`\Lambda^{*}\subseteq(D_1^{*})^n`$ and $`|y'_{\mathrm{v}}F_{\mathrm{v}}^{-1/2}|\ge|y'_{\mathrm{v}}|/a_{\mathrm{v}}`$ for every $y'$, the last factor is at most $`\varrho_{1/s}(a^{-1}D_1^{*})^n\le(1+\epsilon)^n`$, by Lemma 3(i). Divide by $\varrho_s(R^n)$. ∎

From here on $N_0\ge B$, for which $s\ge 12.9$ suffices in P1, and we put $\varepsilon_1=(1+\epsilon)^n/P$. A test challenge can let through three kinds of falsehood: a loose witness, a false claim, and a claim that is false modulo an ideal.

**Lemma 5 (bad challenges).** Fix $W$ with $n_2$ columns and let $`\psi^{*}\sim\chi^{n_2}`$. Each of these events has probability at most $\varepsilon_1$.

(i) $W$ is loose at scale $b$, and $`W\psi^{*}`$ is integral of norm at most $\tau b/2$.

(ii) $`\delta\psi^{*}=0`$, for a fixed nonzero row $\delta$ over $K$.

(iii) $`\delta\psi^{*}=0`$, for a fixed nonzero row $\delta$ over an $R/\mathfrak{a}$-algebra $S$, with $\mathfrak{a}$ rough.

*Proof.* (i) Apply Lemma 4 to $W^{\top}$ with $J=R$. If $`\mathrm{N}(\mathrm{den}\,W)>P`$, take $t=0$. If $H_b(W)>B$, take $`t_{\mathrm{v}}=1/(\tau b)^2`$. On the event, $`\sum t_{\mathrm{v}}|y_{\mathrm{v}}|^2=d\Vert y\Vert^2/(2\tau^2b^2)\le d/8`$, so the probability is at most $\mathrm{e}^{d/8}(1+\epsilon)^n/B$.

(ii) If $\delta_l\ne 0$, the other entries determine $`\psi_l^{*}`$, and Lemma 3(ii) applies.

(iii) If $\delta_l\ne 0$, then $`\{r\in R:r\delta_l=0\}`$ is a proper ideal containing $\mathfrak{a}$, so its norm is above $P$. Given the other entries, $`\psi_l^{*}`$ lies in one class of it. ∎

Lean proves (ii) and (iii) with the point and class masses of Lemma 3(ii) as hypotheses (`point_mass_error`, `late_opening_rough`).

**Lemma 6 (tails).** For fixed $W\ne 0$ over $K$, let $`Y=\Vert W\psi^{*}\Vert^2/(\tau^2\Vert W\Vert^2)`$. Then $`\mathbb{E}\,\mathrm{e}^{tY}\le 1/(1-t)`$ for $`0\le t<1`$. Hence $\mathbb{E}Y\le 1$, $\Pr[Y>x]\le x\mathrm{e}^{1-x}$ for $x\ge 1$, and $\mathbb{E}Y^r\le(r+1)^{r+1}\mathrm{e}^{-r}$ for $r>0$.

*Proof.* Let $\sigma^2=\tau^2/d$. For $c\sim\chi$, completing the square gives $`\mathbb{E}\,\mathrm{e}^{\langle y,c\rangle}=\mathrm{e}^{\sigma^2\Vert y\Vert^2/2}\varrho_s(R-\sigma^2y)/\varrho_s(R)\le\mathrm{e}^{\sigma^2\Vert y\Vert^2/2}`$. In the orthonormal coordinates $`\xi_{\mathrm{v}}=\sqrt{2/d}\,\psi_{\mathrm{v}}^{*}`$, the square $`\Vert W\psi^{*}\Vert^2=\sum_{\mathrm{v}}|W_{\mathrm{v}}\xi_{\mathrm{v}}|^2`$ is a Hermitian form. Its eigenvalues $\lambda_j\ge 0$ satisfy $2\sigma^2\sum\lambda_j=\tau^2\Vert W\Vert^2=Y_0$, and each occurs twice in the corresponding real form $\Vert\mathsf{W}\xi\Vert^2$. For a standard normal $\mathsf{g}$ we have $`\mathrm{e}^{t\Vert\mathsf{W}\xi\Vert^2}=\mathbb{E}_{\mathsf{g}}\mathrm{e}^{\sqrt{2t}\langle\mathsf{g},\mathsf{W}\xi\rangle}`$, so for $`tY_0<1`$ its expectation is at most

```math
\mathbb{E}_{\mathsf{g}}\mathrm{e}^{t\sigma^2\Vert\mathsf{W}^{\top}\mathsf{g}\Vert^2}=\prod_j(1-2t\sigma^2\lambda_j)^{-1}\le(1-tY_0)^{-1}.
```

Rescale $t$. The derivative at 0 gives the mean, and Markov's inequality at $t=1-1/x$ gives the tail. The moment follows from $Y^r\le(r/\mathrm{e}t)^r\mathrm{e}^{tY}$ at $t=r/(r+1)$. ∎

## C. The merge

**Fold challenges** come from a finite set $\mathcal{C}\subset R$ whose elements have $\Vert c\Vert^2\le w$. The set is closed under changing the sign of a single coefficient, and the difference of two distinct elements lies in no slot, so it is invertible modulo $q$. Put $\kappa_c=1/(|\mathcal{C}|-1)$. In P1, $\mathcal{C}$ holds the elements with $w=27$ coefficients $\pm 1$ and the rest 0, more than $2^{147}$ of them, and $q>2^{27.1}$ has 8 slots of norm $q^{32}$. Then $qR$ is rough, and differences qualify because $`0<\mathrm{N}(c-c')\le(2\sqrt{w})^d<q^{32}`$.

**The parameter table.** No bound, side or rank is ever read from an instance or message. They all come from a finite public table of *identifiers*. Each $\mathrm{id}$ encodes the protocol name, $A$ and all global parameters. It fixes a *level* in $`\{0,\ldots,L\}`$, an integer cap $\beta^2$ on the squared norm, and a rational scale $b^2\ge\beta^2$.

An identifier of level at least 1 describes a merge. It also fixes a *side* (row or column), an arity at most $f$, a digit count at most $k$, an odd base $\theta$, length caps for all messages, and the admitted rough ideals. For each admitted child identifier it fixes an integer bound $\eta^2$ for the height test. The table obeys four rules.

1. A child has lower level than its parent.
2. A child has level 0 or the side opposite to its parent's. (Section E shows how to turn a child that is on the wrong side.)
3. $\eta\le\tau b/2$ for every admitted parent, with $b$ the child's scale.
4. All identifiers of a table share $A$, $q$, $\mathsf{k}$, $n_1$, $n_2$, $s$, $P$, $\mathcal{C}$, the hash $h$ and one table name. Without this rule, a child under another $A$ would be accepted with an opening under the parent's $A$ only.

With $`b_{\mathrm{max}}`$ the largest scale at level at least 1, the *radius* is

```math
\rho=\gamma\,k_4\,2\sqrt{2w}\,B^{4/d}\,b_{\mathrm{max}},
```

and we require $`\rho<q`$. This is the bound of Lemma 2 for four tight terms, each multiplied by a difference of fold challenges.

**The oracle.** Messages are digested by $h$, a fixed function with outputs of fixed length. The random oracle $G$ is given by a list $O$ of independent entries. A *first entry* $(\mathrm{id},1,d_1)$ holds a test challenge, with distribution $\chi^{n_2}$ for the column side and $\chi^{n_1}$ for the row side. A *fold entry* $(\mathrm{id},2,d_1,d_2)$ is uniform in $\mathcal{C}^{fk}$. If $A$ is expanded from a seed by the oracle, the reduction programs those entries.

**Instances.** A *fresh* instance $(\mathrm{id},U)$ has level 0 and makes no claim beyond its commitment $U$. Any other instance is $(\mathrm{id},U,d_1,d_2,u)$, with $u$ over $R$. With $\psi=G(\mathrm{id},1,d_1)$, its claim is $\psi^{\top}M=u$ on the row side and $M\psi=u$ on the column side.

There are two relations, one that honest provers meet and one that the extractor achieves.

- The *decider* accepts an integral $M$ with $\Vert M\Vert\le\beta$, $A(M)=U$ and the claim true over $R$.
- The *extracted relation* accepts $W$ over $K$, tight at the scale of $\mathrm{id}$, with $A(W)=U$ and the claim true in $K$.

By Lemma 1(i) the first implies the second.

**The protocol.** We write a merge on the column side; for the row side, transpose everything. The prover holds input instances with witnesses $M_i$, and writes $`M_i=\sum_{j<k}\theta^jM_{ij}`$. The coefficients of $`M_{ij}`$ lie in $[-(\theta-1)/2,(\theta-1)/2]$ for $`j<k-1`$, and the top digit is free. The $`M_{ij}`$ are the *pieces* of the fold.

1. The message $m_1$ holds $\mathrm{id}$, all inputs in full, $`U_{ij}=A(M_{ij})`$ for $j\ge 1$, and a nonce. Put $`U_{i0}=U_i-\sum_{j\ge 1}\theta^jU_{ij}`$, $d_1=h(m_1)$ and $`\psi^{*}=G(\mathrm{id},1,d_1)`$.
2. The message $m_2$ holds $`v_{ij}=M_{ij}\psi^{*}\in R^{n_1}`$ and a nonce. Put $d_2=h(m_2)$ and $c=G(\mathrm{id},2,d_1,d_2)$.
3. The output is $`(\mathrm{id},\sum c_{ij}U_{ij},d_1,d_2,\sum c_{ij}v_{ij})`$, with witness $`\sum c_{ij}M_{ij}`$.

The verifier checks the table and the length caps, and puts $`v_i=\sum_j\theta^jv_{ij}`$. Then it makes two checks over $R$, without reduction modulo $q$:

- the *height test* $\Vert v_i\Vert^2\le\eta_i^2$, for every input;
- the *switch check* $`\psi_i^{\top}v_i=u_i\psi^{*}`$, for every input that is not fresh.

The *record* of the merge is the new data in $m_1$ and $m_2$.

**Late openings.** An input may attach to its instance any number of further claims $e^{\top}(W\bmod\mathfrak{a})=u'$, which join both relations and make sense by Lemma 1(ii). Such a *late opening* $(\mathfrak{a},S,e,u')$ consists of an admitted proper rough ideal, a nonzero $R/\mathfrak{a}$-algebra, a vector $e\in S^{n_1}$ and a row $u'\in S^{n_2}$. It may be chosen after $U$, but it is part of the input, so it is hashed in full before $`\psi^{*}`$. The verifier checks $`e^{\top}v_i=u'\psi^{*}`$ in $S$. An evaluation $e^{\top}Me'=y$ then becomes the public check $u'e'=y$.

Roughness must be certified by the table or by a checked factorization. Likewise $S$ is never an unchecked description from the prover. Either the table fixes it, or it is a free $R/\mathfrak{a}$-module with $e$ and $u'$ given in coordinates, since the check uses only the module structure.

**The tree game.** A prover $\mathsf{P}^O$ makes at most $Q$ queries and outputs a tree of merges and a witness for the root. We take it to be deterministic, by averaging over its randomness, and we unroll a directed acyclic graph into a tree, so an instance may appear more than once. The verifier checks every merge against $O$, checks that each input with a child node has that node's output as its instance, and runs the decider at the root.

An input without a child node is either fresh or *cut*, meaning that the merge behind it is not shown. Nodes are named by paths $\pi$, and input $i$ of node $\pi$ is at *position* $\pi i$. There are at most $\mathsf{N}=f+\ldots+f^L$ input positions.

A merge must also work on inputs from strangers, who may choose the most awkward witnesses that the decider allows. We give two sets of parameters. A *narrow* merge takes two inputs and returns a witness under the same cap, while a *wide* merge takes many and skips the digits.

**Lemma 7 (completeness for malicious valid inputs).** Let all inputs pass the decider and the length caps, with repeats allowed, and let the challenges be oracle entries not read before. The linear checks always hold.

(i) *Narrow.* Take $f=k=2$, $\theta=13$, $w=27$, $\beta^2=68^2N$ at all levels, $\eta^2=\lfloor 2.5\tau^2\beta^2\rfloor$ and $b^2=10\beta^2$. The height tests pass with probability at least $1/5$, and the output witness meets its cap with probability at least $1/5$.

(ii) *Wide.* Take $k=1$, $f\le 1024$, $\eta^2=\lfloor 11.1\tau^2\beta^2\rfloor$, child scale $b^2=44.4\beta^2$ and output cap $1.25wf\beta^2$. The two probabilities are at least 0.53 and $1/5$.

(iii) In (i) with $s=16.2$ and $N\le 2^{20}$, 32-bit caps on the coefficients of $`v_{ij}`$ and $u$ fail with probability below $2^{-127}$.

*Proof.* The linear checks hold because $`\psi_i^{\top}(M_i\psi^{*})=(\psi_i^{\top}M_i)\psi^{*}`$, and likewise for $e$. The $`c_{ij}`$ are independent, and given their absolute values the signs of their coefficients are independent and uniform. Since also $\Vert X^lM\Vert=\Vert M\Vert$, we have $`\mathbb{E}\Vert\sum c_{ij}M_{ij}\Vert^2\le w\sum\Vert M_{ij}\Vert^2`$.

(i) By Lemma 6, $\mathbb{E}\sum_i\Vert v_i\Vert^2\le 2\tau^2\beta^2$, so by Markov's inequality even the sum exceeds $2.5\tau^2\beta^2$ with probability at most 0.8. Next, $`\Vert M_{i0}\Vert^2\le 36N`$ and $`\Vert M_{i1}\Vert\le(68+6)\sqrt{N}/13`$. So the squared norms of the pieces sum to at most $136.81N$, and $`27\cdot 136.81/68^2<0.799`$.

(ii) By the tail bound of Lemma 6, some height test fails with probability at most $`1024\cdot 11.1\mathrm{e}^{-10.1}<0.467`$. The cap fails with probability at most $1/1.25=0.8$.

(iii) By Lemma 6 at $x=95$, each $`\Vert v_{ij}\Vert\le 6\tau\sqrt{95N}`$ except with probability $2^{-129}$. The norm of the output $u$ is at most $4\cdot 27$ times that, which is below $2^{29.4}$. ∎

In a narrow merge the input and output caps agree, so $\rho=2^{8.67}\gamma\beta$ for every $L$. In a wide merge norms grow, and merges with digits must follow.

The prover retries a failed round with the next nonce, so the merge is a public function of its inputs. Whoever makes an input can therefore grind it against the first nonces, but to little effect. At a failure rate of 0.8, arranging $t$ failures in a row costs about $0.8^{-t}$ queries, so we estimate that $Q$ queries force about $3.1\log_2Q$ tries.

## D. Forking tools

The extractor of Section E reruns the prover with one challenge changed, and nests such reruns down the tree. Two things need care. Nesting must not multiply the cost by $Q$ at each level, which Lemmas 8 and 9 ensure. And Lemma 5 is about a $W$ that is fixed before $`\psi^{*}`$, whereas the extractor computes $W$ afterwards. Lemma 10 bridges that gap.

**Lines.** Think of rerunning the prover with everything held fixed but one challenge. In general, let $\nu$ be a distribution on a countable set of *contents*. A *line* is a randomized algorithm $\mathsf{F}$ that maps a content to an answer or fails, and $`\mathsf{p}=\Pr_{c\sim\nu}[\mathsf{F}(c)\text{ answers}]`$. Take a decidable set $\mathcal{G}$ of useful contents and a rational $`\kappa<1`$ with $\nu(\mathcal{G})\ge 1-\kappa$. The loop $\mathrm{Retry}(\mathcal{G},\kappa)$ repeats the following *try*. Draw $c\sim\nu$ and run $\mathsf{F}(c)$ with fresh randomness. If it answers and $c\in\mathcal{G}$, return. Otherwise abort with probability $\kappa$.

A line that seldom answers needs many tries. But we enter the loop only after the line has answered once, so such a loop is seldom entered, and the two effects cancel.

**Lemma 8 (the cost of retrying).** Let a random history, independent of the randomness of Retry, determine $\mathcal{G}$ and whether Retry is entered, with $\Pr[\text{entered}]\le\mathsf{p}$. Then Retry ends with probability 1, its unconditional expected cost is at most $\mathbb{E}[\text{cost of one try}]/(1-\kappa)$, and it aborts with unconditional probability at most $\kappa/(1-\kappa)$.

*Proof.* If $\mathsf{p}=0$ it is never entered. Otherwise fix a history that enters, and let $\mathsf{g}=\Pr[\text{answer},c\in\mathcal{G}]\ge\mathsf{p}-\kappa$. A try ends the loop with probability $\kappa+\mathsf{g}(1-\kappa)\ge\mathsf{p}(1-\kappa)$. Tries are independent and identically distributed, so their expected number is at most $1/(\mathsf{p}(1-\kappa))$. Whether a try is made depends on earlier tries only, so the expected totals of the cost and of the abort indicator are that number times the expectation for one try. Multiply by the probability of entering. ∎

**Blocks.** A *block* is the part of the oracle that we resample. We work with one *family* of blocks at a time: either each entry of one round is a block, or one fixed coordinate of each fold entry is. So each entry meets at most one block. Let the output of $\mathsf{P}^O$ name a block $\mathrm{ix}$, such as the test challenge of the root, or none.

Let $\mathsf{E}(O)$ be a randomized algorithm that first runs $\mathsf{P}^O$, then works on modified copies of $O$, and makes $\mathsf{t}$ runs of the prover in expectation over a random $O$. For a block $\mathsf{a}$, write $`O_{-\mathsf{a}}`$ for the rest of the oracle. Given $`O_{-\mathsf{a}}`$, the line $`\mathsf{F}_{\mathsf{a}}`$ puts its content into $\mathsf{a}$ and runs $\mathsf{P}$. It fails if $\mathrm{ix}\ne\mathsf{a}$, and otherwise continues $\mathsf{E}$. Call $\mathsf{a}$ *possible* if some content gives $\mathrm{ix}=\mathsf{a}$, which depends on $`O_{-\mathsf{a}}`$ only.

**Lemma 9 (forking one block).** We have $`\sum_{\mathsf{a}}\Pr[\mathsf{a}\text{ possible}]\le Q+1`$. If Retry on $`\mathsf{F}_{\mathrm{ix}}`$ is entered only after $\mathsf{E}(O)$ answered, it aborts with probability at most $(Q+1)\kappa/(1-\kappa)$ and makes at most $(Q+1+\mathsf{t})/(1-\kappa)$ expected runs.

*Proof.* If $\mathsf{P}^O$ does not read $\mathsf{a}$, the run is the same for all contents, so a possible $\mathsf{a}$ equals $\mathrm{ix}(O)$. Hence at most $Q+1$ blocks are possible for each $O$. Given $`O_{-\mathsf{a}}`$, the content of $\mathsf{a}$ is a fresh sample, so Retry on $`\mathsf{F}_{\mathsf{a}}`$ is entered with probability at most $\mathsf{p}$, and never if $\mathsf{a}$ is not possible. Apply Lemma 8, where a try costs one run, plus the rest of $\mathsf{E}$ if $\mathrm{ix}=\mathsf{a}$. Average over $`O_{-\mathsf{a}}`$ and sum over $\mathsf{a}$, using $`\sum_{\mathsf{a}}1(\mathrm{ix}=\mathsf{a})\le 1`$. ∎

Now suppose that the extractor has found a loose opening that passed the height test. It reruns everything with new test challenges until it finds a bad opening again. If the second differs from the first, it has what it wants: each is built from quotients $(z-z')/(c-c')$ with $z$ and $z'$ tight, so cross-multiplying gives a kernel vector for Lemma 2. And a prover that keeps giving the same loose opening passes under very few challenges, so it was very unlikely to pass the first time. In the last lemma, $\varsigma$ plays the part of the opening.

**Lemma 10 (fixing).** Let the answers of $\mathsf{E}$ have a part $\varsigma$ in a countable set. Suppose that for all $\mathsf{a}$, $`O_{-\mathsf{a}}`$ and $\varsigma$ there is a set $\mathrm{Bad}$ of contents, of mass at most $\varepsilon$, that holds the content of $\mathsf{a}$ whenever $`\mathsf{F}_{\mathsf{a}}`$ answers $\varsigma$. After an answer $\varsigma$ of $\mathsf{E}(O)$, run $\mathrm{Retry}(\text{all},0)$ on $`\mathsf{F}_{\mathrm{ix}}`$ to get $\varsigma'$. Then $\Pr[\text{entered},\varsigma'=\varsigma]\le(Q+1)\varepsilon$.

*Proof.* Fix a possible $\mathsf{a}$ and $`O_{-\mathsf{a}}`$ with $\mathsf{p}>0$. Let $\mathsf{m}$ be the distribution of $\varsigma$ given that $`\mathsf{F}_{\mathsf{a}}`$ answers, and let $`\varsigma^{*}`$ be a point of largest mass. The returned $\varsigma'$ has distribution $\mathsf{m}$ and is independent of the first answer. So the probability is at most

```math
\mathsf{p}\sum_{\varsigma}\mathsf{m}(\varsigma)^2\le\mathsf{p}\,\mathsf{m}(\varsigma^{*})=\Pr[\mathsf{F}_{\mathsf{a}}\text{ answers }\varsigma^{*}]\le\varepsilon.
```

Sum over the possible blocks. ∎

## E. Knowledge soundness

We now extract an opening for every input of an accepted tree. The extractor starts from the root's witness and works down. At each node it redraws one coordinate of the fold challenge at a time and divides, which gives a fraction for each piece. Then it simply checks whether each input's opening is tight and meets its claims. If so, that opening serves as the witness one level down. If not, it redraws the test challenge until it finds a second bad opening, as in Lemma 10.

Call a $\rho$-solution or a collision of $h$ a *win*. Put $k'=k(1+\kappa_c)$, which is barely more than the digit count, and let $\kappa=\varepsilon_1+k\kappa_c$ be the error per query and input. In P1, with $k=2$ and $n\le 4096$, we have $`\kappa<2^{-129.9}`$.

**Theorem 1 (knowledge soundness).** Let $\mathsf{P}$ be a prover in the tree game.

(a) *The whole tree.* There is an extractor that first runs $\mathsf{P}^O$, makes at most $`2(Q+2)\sum_{\ell=1}^L(f(1+k'))^{\ell}`$ runs in expectation, and calls lattice reduction at most once. With probability at least $\Pr[\text{accept}]-\mathsf{N}(Q+1)\kappa$, it outputs either a win or, for every input of the first run's tree, a witness of the extracted relation, late openings included.

(b) *One path.* For a fixed path of length $\ell$, the same holds for those inputs along it that exist, with loss $\ell(Q+1)\kappa$ and at most $(2+1/k')(1+k')^{\ell}(Q+2)$ expected runs. If the prover's output names the path, replace $Q$ by $fQ$.

For $f=k=2$ and $L\kappa_c\le 1/4$, the two bounds on runs are below $3\cdot 6^L(Q+2)$ and $3\cdot 3^L(Q+2)$.

*Proof.* We write every node on the column side.

*Path extractors.* For each path $\pi$, an algorithm $\mathsf{E}^{\pi}(O)$ looks for a witness at that position. At the root, $\mathsf{E}^{\emptyset}(O)$ runs the prover and the verifier, and on acceptance answers with the root's witness. Further down, $\mathsf{E}^{\pi i}(O)$ first runs $\mathsf{E}^{\pi}(O)$. It fails if that fails, or if node $\pi$ or its input $i$ is absent from the first run, and it passes a collision on. Otherwise it holds a witness $z$ for the output of node $\pi$, and takes the following *step*.

For each digit $j$ it runs Retry as in Lemma 9, with $\mathsf{E}=\mathsf{E}^{\pi}$ and with $\mathrm{ix}$ the coordinate $(i,j)$ of the node's fold entry. The useful contents are $`\mathcal{G}=\mathcal{C}\setminus\{c_{ij}\}`$, and the abort rate is $1/|\mathcal{C}|$. If the returned try gives a collision, that is the answer. If its messages $(m_1,m_2)$ at $\pi$ differ from the first run's, they give a collision too, since both runs were accepted and have equal digests. Otherwise the try gives a witness $z'$ at some $`c'_{ij}`$, and we put

```math
W_{ij}=\frac{z-z'}{c_{ij}-c'_{ij}},\qquad W_i=\sum_j\theta^jW_{ij}.
```

The step ends by testing $W_i$ against the extracted relation of input $i$, under the oracle $O$. If the relation holds, the answer is $W_i$. Otherwise we call the input *false*, and the algorithm fails.

So every $z$ and $z'$ above is in the extracted relation for the output of node $\pi$ in its own run. At the root this is Lemma 1(i). Below the root, the witness was tested for an input that the verifier found equal to that output.

*Opening.* The two runs share $m_1$, $m_2$, $`\psi^{*}`$ and all other coordinates of the fold challenge. So $`A(z-z')=(c_{ij}-c'_{ij})U_{ij}`$. Also $`(z-z')\psi^{*}=(c_{ij}-c'_{ij})v_{ij}`$, and this holds in $K$, because claims are never reduced modulo $q$. The difference $`c_{ij}-c'_{ij}`$ is a unit of $`R_{(q)}`$. Hence $`W_{ij}`$ is over $`R_{(q)}`$, with $`A(W_{ij})=U_{ij}`$ and $`W_{ij}\psi^{*}=v_{ij}`$. Summing over the digits gives $A(W_i)=U_i$, and $`W_i\psi^{*}=v_i`$ in $K$.

*Cost.* By Lemma 9, a step aborts with probability at most $k(Q+1)\kappa_c$. Let $`\mathsf{t}_{\ell}`$ be the expected number of runs of a path extractor at depth $\ell$, and put $`\mathsf{T}_{\ell}=\mathsf{t}_{\ell}+Q+1`$. The same lemma gives $`\mathsf{T}_{\ell}\le(1+k')\mathsf{T}_{\ell-1}`$, with $`\mathsf{T}_0=Q+2`$. So the factor $Q$ is paid once, and each level adds only a factor $1+k'$.

*Walk.* The full extractor walks the tree of its first run from the root, and takes the steps for all inputs of a node from that node's witness. It stops at a collision, an abort or a false input. Along each path this is a run of $\mathsf{E}^{\pi i}(O)$, possibly stopped early.

*False inputs.* Let $\tilde{\mathsf{E}}^{\pi i}$ act as $\mathsf{E}^{\pi i}$ but answer only if the input is false. Its answer is $`\varsigma=(m_1,(W_{ij})_j)`$, with the witnesses and challenges behind each quotient kept beside it. At a false input the extractor runs the Retry of Lemma 10 for this algorithm, with $\mathrm{ix}$ the first entry $(\mathrm{id},1,d_1)$ of node $\pi$. This costs at most $`\mathsf{T}_{|\pi i|}`$ runs and returns a second answer $\varsigma'$.

Suppose that $\varsigma'\ne\varsigma$. If $`m'_1\ne m_1`$, we have a collision. Otherwise some piece has two different openings, $`W_{ij}=(z_1-z_2)/\bar{c}`$ and $`W'_{ij}=(z_3-z_4)/\bar{c}'`$, where $\bar{c}$ and $\bar{c}'$ are differences of challenges. Both open $`U_{ij}`$, so

```math
x=\bar{c}'(z_1-z_2)-\bar{c}(z_3-z_4)
```

is a kernel vector. All four $z_l$ are tight at the scale $b$ of $\mathrm{id}$. Lemma 2 applies with $`E_{\mathrm{v}}^2=b^2(|\bar{c}_{\mathrm{v}}|^2+|\bar{c}'_{\mathrm{v}}|^2)`$, whose mean is at most $8wb^2$, and gives a $\rho$-solution. This is why the radius is free of depth: $x$ is built from witnesses that were checked to be tight, however they were obtained.

It remains to bound the probability that $\varsigma'=\varsigma$. The child's $\psi_i$ is an entry of lower level, so it lies in $`O_{-\mathsf{a}}`$. Hence $\varsigma$ and $`O_{-\mathsf{a}}`$ determine the first clause of the relation that fails. By rule 4 it is never $A(W_i)=U_i$, and each other clause confines $`\psi^{*}`$ to a bad set of Lemma 5.

- If $W_i$ is loose, then $`W_i\psi^{*}=v_i`$ is nonetheless integral, of norm at most $\eta_i\le\tau b_i/2$. This is event (i).
- If the old claim is off by $\delta=\psi_i^{\top}W_i-u_i\ne 0$, the switch check gives $`\delta\psi^{*}=\psi_i^{\top}v_i-u_i\psi^{*}=0`$. This is event (ii).
- If $W_i$ is tight and a late opening is off by $\delta=e^{\top}(W_i\bmod\mathfrak{a})-u'\ne 0$, reduce $`W_i\psi^{*}=v_i`$ modulo $\mathfrak{a}$ to get $`\delta\psi^{*}=e^{\top}v_i-u'\psi^{*}=0`$. This is event (iii).

So Lemma 10 bounds the probability by $(Q+1)\varepsilon_1$ for each input position.

*Totals.* In (a), each of the $f^{\ell}$ positions at depth $\ell$ costs at most $`2\mathsf{T}_{\ell}`$. In (b) the cost is at most $`\mathsf{T}_{\ell}+\sum_{l\le\ell}\mathsf{T}_l`$.

If the prover names the path, index the nodes by their depth along it, and let $\mathrm{ix}$ carry the named child $i$. In a step it is the coordinate $(i,j)$. At a false input it is the pair of the entry and $i$, and a line fails unless both agree. So a returned answer concerns the same input. Each entry that is read accounts for $f$ values of $\mathrm{ix}$, so at most $fQ+1$ are possible, and the proofs of Lemmas 9 and 10 hold with $fQ$ in place of $Q$. ∎

The proof uses no bound on a single $`v_{ij}`$, and no randomness in the old $\psi_i$. The length caps only keep sizes polynomial.

Lean proves the identities of the part *Opening* (`fold_column_diff`, `recompose_switch`), and that $x$ is a kernel vector (`cross_kernel`). A nonzero integral multiple of $x$ whose coefficients are below $q$ stays nonzero modulo $q$ and in the kernel (`short_multiple_solves`), but the bound of Lemma 2 on the shortest multiple is on paper only. Lean also bounds the probability that a false late opening passes, for a witness fixed before $`\psi^{*}`$ and given the class masses (`merge_soundness`).

The extracted openings are also consistent. Two positions with the same commitment and identifier get equal witnesses, or else binding gives a solution of norm at most $\gamma bB^{2/d}$, provided that this is below $q$. For the narrow parameters and $\gamma=2^{2.5}$ it is $2^{5.54}\beta$, and only here does the scale of a fresh instance enter a Module-SIS bound. So an instance commits to one matrix modulo every rough ideal at once. A protocol over $R/\mathfrak{a}$ that ends in late openings would keep its own challenges and transcript, and we leave its composition with the merge open.

**A bound by levels.** In Theorem 1(a), $f$ and $k$ are the largest in the table, so one wide merge sets them for every level. Suppose that merges of level $\lambda$ have arity at most $`f_{\lambda}`$ and at most $`k_{\lambda}`$ digits, and put $`k'_{\lambda}=k_{\lambda}(1+\kappa_c)`$. Then (a) also holds with $`2(Q+2)\prod_{\lambda=1}^L(1+f_{\lambda}(1+k'_{\lambda}))`$ runs, and with $`\prod_{\lambda=1}^L(1+f_{\lambda})`$ in place of $\mathsf{N}$. To see this, let each path extractor also fix the levels of the nodes on its path, and fail in a run where they differ. Levels fall along a path, so they form a subset of $`\{1,\ldots,L\}`$, and the products sum the cost and the number of positions over all subsets.

**Turning.** Rule 2 needs each child's claim on the side opposite to its parent's. A child on the wrong side can be *turned* by passing it through a merge with one input, which Theorem 1 covers but which costs a level. Alternatively, the parent spends a third challenge and makes the switch check twice, from columns to rows and back.

In such a *turning merge*, written on the column side, a preliminary message $m_0$ holds everything that $m_1$ held but the nonce, every $`U_{ij}`$ included. Put $d_0=h(m_0)$ and $\psi'=G(\mathrm{id},0,d_0)\sim\chi^{n_1}$. Now $m_1$ holds $d_0$, a nonce, and $`u''_i=\psi^{\prime\top}M_i`$ for each child with a column-side claim $M_i\psi_i=u_i$. For such a child the verifier checks

```math
u''_i\psi_i=\psi^{\prime\top}u_i\qquad\text{and}\qquad\psi^{\prime\top}v_i=u''_i\psi^{*}.
```

**Proposition 11 (turning merges).** Theorem 1 holds with turning merges, with $(1+\epsilon)/N_0$ added to $\kappa$ and the bounds on runs multiplied by $3/2$ in (a) and by $5/3$ in (b).

*Proof.* Unless we find a collision, equal $d_1$ gives equal $m_1$, and then equal $d_0$ and $m_0$. Split the false inputs into two cases. In the first, $W_i$ is loose, a late opening or a row-side claim is false, or $`\psi^{\prime\top}W_i\ne u''_i`$. Argue as before, with $`\varsigma=(m_0,m_1,(W_{ij})_j)`$ and with $\psi'$ lying in $`O_{-\mathsf{a}}`$.

In the second, $\delta=W_i\psi_i-u_i\ne 0$ and $`\psi^{\prime\top}\delta=u''_i\psi_i-\psi^{\prime\top}u_i=0`$. Apply Lemma 10 to the entry $(\mathrm{id},0,d_0)$, with $`\varsigma=(m_0,(W_{ij})_j)`$ and the point mass of Lemma 3(ii). Since $m_0$ fixes all the commitments, a different $\varsigma$ wins as before.

Each case has its own $\tilde{\mathsf{E}}$ and costs $`\mathsf{T}_{\ell}`$. So a position costs $`3\mathsf{T}_{\ell}`$ in (a), and in (b) the factor $2+1/k'$ becomes $3+2/k'\le\frac{5}{3}(2+1/k')$. ∎

For a child that is not cut, $\psi'$ can instead be drawn along with the child's own fold challenge, which saves the third query. That is proved in Part H of [the tools for merging proofs](../short-proofs/release-absorb-proofs.md).

## F. One denominator, and quadratic claims

So far every claim has been linear, but circuits need products. To fold a quadratic claim, the extractor must read each piece modulo an ideal, and it must know that the output witness really is the sum $\sum c_jW_j$ of the extracted pieces. Binding would give that if the sum had small height. But denominators multiply in a sum, as in $1/3+1/5+1/7=71/105$, so even tight pieces would not be enough.

The remedy is to stack all the pieces into one tall matrix, and test its height. They share $`\psi^{*}`$, so the verifier already holds the product of the stack with $`\psi^{*}`$, and nothing more is sent.

Let $\mathcal{S}$ be the set of all $r$ pieces that receive a coordinate of the fold challenge. We now write them with a single index, as $M_j$, and suppose that honest pieces have $`\sum_{\mathcal{S}}\Vert M_j\Vert^2\le\beta_{\mathcal{S}}^2`$. The *stack test* is

```math
\sum_{\mathcal{S}}\Vert v_j\Vert^2\le\lfloor 11.1\tau^2\beta_{\mathcal{S}}^2\rfloor,
```

with the bound taken from the parameter table. By Lemma 6, an honest prover fails it with probability below $2^{-11}$.

Put $`b_{\mathcal{S}}^2=44.4\beta_{\mathcal{S}}^2`$, and let $`W_{\mathcal{S}}`$ be the $W_j$ stacked vertically. In this section we assume $P=2^{130}$ as in P1, $w\ge 27$, and an output scale with $`b^2\ge 12.5w\beta_{\mathcal{S}}^2`$. The narrow parameters qualify, since $1.25\cdot 27\cdot 136.81\le 68^2$. With many pieces the output scale grows as $`\beta_{\mathcal{S}}`$, and the radius grows with it.

**Lemma 12 (common denominator).** For a fixed stack that is loose at scale $`b_{\mathcal{S}}`$, the probability that all $`W_j\psi^{*}`$ are integral and pass the stack test is at most $\varepsilon_1$. Now let the stack be tight at that scale, with $A(W_j)=U_j$, and let all $c_j$ and $`c'_j`$ lie in $\mathcal{C}$.

(i) Let $r\le 680$. If $z$ is tight at scale $b$ and $A(z)=\sum c_jU_j$, then $z=\sum c_jW_j$ in $K$, or one finds a $\rho$-solution.

(ii) Let $r\le 49$. If $z$ and $z'$ are tight at scale $b$ and open $U_0+\sum c_jU_j$ and $`U_0+\sum c'_jU_j`$, then $`z-\sum c_jW_j=z'-\sum c'_jW_j`$, or one finds a $\rho$-solution.

(iii) For $e\in R^r$, we have $`\mathrm{den}(\sum e_jW_j)\supseteq\mathrm{den}\,W_{\mathcal{S}}`$ and $`|(\sum e_jW_j)_{\mathrm{v}}|\le|e_{\mathrm{v}}|\,|W_{\mathcal{S},\mathrm{v}}|`$.

*Proof.* The first sentence is Lemma 5(i), and the bound in (iii) is the Cauchy–Schwarz inequality. By (iii), any combination of the pieces counts as a single term in Lemma 2. Our assumptions give $`wb_{\mathcal{S}}^2\le 3.552b^2`$ and $\rho^2\ge 364.5\gamma^2B^{8/d}b^2$.

(i) A nonzero difference is a kernel vector with two terms. Take $`E_{\mathrm{v}}^2=b^2+|c_{\mathrm{v}}|^2b_{\mathcal{S}}^2`$, so that $E^2\le b^2(1+3.552r)$. The bound of Lemma 2 is within $\rho$ if $1+3.552r\le 364.5B^{4/d}$, and the right side is above 2,456.

(ii) Here there are three terms. Since $\Vert c-c'\Vert^2\le 4rw$, we get $E^2\le b^2(1+14.21r)$. The condition is $\frac{4}{3}(1+14.21r)\le 364.5B^{2/d}$, and the right side is above 946. ∎

As a first use, one input can skip both the digits and the fold challenge, as the running accumulator does in [Cyclo](https://eprint.iacr.org/2026/359). The output witness is then $M_0+\sum c_jM_j$.

**Theorem 2 (coefficient one).** Let input 0 enter whole and with coefficient 1, keeping its height test, and let the stack test cover the other $r\le 49$ pieces. Then Theorem 1 holds, with $k$ replaced by $r$ in the cost and error of the step to input 0.

*Proof.* The step opens all of $\mathcal{S}$ from one $z$ and puts $W_0=z-\sum c_jW_j$, so $A(W_0)=U_0$ and $`W_0\psi^{*}=v_0`$. If input 0 is false, let $`\varsigma=(m_1,W_{\mathcal{S}},W_0)`$, with $W_0$ replaced by a fixed symbol if the stack is loose. Different stacks give the kernel vector with four terms, as in Theorem 1. Equal tight stacks with different $W_0$ win by Lemma 12(ii). The bad set is that of the first sentence of Lemma 12 for a loose stack, and that of Theorem 1 otherwise. ∎

Along a path through input 0 the extractor's cost grows as $(r+1)^L$. The norm of that input grows too, so merges with digits are still needed from time to time.

**Quadratic claims.** A fresh input will claim that many quadratic forms vanish on its witness. The first round compresses these claims into one, about a random combination of the forms. The value of a quadratic form at $\sum c_jM_j$ is a quadratic polynomial in $c$, so the prover sends its coefficients, and the verifier evaluates it to get the output's claim. Inputs from earlier merges carry claims about different combinations, and for them the first round moves all claims to a common one.

The table fixes three things for the whole tree: a rough ideal $\mathfrak{a}$, a subring $\mathbb{F}\subseteq R/\mathfrak{a}$ that is a field and contains $\mathcal{C}\bmod\mathfrak{a}$, and $\mathbb{F}$-bilinear forms $`\mathsf{B}_l`$ on $(R/\mathfrak{a})^{n_1\times n_2}$ with values in $\mathbb{F}$, indexed by $`l\in\{0,1\}^m`$. Let $`\mu_{\mathbb{F}}`$ be the largest probability of any value of $c\bmod\mathfrak{a}$, for $c$ uniform in $\mathcal{C}$. For $t\in\mathbb{F}^m$ put

```math
\mathsf{B}_t=\sum_l\mathrm{eq}(t,l)\mathsf{B}_l,\qquad\mathrm{eq}(t,l)=\prod_i(t_il_i+(1-t_i)(1-l_i)),
```

and $`\mathsf{Q}_t(M)=\mathsf{B}_t(M,M)`$, with $M$ read modulo $\mathfrak{a}$. A fresh instance claims that $`\mathsf{B}_l(M,M)=0`$ for all $l$. Any other instance also holds a pair $(t,y)$, and claims that $`\mathsf{Q}_t(M)=y`$.

The inputs of a merge are now either all fresh, or none of them is. The merge makes the stack test on all $r\le 680$ pieces, those of cut inputs included. Its first round brings each input to a claim $`\mathsf{Q}_{t^{*}}(M_i)=y_i^{*}`$ at a common point $`t^{*}`$.

- *Fresh inputs.* The first entry also holds a uniform $`t^{*}\in\mathbb{F}^m`$. Put $`y_i^{*}=0`$ and $D=m$.
- *Other inputs.* Fix distinct $\zeta_i\in\mathbb{F}$, and let $t(Z)$ be the vector of polynomials of degree below $f$ with $t(\zeta_i)=t_i$. The message $m_1$ also holds the polynomials $`F_i(Z)=\mathsf{Q}_{t(Z)}(M_i)`$, encoded with degree at most $D=(f-1)m$, and the verifier checks $F_i(\zeta_i)=y_i$. The first entry also holds a uniform $\alpha\in\mathbb{F}$. Put $`t^{*}=t(\alpha)`$ and $`y_i^{*}=F_i(\alpha)`$.

The message $m_2$ also holds the coefficients, about $r^2/2$ of them:

```math
g_{jj}=\mathsf{B}_{t^{*}}(M_j,M_j),\qquad g_{jj'}=\mathsf{B}_{t^{*}}(M_j,M_{j'})+\mathsf{B}_{t^{*}}(M_{j'},M_j)\quad\text{for }j<j'.
```

For each input $i$ the verifier checks $`\sum_{j\le j'}\theta^{j+j'}g_{jj'}=y_i^{*}`$, where $j$ and $j'$ number the digits of that input. The output holds $`(t^{*},\sum_{j\le j'}c_jc_{j'}g_{jj'})`$, with the sum over all pieces.

**Theorem 3 (quadratic claims).** The checks over $\mathbb{F}$ are perfectly complete. Theorem 1 holds with quadratic claims in both relations, with

```math
\kappa=\max(\varepsilon_1,D/|\mathbb{F}|)+2\mu_{\mathbb{F}}+r\kappa_c
```

for the largest $D$ and $r$, and with the bounds on runs multiplied by $2(r+1)$.

*Proof.* Completeness is bilinearity, since $c_j$ and $\theta$ act as scalars of $\mathbb{F}$. The path extractors are unchanged, except that they also test the quadratic claim. At a false input, open the remaining pieces from the same $z$. If the stack is tight, let $\hat{g}$ be the true coefficients, computed from $`W_{\mathcal{S}}`$. At depth $\ell$ this costs at most $`(1+r(1+\kappa_c))\mathsf{T}_{\ell-1}`$ runs, and so does each of the two uses of Retry below, each with an $\tilde{\mathsf{E}}$ that answers only in its own cases. Take the first case that applies.

1. The stack is loose, or a clause of Theorem 1 is false.
2. $z\ne\sum c_jW_j$. Then Lemma 12(i) wins.
3. $g\ne\hat{g}$. Since $z$ is in the relation, $`\sum c_jc_{j'}g_{jj'}=\mathsf{Q}_{t^{*}}(z)=\sum c_jc_{j'}\hat{g}_{jj'}`$.
4. $g=\hat{g}$. Then $`\mathsf{Q}_{t^{*}}(W_i)=y_i^{*}`$, although the input's quadratic claim is false.

For cases 1 and 4, apply Lemma 10 to the first entry with $`\varsigma=(m_1,W_{\mathcal{S}})`$, which decides whether case 1 applies. In case 1 the bad set has mass at most $\varepsilon_1$. In case 4 a nonzero polynomial of degree at most $D$ vanishes at the challenge. For a fresh input it is $`t\mapsto\mathsf{Q}_t(W_i)`$, and otherwise it is $`F_i(Z)-\mathsf{Q}_{t(Z)}(W_i)`$, which is nonzero at $\zeta_i$.

For case 3, apply Lemma 10 to the whole fold entry with $`\varsigma=(m_1,m_2,W_{\mathcal{S}})`$. Now $`t^{*}`$ is fixed by $m_1$ and $`O_{-\mathsf{a}}`$, and a nonzero polynomial of degree 2 vanishes at $c\bmod\mathfrak{a}$.

Both polynomials fall under the Schwartz–Zippel lemma: at independent variables with point masses at most $\mu'$, a nonzero polynomial of total degree $D'$ vanishes with probability at most $D'\mu'$. Two different values of $\varsigma$ win as before. ∎

The forms are homogeneous, so a constant wire and public inputs need one late opening for each fresh input. The theorem has $\mathfrak{a}$ and the forms fixed by the table, and says nothing of a prover who picks them after $`t^{*}`$. To join an accumulator, a fresh input first passes through a merge of its own, or the parent spends a third challenge.

**Suitable fold challenges.** Theorem 3 needs $`\mu_{\mathbb{F}}`$ to be small, and we know two ways to keep all challenges distinct modulo $\mathfrak{a}$. The first is to take a prime $\mathfrak{a}$ of norm above $(2\sqrt{w})^d$, which can contain no nonzero difference of challenges. Each ring element then carries one wire of the circuit, over a very large field.

The second works over prime fields, including the two 255-bit Pasta fields that Zcash uses. Let $p\equiv 1\bmod 64$ be a prime above $54^{32}$, and let $\omega^{32}=-1$ modulo $p$. Put $Y=X^8$, $\mathfrak{a}=(p,Y-\omega)$ and $`\mathbb{F}=\mathbb{F}_p`$, so that a ring element carries eight wires. Take $`\mathcal{C}=\{c\in\mathbb{Z}[Y]:\Vert c\Vert\le 27\}`$, and $q\equiv 5\bmod 8$ with $q>54^2$. A difference of challenges has algebraic norm at most $`54^{32}<p`$ in $\mathbb{Z}[Y]$, so it stays nonzero modulo $\mathfrak{a}$. In $R$ its norm is at most $`54^{256}<q^{128}`$, so it avoids both slots of $q$.

An [exact count](../../code/recursion/two-call-lattice-merge/parameters.py) gives $`\mu_{\mathbb{F}}=1/|\mathcal{C}|=2^{-134.3}`$. So about 55 pieces still keep $\kappa\le 2^{-128}$, while 680 give $2^{-124.9}$. These challenges are longer, with $w=729$, and $q$ has 2 slots, so the factor $2^{8.67}$ in the radius and our timings do not carry over. Whether $`\mu_{\mathbb{F}}`$ is small for the ternary challenges of Section C and a prime $p$ that splits is open.

## G. Tensor tests

The vector $v$ has $n_1$ ring elements, and such vectors make up most of a record. Contracting the other index too, as $y=\psi_1^{\top}M\psi_2$, would leave a single element. More generally, we can view the witness as a tensor with $\mu$ indices and contract each with its own Gaussian vector, which we call a *layer*. Does a short integral $y$ still bound the height?

It does, a little less well, because each layer gives a bad witness another chance. Over the integers, $\psi_1/3$ is an integer about one time in three, but $\psi_1\psi_2/3$ about five times in nine. Think of each layer as canceling a geometrically distributed power of each prime in the denominator, and as scaling the squared size at each place by an exponentially distributed factor. The function $`\Phi_{\mu}`$ below is the weighted probability of passing in that picture. Lemma 13 shows that it bounds the real test, and Lemma 14 turns it back into a height.

For a prime $\mathfrak{p}$, let $`\mathsf{G}_1,\mathsf{G}_2,\ldots`$ be independent copies of a geometric variable with $\Pr[\mathsf{G}\ge j]=\mathrm{N}\mathfrak{p}^{-j}$, and put $`\phi_{\mu,\mathfrak{p}}(e)=\Pr[\mathsf{G}_1+\ldots+\mathsf{G}_{\mu}\ge e]`$. Let $`F_{\mu}(z)=\mathbb{E}\exp(-z\xi_1\cdots\xi_{\mu})`$, for independent standard exponential $\xi_i$. For $t>0$ put

```math
\Phi_{\mu}(W)=\prod_{\mathfrak{p}}\phi_{\mu,\mathfrak{p}}(e_{\mathfrak{p}}(W))\prod_{\mathrm{v}}F_{\mu}(\tau^{2\mu}|W_{\mathrm{v}}|^2/t^2).
```

With no layer left, $`\Phi_0(y)=1(y\text{ integral})\exp(-\sum|y_{\mathrm{v}}|^2/t^2)`$ is the weight of Lemma 4. With one, $`\Phi_1=1/H_{t/\tau}`$.

**Lemma 13 (one layer at a time).** For $\mu\ge 1$ and $\psi\sim\chi^n$, we have $`\mathbb{E}\,\Phi_{\mu-1}(y_0+\psi^{\top}W)\le(1+\epsilon)^n(\Phi_{\mu}(W)+1/N_0)`$. So if $y$ is the contraction of a fixed tensor $W$ with independent $\psi_i\sim\chi^{n_i}$ for $i\le\mu$, then

```math
\Pr[y\text{ integral},\Vert y\Vert\le\eta]\le\mathrm{e}^{d\eta^2/2t^2}(1+\epsilon)^{\sum n_i}(\Phi_{\mu}(W)+\mu/N_0).
```

*Proof.* We write $`\Phi_{\mu-1}`$ as an average of the weights of Lemma 4. Only the finitely many primes dividing $`\mathrm{den}\,W\cdot\mathrm{den}\,y_0`$ can divide the denominator of $y'=y_0+\psi^{\top}W$. For each of them draw an independent sum $`g_{\mathfrak{p}}`$ of $\mu-1$ geometric variables, and put $`J=\prod\mathfrak{p}^{g_{\mathfrak{p}}}`$. For each place draw $`t_{\mathrm{v}}=\xi_{1,\mathrm{v}}\cdots\xi_{\mu-1,\mathrm{v}}\tau^{2\mu-2}/t^2`$. Since $Jy'$ is integral exactly if $`g_{\mathfrak{p}}\ge e_{\mathfrak{p}}(y')`$ for all $\mathfrak{p}$,

```math
\Phi_{\mu-1}(y')=\mathbb{E}_{J,(t_{\mathrm{v}})}\Big[1(Jy'\text{ integral})\,\mathrm{e}^{-\sum t_{\mathrm{v}}|y'_{\mathrm{v}}|^2}\Big].
```

Exchange expectations, apply Lemma 4, and use $1/\min(\mathsf{h},N_0)\le 1/\mathsf{h}+1/N_0$. The term $1/\mathsf{h}$ supplies one more variable of each kind. Indeed $`\mathrm{den}(JW)=\prod\mathfrak{p}^{\max(0,e_{\mathfrak{p}}-g_{\mathfrak{p}})}`$, while $\mathrm{N}\mathfrak{p}^{-\max(0,e-g)}=\Pr[\mathsf{G}\ge e-g]$ and $`1/(1+z)=\mathbb{E}\,\mathrm{e}^{-z\xi}`$. So $`\mathbb{E}[1/\mathsf{h}]=\Phi_{\mu}(W)`$.

For the second claim, contract one index at a time, noting that $\Phi$ depends only on the list of entries. On the event, $\Phi_0(y)\ge\mathrm{e}^{-d\eta^2/2t^2}$. ∎

In the next lemma, the real numbers $\varkappa$ and $m$ are free parameters that we tune to make the radius small.

**Lemma 14 (back to the height).** Let $b_0=t/\tau^{\mu}$, $P_1\ge 1$, $B'=P_1\mathrm{e}^{d\eta^2/2t^2}$ and $N_0\ge\mu B'$. For $\varkappa>0$ and $m\ge 1$ with $\mu^m\le 7681^{m-1}$, put

```math
\ln B_{\mu}=m\ln B'+\sup_{e\ge 0}\big(e\ln 2+m\ln\phi_{\mu,\mathfrak{p}_2}(e)\big)+\frac{d}{2}\sup_{z\ge 0}\big(\ln(1+\varkappa z)+m\ln F_{\mu}(z)\big).
```

If $`H_b(W)>B_{\mu}`$ at the scale $b=b_0/\sqrt{\varkappa}$, or if a prime of norm above $\mu P_1$ divides $`\mathrm{den}\,W`$, then the event of Lemma 13 has probability at most $2(1+\epsilon)^{\sum n_i}/P_1$.

*Proof.* If $`\Phi_{\mu}(W)<1/B'`$, Lemma 13 gives the bound. Otherwise add $`m\ln(B'\Phi_{\mu}(W))\ge 0`$ to $`\ln H_b(W)=\sum e_{\mathfrak{p}}\ln\mathrm{N}\mathfrak{p}+\sum\ln(1+\varkappa z_{\mathrm{v}})`$, where $`z_{\mathrm{v}}=|W_{\mathrm{v}}|^2/b_0^2`$. The two suprema bound the terms of $`\mathfrak{p}_2`$ and of the places, which leaves the odd primes.

A sum of $\mu$ geometric variables counts the successes, at rate $1/\mathrm{N}\mathfrak{p}$, before the $\mu$-th failure. After any success, another occurs with probability at most $\phi(1)\le\mu/\mathrm{N}\mathfrak{p}$. So $\phi(e)\le(\mu/\mathrm{N}\mathfrak{p})^e$, and the term of an odd prime is at most $e\ln(\mu^m/\mathrm{N}\mathfrak{p}^{m-1})\le 0$. Hence $`H_b(W)\le B_{\mu}`$.

For the large prime, let $t\to\infty$ in Lemma 13, and use $`\Phi_{\mu}\le\mu/\mathrm{N}\mathfrak{p}<1/P_1`$. ∎

For $\mu\ge 2$ the test no longer implies $`\mathrm{N}(\mathrm{den}\,W)\le P_1`$. The layers must also be independent, since with $\psi_1=\psi_2$ every antisymmetric $W$ gives $y=0$.

Each extra layer costs about one bit of radius. The table below takes $P_1=2^{131}$ and $\eta^2=2.5\tau^{2\mu}\beta^2$. [We evaluate the suprema](../../code/recursion/two-call-lattice-merge/parameters.py) numerically, on a grid. For $\mu\ge 2$ we round $b$ and $`B_{\mu}`$ up, and the last column is Section C's formula for $\rho$ at their unrounded values.

| Layers $\mu$ | $b_0/\beta$, $\varkappa$, $m$ | $b/\beta$ | $`\log_2B_{\mu}`$ | $\log_2(\rho/\beta)$ at $\gamma=2^{2.5}$ |
| --- | --- | --- | --- | --- |
| 1 (Lemma 5) | not used | 3.16 | 176.2 | 11.17 |
| 2 | 3.60, 0.545, 1.26 | 4.88 | 211 | 12.34 |
| 3 | 3.76, 0.297, 1.46 | 6.90 | 241 | 13.30 |
| 4 | 3.93, 0.149, 1.60 | 10.19 | 261 | 14.17 |

These figures are for layers drawn together, as one challenge. If they come in separate rounds, each round needs a small error of its own. By Markov's inequality on the first claim of Lemma 13, each further round then multiplies $B'$ by $P$. Two such layers cost 3.6 bits more than one, and need $s\ge 18.2$.

Here is a merge that uses two layers on fresh inputs, with the constants of the table's second row.

**Corollary 15 (one short element per fresh input).** Let a merge with $k=1$ take $f\le 1024$ fresh inputs without late openings. Its first entry is $(\psi_1,\psi_2)\sim\chi^{n_1}\times\chi^{n_2}$. The prover sends $y_i=\psi_1^{\top}M_i\psi_2$, the verifier tests $\Vert y_i\Vert^2\le 46\tau^4\beta^2$, and the output claims $\psi_1^{\top}M\psi_2=y$, for $y=\sum c_iy_i$. A column-side parent puts $u=\psi_1^{\top}M$ in $m_1$, checks $u\psi_2=y$, and treats $(\psi_1,u)$ as a row claim.

Then Theorem 1 holds in P1, with $\varepsilon_1=(1+\epsilon)^{n_1+n_2}2^{-130}$ and, for these inputs, with the relation $A(W)=U$ and $`H_{21\beta}(W)\le 2^{211}`$. An honest prover passes all the tests with probability at least $1/2$.

*Proof.* At the parent, extract for the claim $\psi_1^{\top}W=u$, which implies the scalar claim. Opening gives $\psi_1^{\top}W_i\psi_2=y_i$ in $K$. The bad set is that of Lemma 14 for $\mu=2$, with the scales multiplied by $\sqrt{46/2.5}$. For an honest prover, two uses of Lemma 6 bound the sixth moment of $\Vert y_i\Vert^2/(\tau^4\beta^2)$ by $(7^7\mathrm{e}^{-6})^2$. So each test fails with probability at most $`(7^7\mathrm{e}^{-6})^2/46^6<1/2048`$. ∎

These openings need not be tight, since the relation bounds $`\mathrm{N}(\mathrm{den}\,W)`$ only by $2^{211}$. They can be read modulo $q$, a Pasta prime, or any ideal whose primes have norm above $2^{211}$. For an ideal $\mathfrak{a}$ of the table whose primes have norm above $2^{132}$, the relation may also ask that $`\mathrm{den}\,W+\mathfrak{a}=R`$, and Lemma 14 gives the same error.

Late openings are left out because their check needs the whole vector $v_i$. If such inputs are themselves outputs of a fold that an extractor must undo, the radius there is $2^{14.4}\beta$, against $2^{12.2}\beta$ under the wide merge of Lemma 7(ii).

## H. What an extracted opening means

An application would like to read the committed matrix as integers. It can do so for an entry that is known to be small modulo a large ideal, because modulo such an ideal, a fraction of small height is congruent to a small integer only if it equals that integer.

**Lemma 16 (local exactness).** Let $H_b(W)\le B$ and $`\mathrm{den}\,W+\mathfrak{a}=R`$, and let an entry $W_l$ reduce to $x\in R$ modulo $\mathfrak{a}$. If $\mathrm{N}\mathfrak{a}>B(b^2+\Vert x\Vert^2)^{d/2}$, then $W_l=x$.

*Proof.* For $`a\in\mathrm{den}\,W`$, the element $a(W_l-x)$ is integral and reduces to 0, so the ideal $`\mathrm{den}\,W\cdot(W_l-x)`$ lies in $\mathfrak{a}$. If it is nonzero, then $`\mathrm{N}\mathfrak{a}\le\mathrm{N}(\mathrm{den}\,W)\prod|W_{l,\mathrm{v}}-x_{\mathrm{v}}|^2`$. By Cauchy–Schwarz, $`|W_{l,\mathrm{v}}-x_{\mathrm{v}}|^2\le(1+|W_{\mathrm{v}}|^2/b^2)(b^2+|x_{\mathrm{v}}|^2)`$, and the inequality of means gives $\mathrm{N}\mathfrak{a}\le B(b^2+\Vert x\Vert^2)^{d/2}$. ∎

Lean proves this lemma for every totally complex number field (`local_exactness`), and a squared form of it for every number field (`local_exactness_sq`).

At $N=2^{16}$ and for small $x$, it is enough that $\mathrm{N}\mathfrak{a}^{1/d}>2^{16.5}$, or $2^{17.6}$ under a wide parent. Our 40-bit $q$ is far above that. So an entry that is proved short modulo $q$ by other means is exact, whatever the other entries are. The ideal $(p,X^8-\omega)$ of Section F, for a Pasta prime $p$, has norm $p^8$, so $\mathrm{N}\mathfrak{a}^{1/d}=p^{1/32}\approx 2^{7.9}$ and the lemma does not apply to it.

Without such a proof, an entry need not be integral. A cheating prover gets the following fraction through our merge after a few tries. In [our tests](../../code/recursion/two-call-lattice-merge/tests.out) its two rounds pass at rates 0.26 and 0.52 over 200 merges, close to the $1/4$ and $1/2$ of integrality in the proof below.

**Proposition 17 (integer readings are unsound).** In the narrow merge with ternary challenges and $N\ge 2^{16}$, let $\mathsf{e}$ be the matrix whose first entry is 1 and whose others are 0, and let $W=(1+13X)\mathsf{e}/(1-X^2)$. Merge the fresh instance with commitment $A(W)$ with any valid fresh sibling of norm at most $17\sqrt{N}$. The prover passes the two rounds with probabilities at least 0.22 and 0.27. Yet the first entry of $W\bmod q$ has coefficients $(q+1)/2$ and $(q+13)/2$, and an integral opening of norm at most $b$ would give a $\gamma bB^{2/d}$-solution.

*Proof.* The fraction $1/(1-X^2)=\frac{1}{2}(1+X^2+\ldots+X^{d-2})$ has squared norm 32. So $W$ has coefficients $1/2$ and $13/2$, and $\Vert W\Vert^2=5440$. Since $1+X$ has algebraic norm 2, we have $`(1-X^2)=\mathfrak{p}_2^2`$, and since $1+13X\equiv 1+X\bmod 2$, we have $`\mathrm{den}\,W=\mathfrak{p}_2`$. So $W$ is tight, and binding gives the last claim.

The prover uses the pieces $W_0=\mathsf{e}/(1-X^2)$ and $W_1=XW_0$. Both $`W_j\psi^{*}`$ are integral if $`\psi_1^{*}\in\mathfrak{p}_2^2`$, which has probability at least $1/4$ by Lemma 3(ii). The height tests fail with probability at most $`(5440+17^2N)/(2.5\cdot 68^2N)<0.026`$.

The folded witness is integral if $`c_0+Xc_1\in\mathfrak{p}_2^2`$. Modulo $`\mathfrak{p}_2^2`$ we have $2\equiv 0$ and $X^2\equiv 1$, so a challenge of odd weight is 1 or $X$. The map $c\mapsto Xc$ permutes $\mathcal{C}$ and swaps the two, so the probability is $1/2$. The output cap fails with probability at most $`27(64+36N+(23/13)^2N)/(68^2N)<0.229`$. ∎

So the merge enforces no ranges, no sums of coefficients over $\mathbb{Z}$ and no reading modulo 2. An application must read its values in $R/\mathfrak{a}$, for a rough $\mathfrak{a}$, and enforce ranges by constraints there.

## I. Parameters and costs

**Radius and rank.** In P1, the formula of Section C reads

```math
\log_2(\rho/\beta)=\log_2\gamma+0.38+3.88+2.75+\log_2(b/\beta).
```

The three constants come from $k_4$, from the differences of challenges, and from the four heights. By the core-SVP estimate, binding at radius $\rho$ against BKZ block size 638, as for ML-DSA-65, takes a commitment of $60.8(\log_2\rho)^2$ bits ([lattice sizes](../../conventions.md#lattices)). We take the least module rank that reaches this, so most entries below have some margin. Our prototype has $q=2^{40}-687$, with 8 slots, and $s=16.2$. Each unit of rank then costs 1,280 bytes.

The last three columns give [our computed values](../../code/recursion/two-call-lattice-merge/parameters.py) of $\log_2\rho$, with the module rank in parentheses. A row that names no slide reduction takes $\gamma=2^{2.5}$.

| | $\log_2(\rho/\beta)$ | $N=2^{16}$ | $N=2^{18}$ | $N=2^{20}$ |
| --- | --- | --- | --- | --- |
| Narrow merges | 11.17 | 25.3 (4) | 26.3 (5) | 27.3 (5) |
| The same, slide reduction with block size 128 | 12.75 | 26.8 (5) | 27.8 (5) | 28.8 (5) |
| The same, slide reduction with block size 64 | 15.11 | 29.2 (6) | 30.2 (6) | 31.2 (6) |
| The same, slide reduction with block size 32 | 18.42 | 32.5 (7) | 33.5 (7) | 34.5 (8) |
| Narrow levels that admit a wide parent | 12.24 | 26.3 (5) | 27.3 (5) | 28.3 (5) |
| Challenges for profile P2 | 13.78 | 29.0 (5) | 30.0 (6) | 31.0 (6) |

A wide parent has a looser height test, which adds 1.1 bits at the levels below it. But its own output has a larger cap, and that sets $`b_{\mathrm{max}}`$. At $N=2^{16}$, a wide merge of 64 to 1,024 inputs has $\log_2\rho=30.8$ to 32.8, and rank 6 to 7.

Profile P2 aims at an error of about $2^{-256}$ per input and query. Its row takes $P=2^{260}$, $s\ge 18.4$, $w=60$, $\theta=17$ and $\beta=151\sqrt{N}$. This lowers only the error of Theorem 1, and the lattice is sized for the same target. Late openings then need primes of norm above $2^{260}$, which excludes the Pasta primes.

**Loss in depth.** The error rises with the number of inputs: at $L=12$, with 4,096 leaves, it is at most $2^{-116.9}(Q+1)$. More important is the extractor's running time. Assume that any algorithm running in expected time $t$ solves Module-SIS with probability at most $t/2^{186}$, and let $Q$ be the time of one run, including the time to answer the prover's queries and to check its output. The extractor then runs in time $3\cdot 6^LQ^2$, and compared with this the single call to lattice reduction, whose heuristic cost is $2^{75}$, is negligible. Bits are counted up to the work at which the resulting bound equals 1. [This yields](../../code/recursion/two-call-lattice-merge/parameters.py) 91 bits for a single merge, and every additional level removes 1.3 bits for all leaves, or 0.8 for one path. The guarantee at $L=12$ is therefore 77 and 83 bits, and it runs out near $L=71$ and $L=116$.

These figures are for narrow merges. With one wide level of 1,024 inputs above twelve narrow ones, $\mathsf{N}\kappa$ exceeds 1 and Theorem 1(a) says nothing. The bound by levels of Section E then gives 70 bits for all leaves, at the rank that the wide merge's radius needs.

If the assumption covers only algorithms that always stop within time $t$, then Lemma 7 of [the four-challenge merge](four-coin-merge-node.md) bounds the probability of a win by twice the square root of that bound, and every figure is one bit lower. Theorem 8 of [the page on releasing and absorbing proofs](release-then-absorb.md) reaches deeper trees by a different extractor, under further hypotheses and for that page's form of this merge (Theorem 16 there). Its general forking theorem allows about seven times as many runs as our Theorem 1, so its figures for nested extraction are a little lower than ours.

The extractor's time counts against the hash in the same way, with $2^{D/2}$ for digests of $D$ bits in place of $2^{186}$. With 256-bit digests, the guarantee at $L=12$ would be only about 48 bits for all leaves and 54 for one path. Matching the lattice takes digests of about 372 bits, which is why we use 64 bytes.

Levels can also run out. A stranger can push an instance to level $L-1$ by cheap merges, and its parent can then never be merged. That is one more reason to refuse inputs of high level.

**Measurements.** [Our prototype](../../code/recursion/two-call-lattice-merge/README.md) follows Section C, with its table and rules. It uses AVX-512 IFMA, digests messages by BLAKE2b, and encodes vectors with a Rice code. Its sampler gives each test challenge at most $1+2^{-12}$ times its Gaussian probability. We measure it on one core of a Xeon 8375C, on the outputs of four levels of merges, whose coefficients have typical size 33.5. For $N=2^{16}$, $2^{18}$ and $2^{20}$, [the merge alone takes](../../code/recursion/two-call-lattice-merge/costs_times.out) 0.84, 5.1 and 27 ms. Checking the inputs, decoding them and encoding the output bring that to 1.3, 7.3 and 36 ms.

A record and a commitment together [take](../../code/recursion/two-call-lattice-merge/costs.out) 69%, 31% and 14% of the bytes of the witness that they replace. So at $N=2^{16}$ there is little to gain. Verifying a merge takes a third less time than decoding and checking a leaf, but 1.7 times as long as a decoded leaf's share of a random batch of 32. A leaf of bits, at 8 kB, is even smaller than the record of merging two of them, at 22 kB. The merge looks best at $2^{18}$ to $2^{19}$ coefficients, where a record of square matrices is below 100 kB and, with its commitment, below a third of the witness.

The variants cost the following at $N=2^{16}$.

- *Turning* one child, as in Proposition 11, adds 8.1 kB, about 0.08 ms for the prover and 0.03 ms for the verifier.
- *A wide merge* sends 8.1 kB per input, or 790 bytes with the test of Corollary 15. Each input's commitment, of 7.7 to 9 kB, comes on top.
- *A late opening* over a Pasta field takes 4.1 kB, and 0.06 to 0.07 ms for each party. The witness holds 2,048 field elements as short representatives in $R$, in 69 kB. Their coefficients have typical size 76, and 132 at worst, against the cap's 68. The worst case needs three digits in base 7 in the first merge, whose record is then 57 kB.
- *Quadratic claims* over a Pasta field are a design on paper. They take $k=3$ and $\theta=9$, for a radius of $2^{29.8}$. [We compute](../../code/recursion/two-call-lattice-merge/sizes.py) that a record and a commitment take 75 kB for leaves that hold 66 kB of field elements, and 114 kB for leaves four times as large.

**Why the bounds come from the table.** Suppose that the verifier read each input's bound from its instance, as a floating-point number, and added the height tests into one. Then a cut input with a negative or undefined bound disables the test for its sibling. Each merge with such an input shrinks an oversized witness by a factor of about $13/\sqrt{27}\approx 2.5$. [In our runs](../../code/recursion/two-call-lattice-merge/forgery.out), a leaf of norm $2^{12.5}\beta$ is accepted after 9 or 10 merges, whereas the verifier of Section C refuses the first.

**Inside a final proof.** One might hope to save the bytes of the records by verifying the merges inside a succinct final proof. Our theorems do not cover that, and it brings range proofs back: over a finite field, every coefficient of the $`v_{ij}`$ must be checked so that nothing wraps around. A binary merge at $N=2^{16}$ has four such vectors of 16 ring elements, which make 16,384 coefficients and [take](../../code/recursion/two-call-lattice-merge/costs.out) 204,000 bits. The two switch checks have $4\cdot 16$ dense ring products, the fold of the commitments and vectors has $4\cdot(4+16)$ sparse ones, and the height tests have 8,192 squares. The circuit also hashes the 63 kB of the two messages. In our prototype that is 506 compressions of BLAKE2b, each with $12\cdot 8\cdot 6\cdot 63$ AND gates in its additions, or $1.8\cdot 10^7$ gates in all. These counts leave the challenges outside the circuit, so for every merge the final proof's verifier must still derive them from the oracle and expand 4,096 Gaussian coefficients. Opening a child directly in the circuit takes the 472,000 bits of its witness, 65,536 squares for the cap on its norm and linear equations with public coefficients, but no hashing. By these counts it is the cheaper way.

**Published folds.** The sizes below are as their authors report them, for parameters and relations that differ.

| Scheme | Witness coefficients | Size of one fold | Challenges |
| --- | --- | --- | --- |
| This merge | $2^{20}$; $2^{27}$ | 123 kB; 1.4 MB | two |
| [LatticeFold+](https://eprint.iacr.org/2025/247) | $2^{27}$ | up to 100 kB | logarithmically many |
| [Cyclo](https://eprint.iacr.org/2026/359) | $2^{27}$ | about 30 kB | logarithmically many |
| [PikkuFold](https://eprint.iacr.org/2026/1809) | $2^{27}$ | 5.5 kB | logarithmically many |
| [ProtogaLattice](https://eprint.iacr.org/2026/1317) | $2^{30}$ | 8.13 kB | a constant number, plus those of a sumcheck for ranges |
| [Lova](https://eprint.iacr.org/2024/1964) | 330 columns of $2^{17}$ to $2^{19}$ | 17–19 MB, or 42–47 MB for two accumulators | one |

LatticeFold+, Cyclo and PikkuFold work with short integral witnesses. They and ProtogaLattice are far smaller than our record at large $N$. LatticeFold+ also merges two accumulators at unbounded depth. So does Lova, which gets exact norms and integral extraction from its one challenge by sending the Gram matrix of the digit columns. What our merge adds is a constant number of challenges at kilobyte sizes, for small witnesses, and it pays with rational openings.

## J. Leakage and masking

Each record shows $`M\psi^{*}`$, so $n_2$ records for the same witness, with linearly independent challenges, determine $M$. The merge is therefore for public witnesses. These may be public data, or the masked output of a wallet's zero-knowledge proof, which the wallet has already *released* to strangers.

A holder may still want to pass on an instance that cannot be linked to the one they received. Theorem M, in Part H of [the tools for merging proofs](../short-proofs/release-absorb-proofs.md), sketches how. In a merge with one input, the holder adds a Gaussian mask $Y$ and keeps $z=Y+cM$ by rejection sampling. A second merge, with digits, brings $z$ back under the cap. The sketch argues that this is sound as in Theorem 1, and that the new instance is independent of the old one, under its conditions MR1 to MR4 and with $h$ modeled as a random oracle.

The mask is much longer than the witness, and the radius pays for it. At $N=2^{16}$ [we compute](../../code/short-proofs/release-absorb-proofs/parts_g_h.py) $2^{40.2}$ in place of $2^{25.3}$, with a factor 1.5 in place of 2.5 in the second merge's height test. The modulus grows to 48 bits, commitments grow from 5.1 to 12.3 kB, and ordinary records from 36 to about 50 kB. The sketch does not cover quadratic claims. And it concerns the new instance alone: its level stays visible, and the records behind it still link it to the old one.
