# A lattice merge that verifies its own proofs

In Tachyon, anyone can [merge two proofs into one](../../07-recursion.md). Each proof carries a set, written as the polynomial with those roots, and a merge multiplies the polynomials. Ragu, Tachyon's proof system, does this by *folding* curve commitments: it replaces several by one random linear combination, and puts off the costly check. Can Module-SIS commitments do the same job?

[Our folding step for polynomial oracles](polynomial-oracle-folding.md) does it once. To go on doing it, a merge has to be *closed*: a parent proof must be able to check two children of its own kind, made for its own circuit. Here we specify a closed merge, and prove that one interactive merge is sound against classical provers provided the circuit is correct. [The lattice-node design](../systems/lattice-node-design.md) builds on it. There a single unmasked merge runs in around 50 ms and gives a proof of roughly half a megabyte, while a wallet's whole payment, masked and shrunk by one more step to the form that travels, comes to 0.2 s and 286 kB.

## The idea

A Module-SIS commitment to a vector $s$, which we call a *column*, is $As$ for a public matrix $A$. It is linear, so a prover who has committed to 29 columns $s_j$ can answer for all of them with one *fold* $z=\sum c_js_j$, for small random $c_j$. We commit modulo the 255-bit prime $p$ of the circuit's own field, so a parent can combine its child's commitments in ordinary field arithmetic. Three things still stand in the way.

**Folds grow, and a commitment binds only short vectors.** Our columns hold bytes or bits, and their fold needs two bytes per entry. So the parent splits each child's fold into two columns of bytes, as in $9000=40+256\cdot 35$, and folds those in with its own. It must also prove that the child's fold was short, and here the large prime helps. A cheap, coarse test shows that no entry exceeds $2^{112}$. Then the sum of squares cannot wrap around $p$, and one field equation gives the exact norm. The bytes need no range proof.

**Commitments are too big to hash.** The parent has to recompute its child's Fiat–Shamir challenges. Each commitment is 256 field elements, and our hash, a sponge, would need over 1,000 permutations to absorb 29 of them. So the child writes its long messages into further columns, commits to those, and compresses the bits of these few commitments with a Ring-SIS hash. Both maps are linear, so the parent can check them by its fold and a sumcheck, rather than by constraints. The sponge sees only short digests and scalars, and a child costs 50 permutations.

**A circuit has no room to evaluate itself.** The child's verifier ends by evaluating the circuit's matrices at a random point. We leave that evaluation as a claim. The parent's sumchecks reduce both children's claims to one claim of its own, and whoever checks the last proof evaluates the matrices outside the circuit. This also holds the children to the parent's circuit.

## What it gives, and where it stops

Suppose that a classical prover faces uniform challenges and ends with a valid proof. In 30 expected runs, Theorem 5 extracts the witness of the merge and a valid proof for each child that is present. Its error is at most $2^{-134.6}$, plus the probability of solving Module-SIS or Ring-SIS for uniform keys, which Section C prices. It assumes that the circuit expresses the checks that we list. The children that come out have hashed challenges, so the theorem cannot be applied to them in turn, and the recursive system rests on the random-oracle heuristic.

The merge described here is the simplest form, with one circuit and no short *final proof* to put in a block. [Our prototype](../../code/systems/lattice-node-design/) runs the fold of the lattice-node design, which adds masks, many steps in one circuit and a Poseidon sponge. Since that fold does not by default carry the count that ends the descent here (Lemma 6), the design assumes that extraction terminates. Appendix G of [that design](../systems/lattice-node-design.md#3-one-step-of-the-fold) proves the matching theorem for the fold, and two programs test its circuit. The table gives [the prototype's costs](../../code/systems/lattice-node-design/times/tables.out).

| Item | Cost |
|-|-|
| A merge of two proofs, after their checks on receipt | about 50 ms |
| Receiving and checking a proof | 24 ms |
| A masked proof, packed | 497 kB, or 286 kB after one more step of 46 ms, plus up to 262 kB for its set |

Our [hash-based recursion](release-then-absorb.md) takes about 0.3 s, with proofs of 115 kB. It carries no sets and proves BLAKE3, while the fold proves Poseidon. With that allowance, what the lattices buy here is a quick merge, and the price is bytes. Section F has the comparison, and sizes the two lattice problems at our parameters.

The proofs of Section B do not hide their witness. The fold reveals a row of a column to anyone who knows that row of the others (Proposition 7), which can be enough to read the step's secret from a proof with no children. So a wallet could not *release* a proof, that is, hand it to strangers. Section D gives the lemmas for a remedy: add committed shifts to the challenges, and blind the commitments by writing numbers with random carries. [The hiding lattice release](../zero-knowledge/hiding-lattice-release.md) builds on them. Its theorem is conditional, on exact sampling from true randomness, on timing and refusals going unobserved, on completeness and on a list of facts about its circuit. It hides an input only among those with the same public part, chiefly the set, the application's state and a counter. It holds for almost every commitment key, and for valid inputs that pass a test made before any challenge.

## Related work

Decomposing and then folding is the method of Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247), of Nguyen and Setty's [Neo](https://eprint.iacr.org/2025/294) and [SuperNeo](https://eprint.iacr.org/2026/242), and of Cyclo, by [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359). [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) and [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/1317) build recursive proofs from lattice folding, and [Osadnik](https://eprint.iacr.org/2026/1809) brings a fold's messages down to a few kilobytes.

Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), already defers the check of its circuit's polynomial and folds it into the next proof's, with a technique from [Sonic](https://eprint.iacr.org/2019/099). Claims about a circuit's matrices are carried from proof to proof by [Zheng, Gao, Guo and Xiao](https://eprint.iacr.org/2023/1579), by [Kadianakis, Zapico, Hafezi and Bünz](https://eprint.iacr.org/2025/144) and by [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538). [Beullens and Seiler](https://eprint.iacr.org/2022/1341)'s LaBRADOR commits to the digits of its commitments. [Chen](https://eprint.iacr.org/2025/1905) commits to a folding prover's messages, and [Linea's prover](https://eprint.iacr.org/2022/1633) hashes with Ring-SIS.

Our loose openings are the *weak openings* that LaBRADOR takes from [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517), with the binding bound of Lemma 1. Redrawing one challenge at a time is the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who trace it to [Baum et al.](https://eprint.iacr.org/2018/560) (2018). [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397) and [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) use a coarse test of shortness to rule out wraparound, so that an equation modulo a prime gives the exact norm. [Damgård, Pastro, Smart and Zakarias](https://eprint.iacr.org/2011/535) test shortness with shifts of one binary challenge, as we do, and [Geng and Plançon](https://eprint.iacr.org/2026/2146) with tensor-structured weights.

On hiding, [Dall'Ava](https://eprint.iacr.org/2026/1857) blinds a lattice folding scheme. Randomized digits are used by [Bourse, Del Pino, Minelli and Wee](https://eprint.iacr.org/2016/381) and by [Hwang, Seo and Song](https://eprint.iacr.org/2024/306), and sumchecks are masked by [Xie et al.](https://eprint.iacr.org/2019/317) and by [Frigo and shelat](https://eprint.iacr.org/2024/2010). [Lindell](https://eprint.iacr.org/2014/710) and [Fouque et al.](https://eprint.iacr.org/2023/334) get zero knowledge without modeling the hash as a random oracle, and [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248) shift a hash's output by a random string.

## A. Commitments and a shortness test

We work in $`\mathbb{F}=\mathbb{F}_p`$, where $p=2^{254}+45560315531419706090280762371685220353$ is the smaller of the two Pasta primes. Let $R=\mathbb{Z}[X]/(X^{64}+1)$ and $R_p=R/pR$. Since $p\equiv 1\pmod{128}$, we have $R_p\cong\mathbb{F}^{64}$. We call the coordinates $\hat{x}[\sigma]$ *slots*, and a product in the ring is just 64 products of slots.

The norm $\Vert\cdot\Vert$ is the Euclidean norm of coefficient vectors. The *size* $|x|$ of $x\in\mathbb{F}$ is the absolute value of its centered representative, which is symmetric and subadditive. A tilde marks a multilinear extension: $\tilde{s}(r)=\sum_i\mathrm{eq}(r,i)s_i$, where $\mathrm{eq}(r,i)=\prod_l(r_li_l+(1-r_l)(1-i_l))$ over the bits $i_l$ of $i$. A vector $\lambda$ evaluated at $\varrho$ is $\lambda(\varrho)=\sum_s\lambda_s\varrho^s$.

### Columns, commitments and digests

Let $n=2^{11}$ and $N=64n=2^{17}$. A *column* $s\in R_p^n$ has $n$ *rows* $s_i$, each with 64 coefficients $s[i,u]$, its *cells*. Its commitment is $U=As$, for a uniform key $A\in R_p^{4\times n}$, and is stored as 256 slots.

Cells must be small, so a column stores a field element as digits, and the element is their *reading*. The *word* of $x\in\mathbb{F}$ is its 256-bit Montgomery form, the residue of $2^{256}x$ in $[0,p)$.

- A *byte column* holds 4,096 elements. Half $h$ of row $i$, with cells $x_u$, reads as element $2i+h$, of value $`2^{-256}\sum_{u<32}256^ux_u`$. An honest prover's cells are centered bytes.
- A *bit column* holds 512 words. Each takes four rows, with cells $x_l$, and reads as $2^{-256}\sum 2^lx_l$. We write $\mathrm{bits}(\cdot)$ for the binary digits of words in this layout.

The *digest* compresses a bit column to 32 field elements. Its key is a uniform $B\in\mathbb{F}^{n\times 64}$, whose half rows we take as $2n$ polynomials $`B_{i,h}`$ of degree below 32. For a bit column $x$ and a set $I$ of rows,

```math
\mathrm{pre}_I(x)=\sum_{i\in I,\,h}B_{i,h}x_{i,h}\in\mathbb{F}[X],\qquad\mathrm{dg}_I(x)=\mathrm{pre}_I(x)\bmod(X^{32}+1).
```

The set is all rows (no subscript), $\mathrm{lo}$ (the rows below 1,024) or $\mathrm{hi}$ (the rest).

### What a commitment binds

A *folding challenge* is drawn from $\mathcal{C}$, the uniform distribution on ring elements with coefficients in $`\{-2,\ldots,2\}`$, and a *difference* is $c-c'$ for two of them. A fold must have norm at most $b_z$, where $b_z^2=3.11\cdot 10^{12}\approx 2^{41.5}$.

Suppose that a prover answers twice, with challenges that differ only at column $j$. Subtracting the folds gives a short preimage of $`(c_j-c'_j)U_j`$, rather than of $U_j$. So we define a *loose opening* of $U$ as a pair $(\bar{z},\bar{c})$ with $A\bar{z}=\bar{c}U$, where $\bar{z}\in R^n$ has $\Vert\bar{z}\Vert\le 2b_z$, and $\bar{c}$ is 1 or a difference that is a unit of $R_p$. Its *opened column* $s=\bar{c}^{-1}\bar{z}$ satisfies $As=U$. That column need not be small. But a prover is bound to it, and field equations need no more.

Binding rests on two problems. A *solution* solves either, and solvers run in expected time.

- **Module-SIS.** Given $A$, find $x\not\equiv 0$ with $Ax=0$ and $\Vert x\Vert\le\beta$, where $`\beta=652\,b_z\approx 2^{30.1}`$.
- **Ring-SIS.** Given $B$, find a nonzero $x$ with cells in $`\{-1,0,1\}`$ and $\mathrm{dg}(x)=0$. The degree is 32, and the norm is at most $2^{8.5}$.

**Lemma 1 (binding).** Multiplication by a difference has operator norm below 163, and two loose openings of one commitment with different opened columns give a Module-SIS solution.

*Proof.* The bound on the operator norm is in Lemma 2(b) of [the folding step](polynomial-oracle-folding.md). Given two loose openings, put $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'$. Then $Ax=0$, $\Vert x\Vert\le 2\cdot 163\cdot 2b_z=\beta$, and $x\equiv\bar{c}\bar{c}'(s-s')\ne 0$. ∎

A difference fails to be a unit if any of its slots is zero. Let $`\mu=\max_c\Pr_{c'}[c-c'\text{ is not a unit of }R_p]`$.

**Lemma 2 (units).** If a prime ideal of $R$ above $p$ has no nonzero element of norm at most 27, then $`\mu\le 129\cdot 5^{-64}<2^{-141.59}`$.

This too is Lemma 2(b) of the folding step. For our prime, [an exhaustive search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) in integer arithmetic [confirms](../../code/recursion/polynomial-oracle-folding/enumerate.out) the hypothesis, as Section A there explains. The figure $2^{-134.6}$ in Theorem 5 rests on that program.

### The shortness test

A random subset sum catches a large entry at least half the time, since the sums with and without it cannot both be small. To do far better with few challenge bits, we take the entries as coefficients of polynomials, and multiply each polynomial by a random binary one. We add the products, and the test passes if every coefficient of the sum is small.

Take one polynomial $u=v_0+v_1T+\cdots$, hold the other multipliers fixed, and suppose that the test passes whether $u$ is multiplied by $1$ or by $T$. Subtracting the two sums, $(1-T)u$ has small coefficients $v_0,v_1-v_0,v_2-v_1,\ldots$, so $v_0$ is small, then $v_1$, and so on. Any two multipliers allow the same argument, with a bound that at worst doubles at each coefficient. So if some coefficient is very large, at most one multiplier passes. Using powers of $T^g$ splits the coefficients into $g$ shorter runs, with fewer doublings.

**Lemma 3 (one-level test).** Let $u_t\in\mathbb{F}[T]$ be fixed polynomials of degree below $\ell$, and let $h=\lceil\lceil\ell/g\rceil/2\rceil$. Let the $\zeta_t$ be independent uniform binary polynomials of degree below $D$. If some coefficient of some $`u_{t^{*}}`$ has size above $2^h\Upsilon$, then the probability that all coefficients of $\sum_t\zeta_t(T^g)u_t$ have size at most $\Upsilon$ is at most $2^{-D}$.

*Proof.* Fix the other $\zeta_t$, and suppose that two values of $`\zeta_{t^{*}}`$ pass. Their difference $\delta$ is nonzero with coefficients in $`\{-1,0,1\}`$, and $`\delta(T^g)u_{t^{*}}`$ has coefficients of size at most $2\Upsilon$. Fix a class of exponents modulo $g$, in which $`u_{t^{*}}`$ has coefficients $`v_0,\ldots,v_{\ell'-1}`$ with $\ell'\le 2h$. From the low end, $`|v_j|\le 2\Upsilon+\sum_{i<j}|v_i|`$, so $|v_j|\le 2^{j+1}\Upsilon$, and likewise from the high end. The first $h$ indices from each end cover the class. So every size is at most $2^h\Upsilon$, a contradiction. ∎

[Lean](../../lean/recursion/polynomial-oracle-folding/) proves this lemma as `coin_count_single`.

Two children's folds make 1,024 polynomials of 256 coefficients. A circuit will have to recompute every challenge bit, so we arrange the polynomials in a 32 by 32 grid and apply the test along each axis. That takes 64 multipliers.

**Lemma 4 (two-level test).** Cut $2N$ fixed cells into polynomials $`u_{t_1,t_2}`$ of degree below 256, for $`t_1,t_2<32`$. Let $`\zeta_0,\ldots,\zeta_{63}`$ be as in Lemma 3, with $D=136$, and let

```math
y=\sum_{t_1,t_2}\zeta_{t_1}(T^4)\,\zeta_{32+t_2}(T^9)\,u_{t_1,t_2}.
```

(a) If some cell has size above $2^{77}\Upsilon$, then the probability that all coefficients of $y$ have size at most $\Upsilon$ is at most $2^{-135}$.

(b) We have $\deg y\le 2010$. If the cells form two integer vectors of norm at most $b_z$, every coefficient of $y$ has size below $2^{34.3}$.

*Proof.* (a) Let $`w_{t_2}=\sum_{t_1}\zeta_{t_1}(T^4)u_{t_1,t_2}`$, of degree below 796. By Lemma 3 with $\ell=256$, $g=4$ and $h=32$, the $`w_{t_2}`$ that takes in the large cell has a coefficient above $2^{45}\Upsilon$, except with probability $2^{-136}$. Now fix the first 32 multipliers, and apply the lemma with $\ell=796$, $g=9$ and $h=45$.

(b) The solutions of $4j+9j'=l$ differ by multiples of $(9,-4)$, so at most $\lceil 136/9\rceil=16$ are in range. Each cell therefore enters a coefficient with weight at most 16, and Cauchy–Schwarz gives $`16\sqrt{2N}\sqrt{2}\,b_z<2^{34.3}`$. ∎

Lean proves part (a) as `two_level_instance`, in the same folder.

## B. The merge

A merge takes up to two children, $J=1,2$, and a flag $f_J$ says whether child $J$ is present. The prover commits to 29 columns. One sumcheck shows that they satisfy the circuit's constraints. A second, over the rows, proves the equations that would be too long to write as constraints, and leaves one evaluation of each column to be checked. The fold then answers for all the evaluations at once. A subscript $J$ marks a value that comes from child $J$.

### The step

The *step* is the statement that a merge proves on top of its children's. Ours exercises the [operations on sets](../../05-sets.md). It joins the children's set polynomials $S_1,S_2$ into $S_3$, all of degree below $2^{13}$. As three bits $\phi_1,\phi_2,\phi_3$ direct, it also inserts a new value $a_1$, removes $a_2$, and shows that $a_3$ is a member. Its hash $H$ is a duplex sponge over $\mathbb{F}$, with width 8, rate 7 and fixed schedules. There is no padding, so each use has a fixed length and its own starting constant in the capacity. These are 1 for $a_1$, 2 for the header, 3 for the name, and a hash of the circuit's shape for the transcript. A collision of $H$ means one within a single use. The step requires the following.

- $S_3\cdot(T-a_2)^{\phi_2}=S_1S_2\cdot(T-a_1)^{\phi_1}$.
- If $\phi_1=1$ then $S_1(a_1)S_2(a_1)\ne 0$, and if $\phi_3=1$ then $S_1(a_3)=0$.
- $a_1$ is $H$ of a secret $sk$ and of the result of a chain of 2,000 products that starts from $sk$. The chain stands in for an application's work.
- The set's *name* is $`H(\mathrm{dg}(\mathrm{bits}(U_{S_3})))`$, where $`U_{S_3}`$ is the pair of commitments to $S_3$, with words below $2^{254}$.
- With the children's counts $n_J$, the sum $n^{+}=f_1n_1+f_2n_2$ lies in $[0,2^{40})$, and the *count* is $n^{+}+1$.
- With the children's headers $`\mathrm{hd}_J`$, the *header* is $`H(f_1\mathrm{hd}_1,f_2\mathrm{hd}_2,a_1,a_2,a_3,\phi_1+2\phi_2+4\phi_3+8f_1+16f_2+32n^{+},\text{name})`$.

### The circuit and the two deferred claims

The circuit is seven matrices $M_0,\ldots,M_6$, fixed before the keys $A,B$. They have $2^{15}$ constraints $x$, and variables $(i,s)$ for $`i<n`$ and $`s<88`$. For an assignment $e$, put $m_t=M_te$. Then $e$ *satisfies* the matrices if $m_0^5+m_1m_2=m_3$ at every constraint, and $\sum(m_4m_5-m_6)=0$ over each group of 32 consecutive constraints. The fifth power is the sponge's S-box. A group computes an inner product, such as one slot of $\sum c_jU_j$.

We compress the matrices in two ways, over the constraints and over the variables:

```math
\Lambda(x,\alpha;i,s)=\sum_t\alpha^t\tilde{M}_t(x;i,s),\qquad M_t(x;r,\varrho)=\sum_{i,s}\mathrm{eq}(r,i)\varrho^sM_t(x;i,s).
```

Every proof leaves two evaluations for its parent to check. The *wiring claim* $(r,x,\alpha,\varrho,v)$ says that $`v=\sum_t\alpha^t\tilde{M}_t(x;r,\varrho)`$. The *key claim*, about the digest's key, says that $`v'=\sum_{i,u}\mathrm{eq}(r,i)\varrho^uB[i,u]`$.

### Columns and messages

These are the $k=29$ columns $s_j$ that are folded, 3.8 million cells in all. The first 22 hold bytes and the last seven hold bits.

| Columns | Number | Contents |
|-|-|-|
| $`D_{J,0},D_{J,1}`$ | 4 | The digits of the child's fold, $`z_J=D_{J,0}+256D_{J,1}`$ |
| $`G_{J,a},G_{J,b},G_{J,c}`$ | 6 | The *stage columns*, which hold the child's messages |
| $W_0,\ldots,W_5$ | 6 | The circuit's wires. The first 2,112 elements of $W_0$ form a block $\Xi$ |
| $S_1,S_2,S_3$ | 6 | The set polynomials, two columns each |
| $`P_{J,1},P_{J,2},\mathrm{Nm}`$ | 5 | The bits of the commitments under the child's digests, and of those under the name |
| $Q$ | 1 | The circuit's bits, mostly those of the children's challenges |
| $Y$ | 1 | The output of the shortness test, $`y_i=\sum_{u<35}2^uY[i,u]-2^{35}Y[i,35]`$ |

The assignment $e(i,\cdot)$ lists the 24 elements in row $i$ of the stage and wire columns, and the 64 cells in row $i$ of $Q$. So a child's messages are variables of the circuit just as the child committed to them.

The prover's own long messages go into three further byte columns, which will be its parent's stage columns. They form two groups, numbered after the digests $h_1$ and $h_3$ that will bind them.

- $`\mathsf{G}_1`$ takes two columns, with commitments $U_a,U_b$. It lists the commitments $U_j$ of all the columns above but $Y$, and 48 *message words* per child. These hold the child's claims $`r_J,x_J,\alpha_J,\varrho_J,v_J,v'_J`$, its challenge $\eta_J$ and the flag $f_J$. They also hold, once, $a_1,a_2,a_3,\phi_1,\phi_2$, the count, the header, a circuit digest $vk$ and the name.
- $`\mathsf{G}_3`$ takes one column, with commitment $U_c$. It lists the values claimed at the end of the second sumcheck: $V_j\in R_p$ for each column, $`\lambda^{*}\in\mathbb{F}^{88}`$ for $\Lambda$, and $`b^{*}\in\mathbb{F}^{64}`$ for $B$.

### The protocol

The verifier only draws challenges. In a sumcheck round the prover sends every coefficient but the linear one, which the running claim determines.

1. **Commit.** The prover sends $h_1=\mathrm{dg}(\mathrm{bits}(U_a,U_b))$. The verifier draws the *test challenges* $`\zeta_0,\ldots,\zeta_{63}`$.
2. **Shortness test.** The prover computes $y$ of Lemma 4 on $(z_1,z_2)$, puts its bits in $Y$, and sends $`h_2=\mathrm{dg}_{\mathrm{lo}}(\mathrm{bits}(U_Y))`$. The verifier draws $\eta,\tau,\gamma$.
3. **Constraint sumcheck.** In 15 rounds of degree 6, ending at a point $x$, the prover shows that $`\Delta_{\mathrm{gate}}=0`$. The first rounds also carry $y^{(1)},y^{(2)},y^{(3)}$, its values for the $S_l(\eta)$. It then sends 21 scalars, $`\bar{m}_t`$ for $`\tilde{m}_t(x)`$ and $`\bar{m}_{J,t}`$ for $`\tilde{M}_t(x;r_J,\varrho_J)`$. The verifier draws $\alpha,\theta,\tau'$.
4. **Row sumcheck.** In 11 rounds of degree 3, ending at a point $r$, the prover shows that $`\Delta_{\mathrm{row}}=0`$.
5. **Fold.** The prover sends $`h_3=\mathrm{dg}_{\mathrm{hi}}(\mathrm{bits}(U_c))`$ and a nonce. The verifier draws $\varrho$ and $c\gets\mathcal{C}^{29}$. The response is $z=\sum c_js_j$.

Besides the three digests, that is $90+24+33+1=148$ scalars. When challenges are hashed, the nonce lets the prover try again if $z$ comes out too long.

The first sum batches the single constraints, the groups and the children's wiring claims. With $x'$ ranging over the constraints,

```math
\Delta_{\mathrm{gate}}=\sum_{x'}\tau^{x'}(m_0^5+m_1m_2-m_3)+\gamma\sum_{x'}\tau^{32\lfloor x'/32\rfloor}(m_4m_5-m_6)+\sum_J\gamma^{1+J}\Big(\sum_{x',t}\mathrm{eq}(x_J,x')\alpha_J^tM_t(x';r_J,\varrho_J)-v_J\Big).
```

The second, $`\Delta_{\mathrm{row}}`$, is the sum of the terms below, where $\Lambda=\Lambda(x,\alpha;\cdot)$. All 21 scalars are checked against this one table $\Lambda$, so the children's wiring claims and the prover's own use of the matrices come down to a single evaluation.

| Term | What it checks |
|-|-|
| $`\sum_{i,s}\Lambda(i,s)e(i,s)-\sum_t\alpha^t\bar{m}_t`$ | The $`\bar{m}_t`$ |
| $`\theta^J(\sum_{i,s}\mathrm{eq}(r_J,i)\varrho_J^s\Lambda(i,s)-\sum_t\alpha^t\bar{m}_{J,t})`$ | The $`\bar{m}_{J,t}`$ |
| $`\theta^{2+J}(\sum_{i,u}\mathrm{eq}(r_J,i)\varrho_J^uB[i,u]-v'_J)`$ | The children's key claims |
| $`\theta^5\,\mathrm{IO}(\eta)`$ | The links, below |
| $\theta^6(\sum_iy_i\eta^i-y(\eta))$, for $y$ of Lemma 4 on $(z_1,z_2)$ | That $Y$ holds the test's output |
| $\theta^{6+l}(S_l(\eta)-y^{(l)})$, for $l=1,2,3$ | The values of the sets |
| $`\theta^{10}\sum_i\tau^{\prime i}\sum_{j<7,u}\eta^{128j+2u}b_j[i,u](b_j[i,u]-1)`$ | That the seven bit columns $b_j$ hold bits |

### The links

The circuit needs some values that depend on a whole column, such as a digest or a squared norm. It takes them from the block $\Xi$, and the *links* are the equations that make them right. Further links tie the bit columns and the children's sets to the right commitments. The polynomial $\mathrm{IO}(T)$ has one coefficient per equation, its left side minus its right side. It reads only $`\mathsf{G}_1`$, $B$ and the columns other than $Y$.

In the table $o_J=1024(J-1)$, and the ranges are disjoint. Up to exponent 2,047, the left side is the entry of $\Xi$ at that index.

| Label | Exponents | Equation |
|-|-|-|
| REC | $o_J+[0,256)$ | $\Xi$ = the slots of $`U_{D_{J,0}}+256U_{D_{J,1}}`$, the commitment to $z_J$ |
| Y | $o_J+[256,512)$ | $\Xi$ = the readings of the low half of $`P_{J,2}`$, the child's $U_Y$ |
| EVAL | $o_J+[512,576)$ | $\Xi$ = the coefficients of $`\tilde{z}_J(r_J)`$ |
| Z | $o_J+576+t$, for $`t<64`$ | $`\Xi=\sum_{j<136}Q[\iota_J(j),t]\,\eta_J^{gj}`$, the child's $\zeta_t(\eta^g)$. Here $g$ is 4 for $`t<32`$ and otherwise 9, and $\iota_J$ lists fixed rows |
| PRE | $o_J+[768,960)$ | $\Xi$ = the coefficients of $`\mathrm{pre}(P_{J,1})`$, $`\mathrm{pre}_{\mathrm{lo}}(P_{J,2})`$ and $`\mathrm{pre}_{\mathrm{hi}}(P_{J,2})`$, 64 each, which give the child's digests |
| MSG | $o_J+[960,1008)$ | $\Xi$ = the message words, except that $\Xi[992]=1$ |
| NORM | $o_J+1008$ | $\Xi=\sum z_J[i,u]^2$ |
| OPEN | $o_J+1010$ | $\Xi=S_J(a_1)$ |
| OPEN | 1011 | $\Xi=S_1(a_3)$ |
|  | All others below 2,048 | $\Xi=0$ |
| PLINK | $2048J+[0,512)$ and $2048J+[768,1024)$ | The readings of $`P_{J,1}`$ and of the high half of $`P_{J,2}`$ = the slots of $`U_{G_{J,a}},U_{G_{J,b}},U_{G_{J,c}}`$ |
| SLINK | $2048J+[1024,1536)$ | The elements of $`G_{J,b}`$ that list the child's commitments to its $S_3$ = the slots of $`U_{S_J}`$ |
| NPRE | $[2560,2624)$ | $\Xi[2048+\cdot]=\mathrm{pre}(\mathrm{Nm})$ |
| CANON | 2688 | The two top cells of all words of the four $P$ columns and $\mathrm{Nm}$ sum to 0 |
| NLINK | $[5632,6144)$ | The readings of $\mathrm{Nm}$ = the slots of $`U_{S_3}`$ |

On Boolean points, each sumcheck's summand is a sum of products of tables, with at most six factors in the constraint sumcheck and three in the row sumcheck. The sumchecks run on the products of the tables' multilinear extensions. A table of the row sumcheck is a linear form in row $i$ of a column, of $\Lambda$ or of $B$, or else a weight fixed by the challenges and message words.

### A valid proof

Five checks, together called $\mathrm{Ver}$, need only the messages and challenges.

- (V1) The last claim of the constraint sumcheck equals its summand at $x$, with $`\bar{m}_t,\bar{m}_{J,t}`$ in place of $`\tilde{m}_t(x),\tilde{M}_t(x;r_J,\varrho_J)`$.
- (V2) The last claim of the row sumcheck equals its summand at $r$, with $`V_j,\lambda^{*},b^{*}`$ in place of $`\tilde{s}_j(r),\tilde{\Lambda}(r,\cdot),\tilde{B}(r,\cdot)`$. This uses the $\zeta_t$ only through the 64 values $\zeta_t(\eta^g)$.
- (V3) The step's set identity holds at $\eta$: $y^{(3)}(1+\phi_2(\eta-a_2-1))=y^{(1)}y^{(2)}(1+\phi_1(\eta-a_1-1))$.
- (V4) An absent child has the empty set: $(1-f_J)(y^{(J)}-1)=0$.
- (V5) The message word $vk$ equals the instance's.

A *mergeable proof*, or just a proof, is an instance of the following relation $\mathcal{R}$ together with a witness. The instance is $vk$, the digests $h_1,h_2,h_3$, the scalars and all the challenges. The witness consists of:

- commitments $U_a,U_b,U_Y,U_c$ with those digests, and with words below $2^{254}$;
- loose openings of $U_a,U_b,U_c$, whose opened columns read $`\mathsf{G}_1`$ and $`\mathsf{G}_3`$;
- loose openings of the two commitments to $S_3$ in $`\mathsf{G}_1`$, which read a polynomial $S_3\ne 0$;
- a fold $z\in R^n$.

The relation requires that $\mathrm{Ver}$ holds, that the wiring and key claims hold with $`v=\lambda^{*}(\varrho)`$ and $`v'=b^{*}(\varrho)`$, and that

```math
\Vert z\Vert\le b_z,\qquad Az=\sum c_jU_j,\qquad\tilde{z}(r)=\sum c_jV_j.
```

The relation $`\mathcal{R}_H`$ adds that all challenges are read from $H$, run on the digests and scalars in protocol order. The bits of the $\zeta_t$ are fixed positions of 35 words below $2^{254}$. The coefficients of $c$, plus 2, are the low 96 base-5 digits of 20 words below $5^{96}\kappa_5$, where $\kappa_5=\lfloor p/5^{96}\rfloor\approx 2^{31.09}$.

An absent child is represented by a constant proof with true claims, $S=1$ and $f=0$, and parsers must insist on that constant.

### A correct circuit

The circuit has to check what the links leave: $\mathrm{Ver}$, the hashing, and the right sides of the fold equations, for each child.

**Condition (C).** Every satisfying assignment with $\Xi[992]=1$ obeys the field equations below. Child $J$'s messages are read from its stage columns, its scalars and challenges from fixed wires, and its $U_Y$, digests and values $\zeta_t(\eta^g)$ from $\Xi$.

- (C1) $f_J^2=f_J$ and $\phi_l^2=\phi_l$. Each check of $\mathrm{Ver}$ on child $J$ vanishes when multiplied by $f_J$, with the parent's own $vk$ in (V5).
- (C2) The challenge wires are the sponge's outputs. Each word for $\zeta$ is the binary reading of 254 cells of $Q$, with the bits of $\zeta_t$ at $Q[\iota_J(j),t]$. Each word for $c$ is $\sum 5^ld_l+5^{96}t$, where $d_l=b_0+2b_1+b_2$ for three cells of $Q$, and $t$ is a sum of 31 cells with binary weights and one of weight $\kappa_5-2^{31}$.
- (C3) Slot by slot, $`\Xi[o_J+\cdot]=\sum_j\hat{c}_j\hat{U}_j`$ and $\Xi[o_J+512+\cdot]=\sum_jc_jV_j$, for the child's $c,U_j,V_j$.
- (C4) The entries tied to $`r_J,x_J,\alpha_J,\varrho_J,v_J,v'_J,\eta_J`$ equal the child's $`r,x,\alpha,\varrho,\lambda^{*}(\varrho),b^{*}(\varrho),\eta`$.
- (C5) The squared norm $\Xi[o_J+1008]$ is a sum of 41 cells of $Q$ with binary weights and one of weight $b_z^2-2^{41}+1$. The value $n^{+}$ is a sum of 40 with binary weights.
- (C6) The step's hash and count equations hold on wires. Also $`\Xi[1010]\,\Xi[2034]\,w=\phi_1`$ for a wire $w$, and $\phi_3\Xi[1011]=0$.

Theorem 5 assumes (C); this section specifies the circuit but does not build it. A condition of this kind can be tested on the matrices that a decider evaluates when it checks a wiring claim. Most constraints end in a variable that has not occurred before, and so just define it. The satisfying assignments are then the choices of the other variables at which the remaining constraints hold. A separate program can write out the condition's equations and compare them with those constraints at random points. That needs low degree, so the S-box outputs are left free or replaced on both sides by a random function, and it trusts the program. [Two programs](../../code/systems/lattice-node-design/fold-check/) do this for the fold of the lattice-node design, whose form of (C) is Condition (T) in [its Appendix G](../systems/lattice-node-design.md#3-one-step-of-the-fold).

[A deletion test](../../code/systems/lattice-node-design/tests/fold_forgeries.out) on the same fold looks in the other direction. It attacks 43 of the 45 checks that all steps share. For 42 of them it has a deviating prover who is accepted when that check is deleted and refused when all are present, so each of these is needed. Section 3 of Part 4 of [the lattice merge proof](lattice-proof-node.md) has the details.

## C. One merge is sound

A prover $`P^{*}`$ has a random tape and is given the keys $A,B$. It sends $vk$, runs the protocol against uniform challenges and outputs a witness. Let $\mathcal{S}$ be the event that the resulting proof $o$ lies in $\mathcal{R}$. A *run* is one execution with its checks, and the *cost* of an algorithm is its expected number of runs.

We want to extract what an honest prover would have started from. A tuple $(o_1,o_2,S_1,S_2,sk,\phi_3)$ is *good* for $o$ if the following hold, with the flags, the step's other values and the $S_3$ that the witness of $o$ reads.

- Each $f_J$ is a bit, and the step holds.
- If $f_J=1$, then $`o_J\in\mathcal{R}_H`$ with the same $vk$, and $S_J$ is the set polynomial that it reads.
- If $f_J=0$, then $S_J=1$.

**Theorem 5 (one merge).** Assume (C). For every $`P^{*}`$ there are an extractor of cost 30 and a solver of cost 120 such that the probability that $\mathcal{S}$ holds and the extractor's output is not good is at most

```math
2^{-135}+29\mu+76955/p+\Pr[\text{the solver outputs a solution}].
```

With Lemma 2, the first three terms sum to less than $2^{-134.6}$. For a reduction in strict time, stopping the solver after $120/d$ runs adds $d$, by Markov's inequality. No property of $H$ is used. [A script](../../code/recursion/module-sis-closed-merge/constants.py) evaluates [the constants](../../code/recursion/module-sis-closed-merge/constants.out) of Sections A to D.

The last term is at most the sum of the advantages against the two problems, since a solver for one can draw the other key itself. To price it, model an advantage as at most expected time divided by the classical core-SVP cost $2^{0.292\mathfrak{b}}$, at the block sizes $\mathfrak{b}$ of Section F, and let a run take $T$ such operations. At our estimates the block size 800 governs, and the bound is $120T/2^{233.6}$, which stays below $2^{-134.6}$ up to $T=2^{92}$. Modulus switching guarantees less and costs factors of 3 in advantage and $3/2$ in time. There 425 governs, and the bound is $540T/2^{124.1}\approx T\cdot 2^{-115}$, which exceeds $2^{-134.6}$ for every $T$ and reaches $1/2$ at $T=2^{114}$. If the model is granted only for strict time, the best $d$ leaves $2^{-112.3}\sqrt{T}$, even at 800. The same script computes these figures.

The game has one draw of the last challenge, which Lemma 8 promises an honest prover to pass only with probability above 0.34. If the prover may try 256 nonces, the $2^{-134.6}$ becomes $2^{-128.7}$, at up to 256 times the runs (Theorem C of [the lattice merge proof](lattice-proof-node.md)). The extractor rewinds the prover, so the theorem is for classical provers. [Our quantum bound for a fold](../quantum-proofs/quantum-lattice-fold-extraction.md) is for another proof, with a taller key and Module-LWE.

Rewinding the last challenge opens every column. But a sumcheck is sound only for columns fixed before its challenges, and we learn ours at the end. Binding bridges the gap: if the columns could still vary once their digest was sent, two extractions from that point would disagree and give a solution.

*Proof.* **Step 0 (digests bind).** Take two proofs in $\mathcal{R}$ with the same $h_1$. If the bits under it differ, their difference solves Ring-SIS. Otherwise the commitments agree, and then the opened columns agree or Lemma 1 gives a solution. So the two proofs read the same $`\mathsf{G}_1`$, or yield a solution. After padding with zero rows, the same holds for $h_2$ and $U_Y$, and for $h_3$ and $`\mathsf{G}_3`$.

**Step 1 (the extractor $\mathcal{X}$).** Run the prover once. On $\mathcal{S}$, for each $j$, rewind to the last challenge and redraw $c_j$ alone until $\mathcal{S}$ recurs, with $`c'_j`$ and $z'$. Let $\pi$ be the probability that $c_j$ succeeds, given everything else. The loop is entered with probability $\pi$ and then takes $1/\pi$ expected runs, so it costs one run, given any earlier state. Within the loop $`c_j-c'_j`$ is a non-unit with probability at most $\mu/\pi$, so overall with probability at most $\mu$.

Unless Step 0 yields a solution, both runs read the same $U_j$ and $V_j$. Then $`(z-z',c_j-c'_j)`$ is a loose opening of $U_j$, and its opened column $s_j$ has $`\tilde{s}_j(r)=V_j`$. For $S_3$ these columns equal those in $o$, or Lemma 1 yields a solution. The extractor outputs the tuple of Step 4. Let Bad be the event that $\mathcal{S}$ holds, all the differences are units, no solution was met, and the output is not good. It is efficiently decidable.

**Step 2 (fixing the columns in time).** Let $`\mathrm{st}_l`$ be the keys, the tape and the challenges before $h_l$. Let $W^{(l)}$ be what $h_l$ binds: $W^{(1)}$ is $`\mathsf{G}_1`$ with the 28 opened columns other than $Y$, $W^{(2)}=(U_Y,s_Y)$ and $`W^{(3)}=\mathsf{G}_3`$. The solver runs $\mathcal{X}$ and outputs any solution met. On Bad, for each $l$, it repeats $\mathcal{X}$ from $`\mathrm{st}_l`$ until Bad recurs, and gets $W^{\prime(l)}$. As in Step 1, each of the three loops costs 30. If $W^{\prime(l)}\ne W^{(l)}$, then Step 0 or Lemma 1 gives a solution.

It remains to bound Bad with $W'=W$. Imagine that in $\mathcal{X}$, right after $h_l$, a hidden sample $\hat{W}^{(l)}$ is drawn from the distribution of $W^{(l)}$ given $`\mathrm{st}_l`$ and Bad (or is zero, if Bad is impossible). Given an execution in Bad, the $\hat{W}^{(l)}$ have the joint distribution of the $W^{\prime(l)}$. So it suffices to bound Bad with $\hat{W}=W$, in an experiment where each challenge is uniform given all earlier messages and samples.

**Step 3 (all the equations hold).** Evaluate everything on $\hat{W}$, and work backward through the protocol. Each item excludes the event that a nonzero polynomial, fixed before a challenge, vanishes at it. With individual degrees $d_l$, that has probability at most $\sum d_l/p$. The degrees are in parentheses.

1. The vectors $`\lambda^{*},b^{*}`$ precede $\varrho$ and the proof's own claims are true, so $`\lambda^{*}=\tilde{\Lambda}(r,\cdot)`$ and $`b^{*}=\tilde{B}(r,\cdot)`$ ($87+63$).
2. Then (V2) uses the true summand, which was fixed before the rounds, so $`\Delta_{\mathrm{row}}=0`$ ($11\cdot 3$).
3. As a polynomial in $(\theta,\alpha,\tau')$, $`\Delta_{\mathrm{row}}`$ has coefficients that were fixed earlier, so they vanish ($10+6+2047$). Hence $`\bar{m}_t=\tilde{m}_t(x)`$, $`\bar{m}_{J,t}=\tilde{M}_t(x;r_J,\varrho_J)`$, the key claims $`v'_J`$ are true, and $y^{(l)}=S_l(\eta)$. The link term, the test term and each row's bit term vanish at $\eta$.
4. Then (V1) uses the true summand, so $`\Delta_{\mathrm{gate}}=0`$ ($15\cdot 6$). Its coefficients in $(\gamma,\tau)$ are fixed by $\hat{W}^{(1)}$, so they vanish ($3+32767$). Hence $e$ satisfies the matrices, and the wiring claims $v_J$ are true.
5. The challenge $\eta$ follows $\hat{W}^{(1)}$, $\zeta$ and $\hat{W}^{(2)}$. So all the links hold ($6143$), $\sum y_iT^i$ is the polynomial of Lemma 4 ($2047$), all cells of the bit columns are bits ($894$, for the first row with a non-bit), and (V3) and (V4) are identities of polynomials ($16383+2\cdot 8191$).

The degrees sum to 76,955. Now $|y_i|\le 2^{35}$, and $(z_1,z_2)$ precedes $\zeta$. So by Lemma 4, except with probability $2^{-135}$, all cells of $z_1$ and $z_2$ have size at most $2^{112}$.

**Step 4 (reading the children).** Outside these events $\Xi[992]=1$, so (C1) to (C6) hold. The 5,120 top cells of the $P$ columns and $\mathrm{Nm}$ are bits that sum to 0 modulo $p$, so they vanish. Each word of these columns is then an integer below $`2^{254}<p`$ that is congruent to the word it is linked to. So $`P_{J,1},P_{J,2},\mathrm{Nm}`$ hold exactly the bits of those commitments.

We assemble $o_J$ as follows. Its digests and $U_Y$ come from $\Xi$, and its scalars and challenges from the wires. Its $U_a,U_b,U_c$ are the commitments to its stage columns and its set's commitments are $`U_{S_J}`$, all with the openings of Step 1. Its fold is $z_J$, as centered integers. Then we check the relation.

- *Digests and challenges.* The links for $\mathrm{pre}$ give the digests. By (C2), the challenge words read as integers below $2^{254}$ or $5^{96}\kappa_5\le p$, with base-5 digits in $[0,4]$, so the challenges are those of $`\mathcal{R}_H`$.
- *The five checks.* By (C4), $\eta_J$ is the child's $\eta$, so $\Xi$ holds the true $\zeta_t(\eta^g)$. If $f_J=1$, then (C1) gives $\mathrm{Ver}$.
- *The norm.* The integer $`\Vert z_J\Vert^2\le N2^{224}<p`$ is congruent to a value in $[0,b_z^2]$ by (C5), so $\Vert z_J\Vert\le b_z$.
- *The fold and the claims.* The links and (C3) give $Az_J=\sum c_jU_j$ and $`\tilde{z}_J(r_J)=\sum c_jV_j`$. The child's two claims are those of items 3 and 4 of Step 3.

With flags that are bits, (V3) is the set identity, and $S_3\ne 0$ forces $S_1,S_2\ne 0$. By (V4), $S_J=1$ if $f_J=0$, and (C5) and (C6) give the rest of the step. So the output is good, which contradicts Bad. ∎

The children satisfy $`\mathcal{R}_H`$ for the *same* matrices because their wiring claims were checked against the parent's own $`\lambda^{*}`$. The digest $vk$ plays no part in that.

The proof is on paper. Besides Lemmas 3 and 4(a), [Lean](../../lean/recursion/polynomial-oracle-folding/) proves two of its steps: binding, given the operator norm (`loose_opening_binds`), and the lift of the norm to the integers (`norm_lifts`).

### Every tree has leaves

Going from a proof to its children is of little use unless the descent ends. That is what the count is for.

**Lemma 6 (the base is reached).** Let $\mathcal{O}$ be a set of proofs, each with a chosen good tuple whose children with $f_J=1$ lie in $\mathcal{O}$. Then the tree below $o\in\mathcal{O}$ has exactly $\mathrm{count}(o)$ nodes, $o$ included. The $S_3$ of $o$ is monic and splits into linear factors, whose roots are values $a_1$ inserted in that tree.

*Proof.* Every count in $\mathcal{O}$ lies in $[1,2^{40}]$, so $\mathrm{count}=f_1n_1+f_2n_2+1$ holds over $\mathbb{Z}$, and children have smaller counts. Induct, using unique factorization in the set identity. ∎

The 40-bit range matters. Merging a proof with itself roughly doubles its count, and without the range [a chosen sequence of valid merges](../../code/recursion/module-sis-closed-merge/constants.py) wraps it around $p$ to 1 at depth 302. With the range, the 40th nested self-merge is refused; the header has room for a 248-bit range. The sets are multisets: a merge does not check that they are disjoint, and leaves that to consensus.

### What a proof gives away

**Proposition 7 (no hiding; names).** (a) If $c_j\ne 0$ and row $i$ of every other column is known, then an honest $z$ reveals row $i$ of $s_j$.

(b) Add a carry to a column of $S_3$, that is, 256 to a byte of an element and $-1$ to the next byte of that element, and run the honest prover with this column. Let the words under the digests and the name stay below $2^{254}$, and let the fold have norm at most $b_z$. Then the proof lies in $\mathcal{R}$, with the same set and another name, unless a solution or a collision of $H$ is found.

*Proof.* (a) Subtract the known rows, and divide $`c_js_{j,i}`$ by $c_j$ in the domain $R$.

(b) The readings of the column, and so the set, are unchanged. The prover computes $`U_{S_3}`$, $\mathrm{Nm}$, the name, the header, the digests, the challenges, the values $V_j$ and the fold afresh, so the equations on them hold. Every other equation sees the column through its readings. The commitment changes, or else the carry, of norm below 257, is a solution. So the digest changes, or we have a solution. Then the name changes, unless $H$ collides. ∎

By (a), a proof with no children reveals $sk$ if no other column depends on it in the row that holds it. [A short program](../../code/systems/lattice-node-design/tests/witness_leak.cpp) reads a step's secret in this way from an unmasked proof of the lattice-node design. Part (b) concerns children. The check outside the circuit, described next, opens a proof's set with canonical bytes, but a parent's columns $S_1,S_2$ may carry. Since a header hashes the name and the children's headers, one history can end in several headers.

### Honest merges succeed

A real proof carries $`\mathsf{G}_1`$, $`\mathsf{G}_3`$ and $S_3$ as field elements, and their centered bytes serve as the openings. The *decider* checks such a proof outside the circuit. It first parses it: words must be below $p$, the words of digested commitments below $2^{254}$, unused cells zero, and the set monic. Each byte column that a parent will fold, except the high digit, must have squared norm within the *cap* of $6000N$. The decider then checks $`\mathcal{R}_H`$ with those openings, comparing commitments under a private uniform linear functional, with error $2^{-254}$ per comparison. It does not recompute the name or the header.

The cap limits what a malicious child can add to its parent's fold. Parsing the children caps twelve of the parent's columns: the two low digits, the six stage columns and the four columns of $S_1$ and $S_2$. The next lemma asks the same of the two columns of $S_3$, which must meet the cap for the parent's own proof to parse.

**Lemma 8 (the fold passes).** Let all byte cells have size at most 128, let those 14 columns obey the cap, and let both children's folds have norm at most $b_z$. Let the six wire columns and seven bit columns have squared norm at most $33000N$ in total, and at most $40000\cdot 64$ in each row. Then with probability above 0.34 over $c$, we have $\Vert z\Vert\le b_z$ and every cell of $z$ lies in $[-32639,32639]$, so that it fits two centered bytes.

*Proof.* A high digit column has norm at most $`(b_z+\sqrt{6000N})/256<\sqrt{374N}`$. The coefficients of $c$ are independent, with mean 0 and variance 2. So $`\mathbb{E}\Vert z\Vert^2=128\sum\Vert s_j\Vert^2<0.6353\,b_z^2`$, and by Markov's inequality the norm fails with probability below 0.6353.

For the cells, a coefficient $x$ of $c$ has $\mathbb{E}e^{\lambda x}\le e^{\lambda^2}$, because $2(1+4^t)/5\le(2t)!/t!$ for $t\ge 1$. So if row $i$ has squared norm $64a_i$ over all the columns, some cell of $z_i$ overflows with probability at most $\psi(a_i)=128\exp(-32639^2/(256a_i))$. This function is convex and increasing below $2\cdot 10^6$. Write $a_i\le 40000+u_i+w_i$. The capped columns contribute $`u_i\le u^{*}=14\cdot 128^2`$, with mean at most 84,000 over the rows, and the high digits $w_i\le 2\cdot 128^2$, with mean at most 748. By convexity,

```math
\psi(a_i)\le\psi(40000+u_i)+\psi(40000+u^{*}+w_i)-\psi(40000+u^{*}).
```

Bounding each of the first two terms by its chord, the sum over the rows is at most 0.024. ∎

If 256 nonces act as independent draws, all of them fail with probability below $2^{-153}$. A prover is also stuck if a word of the six digested commitments, or one of the 35 words for the $\zeta_t$, is $2^{254}$ or more. If these 1,571 words are uniform, that has probability $2^{-118.3}$. Beyond this, completeness assumes that the prover's own columns meet the lemma's bounds, that its output parses, and that the floating-point transforms in its commitments round correctly.

### From one merge to a system

Theorem 5 starts from uniform challenges and ends with hashed ones, so it does not chain. Every proof's circuit contains the permutation of $H$, so no random-oracle statement covers the system, even at depth one. This gap is usual in recursive proofs: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out succinct arguments about computations that call the oracle, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail when a circuit computes the hash. Even granting the heuristic, nested extraction costs $30^{\mathrm{depth}}$ runs. So extraction from a deep tree is an assumption, and we have no round-by-round bound.

The sponge's capacity, the name and the header are each one field element. As a guide to what that allows, the bound $25Q^2/p$ of [Chiesa and Orrù](https://eprint.iacr.org/2025/536) for $Q$ queries to an ideal permutation reaches 1 at $Q=2^{124.7}$. They state it for a sponge that overwrites its state, whereas ours adds to it. Let the keys be expanded from fixed tags, with entries below $2^{254}$. If the entries are uniform there, probabilities over the keys grow by a factor of at most $(p/2^{254})^{655360}\approx 1+2^{-109.6}$.

The proof of Theorem 5 holds for each pair of keys. But its last term is an advantage against the problems of Section A only if a reduction can hand the prover its own instance as the key. The modulus switch of Section F needs the same. For expanded keys, that takes the expanding hash to be a programmable random oracle, with the 655,360 entries planted at the start. That hash can be one that the circuit does not compute, SHA-256 for instance. Outside that model the assumption is about one fixed pair of keys, on which an attacker can work in advance.

We sketch two things that a full system would add.

**Binding the parameters (sketch).** In Section B, $a_1$, the name and the header are hashed without $p$, the circuit's shape, the matrices or the keys' seeds. Only the transcript starts from a hash of the shape, and $vk$ is a digest of the matrices and keys, which the decider compares. This does not touch Theorem 5, but it matters to the heuristic once there are several parameter sets. We would have the decider require $vk=H(p,\text{shape},\text{matrices},\text{seeds})$, and start each sponge's capacity from $vk$ and a role tag, reading $vk$ from its message word rather than from a constant in the matrices. A value that must outlast a change of circuit, such as $a_1$, would take a fixed tag in place of $vk$.

**Several step circuits (sketch).** We could index the matrices by a bit string that $\mathrm{Ver}$ checks, and extend the row sumcheck over it. Or each step could have its own block of constraints on shared wires, with its weight multiplied by a range-checked selector. [The lattice merge proof](lattice-proof-node.md) develops a circuit that serves many steps.

### Three changes for hiding

Hiding will call for shifted challenges, blinded digests and a mask on the fold. None of these three, in the following form, disturbs the proof of soundness.

**Lemma 9 (three edits keep Theorem 5).** Edit the merge as follows.

- (E1) $`\mathsf{G}_1`$ holds a vector $\sigma$, and the $i$-th challenge in $\mathbb{F}$ is the drawn or hashed value plus $\sigma_i$.
- (E2) The digests also read blinder bits, on further rows of $B$.
- (E3) $`\mathsf{G}_3`$ holds a pair $(U_0,V_0)$, which is added to $\sum c_j(U_j,V_j)$ and which no other check reads.

If the relations, the links and (C) are edited to match, with the blinder cells in a bit column, then the proof of Theorem 5 stands for the wider $B$, with the degrees, the numbers of folded columns and rounds, and the norm for Ring-SIS taken from the edited merge.

*Proof.* In Step 0, the pairs of bits and blinders agree or differ by a solution. So rewound runs share $\sigma$, the shifted challenges and $(U_0,V_0)$, which cancels in Step 1. In Step 3, $\hat{\sigma}$ is part of $\hat{W}^{(1)}$, so a uniform value plus $`\hat{\sigma}_i`$ is uniform given the past. Step 4 reads the new items from linked cells. ∎

The lemma does not cover a folding challenge $c$ that is itself read from shifted words. There the extractor must learn $\sigma$ before it can redraw one $c_j$. Theorem 7 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) and Theorem C′ of [the lattice merge proof](lattice-proof-node.md) prove that case, at the cost of one more run, and give the counts for their circuit.

## D. Lemmas for hiding

A release should hide its input even from someone who can guess it, such as whoever made the children. So far there are many ways to test a guess: recompute a commitment, recompute a challenge, or read the fold. This section gives the lemmas with which [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) closes them off. Two ideas do most of the work.

**Random carries.** Many digit vectors read as one number. In base 16, with the lowest digit first, $(1,0,0)$, $(17,-1,0)$ and $(1,16,-1)$ all read as 1. They differ by carries, and the carries form a lattice. So the prover can draw a column from a Gaussian on all the vectors with the right readings. The circuit sees only the readings. The commitment sees the carries too, and they blind it.

Carries also make the fold cheap to mask. Following [Lyubashevsky](https://eprint.iacr.org/2011/537), one hides a vector by adding a Gaussian mask and rejecting some outcomes. A typical entry of the mask has to exceed the norm of the whole vector, which for a fold is about $2^{20}$, so the sum would be far too long to fold again. But in our example the vectors that read as 1 lie on a plane, and the plane for 0 is less than $1/256$ away. Once the mask has blurred the lattice points, that gap is all that rejection has to hide. In the hiding release, the gap for a whole fold is below 64.

**Committed shifts.** A hashed challenge is a fingerprint of everything that went into the hash. So the prover first commits to a uniform *shift* $\sigma_i$ for each challenge, and then uses the hash's output plus $\sigma_i$. If the commitment hides the shifts statistically, the hash cannot respond to them, and the shifted challenges are close to uniform whatever the hash is.

The lemmas below make this precise, and add a mask for the row sumcheck.

### Smooth lattices

Let $\rho_s(x)=e^{-\pi\Vert x\Vert^2/s^2}$. The Gaussian $`D_{Z,s}`$ of *width* $s$ is the distribution on a set $Z$ proportional to $\rho_s$. For a lattice $K$, with dual $`K^{*}`$ in its span, put $`\Theta_s(K)=\rho_{1/s}(K^{*})`$. This is at least 1 and decreases in $s$. When it is close to 1 we call $K$ *smooth*: a Gaussian of that width gives every coset of $K$ nearly the same weight.

We fix $`s_{*}=5.86`$, at which $`\Theta_{s_{*}}(\mathbb{Z})\le 1+\epsilon_1`$ with $\epsilon_1=2^{-154.6}$. Carries in base 16 stretch a lattice by at most 17, so we also fix $`s'=17s_{*}`$. The first lemma collects standard facts.

**Lemma 10 (Poisson facts).** Let $K$ have rank $m$, and let $t$ lie in its span.

(a) Let $q$ be a positive definite form with $q(x)\le\Vert x\Vert^2/s^2$, and let $\Theta_s(K)=1+\epsilon$. Then $`\sum_{x\in K+t}e^{-\pi q(x)}`$ is within a factor $1\pm\epsilon$ of a constant that does not depend on $t$.

(b) We have $\rho_s(K+t)\le\rho_s(K)=s^m\Theta_s(K)/\det K$. The points of $K+t$ of norm above $a$ contribute at most $2^{m/2}e^{-\pi a^2/2s^2}\rho_s(K)$ to $\rho_s(K+t)$.

(c) If $E$ is injective, with operator norm at most 17, then $`\Theta_{17s}(EK)\le\Theta_s(K)`$.

(d) Let $K_1$ be the intersection of $K$ with the span of $K_1$, and let $\mathrm{pr}$ project onto the orthogonal complement of that span. Then $`\Theta_s(K)\le\Theta_s(K_1)\Theta_s(\mathrm{pr}\,K)`$.

*Proof.* (a) By Poisson summation, the sum is a constant times $`\sum_{y\in K^{*}}e^{-\pi q^{*}(y)}e^{2\pi i\langle y,t\rangle}`$, and the dual form has $`q^{*}(y)\ge s^2\Vert y\Vert^2`$.

(b) The first part is the same formula. For the tail, $`\rho_s(x)=\rho_{\sqrt{2}s}(x)^2\le e^{-\pi a^2/2s^2}\rho_{\sqrt{2}s}(x)`$, and $`\rho_{\sqrt{2}s}(K)\le 2^{m/2}\rho_s(K)`$.

(c) The map $y\mapsto E^{\top}y$ is a bijection of the duals, with $\Vert E^{\top}y\Vert\le 17\Vert y\Vert$.

(d) Summing fiber by fiber, (b) gives $`\rho_s(K)\le\rho_s(K_1)\rho_s(\mathrm{pr}\,K)`$, and $`\det K=\det K_1\det\mathrm{pr}\,K`$. ∎

### Gaussian cells have uniform values

Besides the fold and the sumchecks, a proof shows two things about a column $x$: its commitment $U$ and its value $V$ at a point $r$. We write $\Phi_r(x)=(Ax,\tilde{x}(r))$ for the pair. Gaussian cells cannot make the value uniform at every point, since at a Boolean point it is just one row of small cells. The next lemma shows that bad points are rare.

Each of the 64 coefficients of $V$ depends only on one cell position, taken down the rows. So the lemma treats a single coefficient, and its $x$ is a vector of integers. Its $\delta_s(r)$ measures the bias: the coefficient equals each element of $\mathbb{F}$ with probability within a factor $1\pm\delta_s(r)$ of $1/p$.

**Lemma 11 (multilinear values).** Let $`x\gets D_{\mathbb{Z},s}^{2^l}`$, where $l\ge 2$ and $4l^2\le p$. Let $\vartheta$ be the largest probability that one coordinate lies in a given class modulo $p$, and let $\Psi=l(2\vartheta)^{2^{l-2}}$. Put

```math
\delta_s(r)=p\Pr[\tilde{x}(r)=0]-1,\qquad\delta_s(r,r')=p^2\Pr[\tilde{x}(r)=\tilde{x}(r')=0]-1.
```

Both are nonnegative, and for independent uniform points,

```math
\mathbb{E}\delta_s(r)\le 2l^2/p+\Psi+p\vartheta^{2^l},\qquad\mathbb{E}\delta_s(r,r')\le 5l^2/p+p^2\Psi.
```

*Proof.* Each is the sum of the means of the nontrivial characters, and these are nonnegative by Poisson summation.

For the bounds, fix $x$ and draw the point instead. Setting the last $t$ variables to bits cuts $x$ into $2^t$ blocks. Let $q_t$ be the probability that the extensions of all the blocks vanish at a uniform point of $\mathbb{F}^{l-t}$. Splitting off the last variable gives $q_0\le 1/p+q_1$.

For $`1\le t<l`$, let $u,w\in\mathbb{F}^{2^t}$ list the values of the two halves of each block. Either $u=w=0$, or at most one $\varrho$ has $(1-\varrho)u+\varrho w=0$, and if one does, all the $2\times 2$ minors of $(u,w)$ vanish. A minor that is a nonzero polynomial in the point vanishes with probability at most $2l/p$. So

```math
q_t\le q_{t+1}+(2l/p+1[\mathcal{E}_t])/p,
```

where $`\mathcal{E}_t`$ says that all the minors vanish identically. At Boolean points, $`\mathcal{E}_t`$ forces $2^{l-2}$ minors on disjoint coordinates of $x$ to vanish, and each does so with probability at most $2\vartheta$. Finally, $q_l=1[x\equiv 0]$. Averaging over $x$ gives the first bound. Outside all the $`\mathcal{E}_t`$ we have $x\not\equiv 0$ and $pq_0\le 1+2l^2/p$, which gives the second, since that mean is $p^2\mathbb{E}q_0^2-1$. ∎

By Lemma 10(b), $\vartheta\le\rho_s(p\mathbb{Z})/s$. For the $2^{11}$ rows of a column, $l=11$, and at $`s=s_{*}`$ the two bounds are $2^{-246}$ and $2^{-244.7}$.

[Lean](../../lean/recursion/module-sis-closed-merge/) proves both bounds for primes $p\ge s^2$, with $1/s$ in place of $\vartheta$ and a further term $p^2s^{-2^l}$ in the second (`mle_zero_gauss`). It proves that both quantities are nonnegative (`mle_zero_gauss`, `two_point_nonneg`), and the two figures at our prime (`lemma11_pasta`).

### Masked columns

A column with random carries is *masked*. We use two kinds, for field elements and for a child's fold. Each kind has a lattice $\Lambda$ (no relation to the table of Section B), and its cells are drawn from the Gaussian of width $s$ on the coset of $\Lambda$ with the prescribed readings.

- In an *element column*, row $i$ reads as $\mathrm{rd}(s_i)=\sum 16^us[i,u]\in\mathbb{F}$. The lattice $\Lambda_E$ consists of the columns that read as zero.
- A *digit block* is six columns $s_t$, which together read as $`\sum_{t<6}16^ts_t\in\mathbb{Z}^N`$. The lattice $\Lambda_Z$ consists of the blocks that read as zero.

A carry at cell $u$ adds a multiple of $(16-X)X^u$ to its row, and an element column can carry at the cells $`\mathcal{T}_E=\{0,\ldots,62\}`$. A digit block carries from one column to the next, at any of $`\mathcal{T}_Z=\{0,\ldots,63\}`$. We first show that Gaussian cells in these positions have a nearly uniform commitment and values, and then pass from the carries to the columns.

**Lemma 12 (regularity).** Let $\mathcal{T}$ range over the sets of cells that include all 32 even ones, and let $f\le 2$. Given $f$ points, map the integer columns supported on the cells $\mathcal{T}$ to their commitment and their $f$ values, in $R_p^4\times(\mathbb{F}^{\mathcal{T}})^f$. Let $K$ be the kernel, and let $\delta$ be $`\delta_{s_{*}}`$ of the points, or 0 if $f=0$. For all but a fraction $2^{-8000}$ of keys $A$, for all such $\mathcal{T}$ and $f$, and at all points with $\delta\le 1/64$, the map is onto and

```math
\Theta_{s_{*}}(K)\le\exp(64\delta+|\mathcal{T}|n\epsilon_1+2^{-9000}).
```

*Proof.* Let $k$ be such a column with cells from $`D_{\mathbb{Z},s_{*}}`$, and put $\varpi=p^{256+f|\mathcal{T}|}\Pr[k\in K]$. This is a sum of nonnegative means of characters. Those that ignore the commitment sum to $(1+\delta)^{|\mathcal{T}|}$, and we call the sum of the others the *excess*. Over $A$, we have $\Pr[Ak=0]=p^{-256+4j}$, where $j$ counts the slots at which all rows of $k$ vanish. So the mean excess is at most $p^{256+f|\mathcal{T}|}\Pr[j>0]$.

Let $t=32$ be the number of even cells. Fix a slot, a row and its odd cells. Two even parts that make the row vanish at that slot differ by a nonzero $g(X^2)$, where $g$ lies in a prime ideal above $p$ of $\mathbb{Z}[Y]/(Y^{32}+1)$. So $p$ divides the field norm of $g$ in that ring. That norm is at most $\Vert g\Vert^{32}$, so $\Vert g\Vert>240$, and at most one such even part has norm below 120. By Lemma 10(b), the row vanishes with probability at most $`s_{*}^{-t}+2^{-934}`$.

Thus $`\Pr[j>0]\le 64(s_{*}^{-t}+2^{-934})^n`$, and the mean excess is below $2^{-69000}$. By Markov's inequality and a union bound over the $2^{32}$ sets and the $p^{11f}$ choices of points, the excess is at most $2^{-9000}$ outside the stated fraction of keys. Then $`\varpi<3`$. If the map were not onto, $p$ characters would have mean 1, giving $\varpi\ge p$. So it is onto, and Lemma 10(b) gives $`\Theta_{s_{*}}(K)=\varpi\,\Theta_{s_{*}}(\mathbb{Z})^{|\mathcal{T}|n}`$. ∎

Once a masked column's commitment and value are shown, its cells can still move along $\Lambda^0=\Lambda\cap\ker\Phi_r$. We need even this smaller lattice to be smooth.

**Lemma 13 (masked columns).** Take $A$ as in Lemma 12, and a point $r$ with $`\delta=\delta_{s_{*}}(r)\le 1/64`$. Put $\epsilon=64\delta+N\epsilon_1+2^{-9000}$. Then $`\ln\Theta_{s'}(\Lambda^0)`$ is at most $\epsilon$ for an element column and $5\epsilon$ for a digit block. The image $\Phi_r(\Lambda)$ is $`\{\mathrm{rd}(V)=0\}`$ for an element column and $`\{\sum 16^t(U_t,V_t)=0\}`$ for a digit block. Under the commitment alone, $\Lambda_E$ maps onto $R_p^4$, and the bound holds with $\delta=0$.

*Proof.* The element $16-X$ has field norm $2^{256}+1$, which $p$ does not divide, so it is a unit of $R_p$. Its operator norm is at most 17.

The columns whose rows read as zero over the integers are $(16-X)k$, with $k$ supported on $`\mathcal{T}_E`$. By Lemma 12 they map onto $`R_p^4\times(16-X)\mathbb{F}^{\mathcal{T}_E}`$, the pairs whose $V$ reads as zero, with kernel $K_1=(16-X)K$. Every column of $\Lambda_E$ has such a pair. So its integer readings, which range over $(p\mathbb{Z})^n$, also occur in $\Lambda_E^0$.

Projecting $\Lambda_E^0$ orthogonally to $K_1$ leaves just those readings, and the projection is $\mathbb{Z}^n$ scaled by $`p/\Vert(16^u)_u\Vert<5`$. Parts (c) and (d) of Lemma 10 give the bound, since the ranks $63n$ and $n$ add up to $N$.

The lattice $\Lambda_Z$ is the image of $`(k_0,\ldots,k_4)\mapsto(16k_t-k_{t-1})_{t<6}`$, where $`k_{-1}=k_5=0`$. This map has norm at most 17. On commitments and values it is a bijection onto the stated set, so $\Lambda_Z^0$ is the image of $K^5$. ∎

The images tell us what the carries leave exposed. An element column gives away one field element, the extension of its readings at $r$. A digit block gives away $\Phi_r$ of the vector that it reads as.

### Masking the row sumcheck

The sumcheck's messages depend on the readings, which carries do not change. So we make a few readings uniform, and build from them a *mask* $F_1$ to add to the sumcheck's own polynomial $F_0$. A row sumcheck of degree $d$ sends $11d$ coefficients in its 11 rounds, and $k_E$ element columns expose $k_E$ more field elements. We free exactly $11d+k_E$ readings. With the sum of the mask, which must be sent before the mask's weight $\gamma'$ is drawn, the verifier sees one element more than that, and its last check is one equation. So if that equation is affine and nontrivial, if every choice of the free readings gives an accepting transcript, and no two give the same one, then each accepting transcript comes from exactly one choice.

**Lemma 14 (sumcheck mask).** Let $a_j\in\mathbb{F}^n$, for $`j<k_E`$, be the readings of the element columns, and let $1\le d\le k_E$. The *unknowns* are $a_j[0]$ for all $j$, and $`a_e[\mathbf{e}_i]`$ for $`e<d`$ at the 11 rows $`\mathbf{e}_i`$ whose index has a single bit set. Let

```math
F_1=\sum_{e<d}\tilde{a}_e(X)\prod_i(1-X_i)^e.
```

Let $F_0$ have degree at most $d$ in each variable, and be affine in the unknowns, with a fixed linear part. Map the unknowns to the sum $\sum F_1$ over the cube, the $11d$ coefficients sent in the sumcheck for $F_0+\gamma'F_1$ with challenges $r$, and the $`\tilde{a}_j(r)`$. This affine map is injective for all but a fraction $11(d+1)/p$ of the pairs $(\gamma',r)$, and the exceptions depend only on that linear part.

*Proof.* Assume that all $r_i\ne 1$, which excludes a fraction $11/p$. First let $F_0=0$ and $\gamma'=1$. Take a vector in the kernel, with all other readings zero, so that every round polynomial vanishes. For $j\ge d$ we have $`\tilde{a}_j(r)=a_j[0]\prod(1-r_i)`$, so $a_j[0]=0$.

For the first $d$ columns we go backward through the rounds. Put $`P_i=\prod_{i'<i}(1-r_{i'})\ne 0`$ and $`\lambda_{e,i}=\tilde{a}_e(r_1,\ldots,r_i,0,\ldots,0)`$. Suppose that $`\lambda_{e,i}=0`$ and $`a_e[\mathbf{e}_{i'}]=0`$ for all $e$ and all $i'>i$, as holds at $i=11$. With $Z=1-X$, the polynomial of round $i$ is $`\sum_eZ^e(g_e+g'_eZ)`$, where

```math
g_e=P_i^{e+1}a_e[\mathbf{e}_i],\qquad g'_e=P_i^e\lambda_{e,i-1}-g_e,\qquad g_e+g'_e(1-r_i)=P_i^e\lambda_{e,i}=0.
```

Since it vanishes, $`g'_{d-1}=0`$ and $`g'_{e-1}=-g_e`$. So all of these are zero, from $e=d-1$ down, and the supposition passes to $i-1$. At $i=0$ it gives $a_e[0]=0$.

So some maximal minor of this map is nonzero. For general $F_0$, only the sent coefficients depend on $\gamma'$. The same minor is then a polynomial in $\gamma'$ of degree at most $11d$, with that nonzero value as its leading coefficient. ∎

[Lean](../../lean/recursion/module-sis-closed-merge/) proves the lemma for any degree and number of rounds (`readings_injective`), and the count that precedes it (`onto`). Injectivity alone hides nothing, and `mask_hides` joins the two for $d\ge 2$ and linear claims on the other readings. Outside the exceptions and $\gamma'=0$, the free readings are in bijection with the accepting transcripts, a set that depends on the other readings only through the claimed sum. The hiding release takes $d=3$ with the bits of the row index flipped. Its Lemma 4 adapts the last step to a mask weighted by a power of $\theta$, where $F_0$ depends on $\theta$ too. That form needs its own count, which Lean proves as `readings_injective_power` and joins to the bijection in `mask_hides_power`.

### Blinding the challenges and the fold

A masked column is one way to commit to the shifts without showing them to the hash. Another is to blind the digest with random bits, by the leftover hash lemma.

**Lemma 15 (lossy digest, shifted challenges).** (a) Let the *blinder* $\xi$ be 8,640 uniform bits, on 135 further rows of $B$. The $\chi^2$-divergence of $\mathrm{dg}(\xi)$ from uniform exceeds $2^{-300}$ for at most a fraction $2^{-211}$ of keys.

(b) Let $h$ and $\sigma$ be uniform, and independent of each other and of a random tape. If challenge $i$ is $\sigma_i$ plus a function of $h$, the tape and the earlier challenges, then the challenges are uniform, and independent of $h$ and the tape.

*Proof.* (a) A nonzero ternary polynomial of degree below 32 has field norm at most $`32^{16}<p`$, so it is a unit. Hence two blinders collide with probability $p^{-32}$ over $B$. The mean divergence is $p^{32}$ times the collision probability, minus 1, which is at most $`p^{32}2^{-8640}<2^{-511}`$. Apply Markov's inequality.

(b) Once $h$ and the tape are fixed, the map from $\sigma$ to the challenges is a triangular bijection. ∎

The two parts join at a small cost. A divergence of $2^{-300}$ is a statistical distance of at most $2^{-151}$. The digest is linear, so with a fresh blinder it is that close to uniform whatever else it covers, $\sigma$ included. If the challenges depend on the blinder only through the digest, (b) then holds up to that distance. The count in (a) needs more than $32\log_2p\approx 8128$ bits of true randomness, so it says nothing about a blinder expanded from a short seed.

[Lean](../../lean/recursion/module-sis-closed-merge/) establishes (a), as `lossy_digest`, for every universal family of these dimensions; the universality of our digest is shown only in the text and is not formalized. Part (b) is proved there as `shift_uniform`, which follows from `shift_tv_eq`: the challenges lie at the same distance as the shifts from being uniform and independent of the tape. The joined statement is `blinded_shift`.

The last lemma is rejection sampling, for a gap $v$ that need not be an integer vector. Weighting a mask $y$ by $\omega$ centers $y+v$ at zero. A prover can keep $y$ only with the *clipped* probability $\min(1,\omega)$, and the lemma shows that clipping loses almost nothing.

**Lemma 16 (rejection).** Let $s_0\ge s'$, $\sigma_0=s_0/\sqrt{2\pi}$ and $\Vert v\Vert\le v_0=\sigma_0/\lambda$. For $`y\gets D_{\mathbb{Z}^N,s_0}`$, put

```math
\omega=\frac{\rho_{s_0}(y+v)}{M\rho_{s_0}(y)},\qquad M=e^{13.5/\lambda+1/(2\lambda^2)}.
```

With $\epsilon_c=2^{-131.4}$, we have $\mathbb{E}(\omega-1)^{+}\le\epsilon_c/M$ and $\mathbb{E}\min(1,\omega)\in[1-\epsilon_c,1]/M$.

*Proof.* The sums $`\rho_{s_0}(\mathbb{Z}^N+t)`$ all agree within a factor $1\pm 2^{-1000}$, and the largest is at $t=0$. So $`M\,\mathbb{E}\omega\in[1-2^{-999},1]`$.

With $y'=y+v$, the event $\omega>1$ forces $`-\langle y',v\rangle>13.5\,\sigma_0v_0`$. Under $`D_{\mathbb{Z}^N+v,s_0}`$, completing the square gives $\mathbb{E}e^{-t\langle y',v\rangle}\le(1+2^{-998})e^{t^2\sigma_0^2v_0^2/2}$. So there the event has probability at most $2^{-131.46}$, which bounds $`M\,\mathbb{E}[\omega;\omega>1]`$. ∎

## E. What a release has to change

A release has two layers. An *inner* proof does the real work and never leaves its maker. An *outer* proof verifies it, keeps the inner fold and messages in masked columns, and is handed on. Each release needs a fresh inner proof, and an attempt that the rejection of Lemma 16 drops must never be shown. Masks alone do not make the merge of Section B hide, for three reasons.

**The header and the count record history.** A parent reads both, so both are public. Barring a collision of $H$, the header fixes the headers of the children present, $a_1,a_2,a_3$, the flags and the name, and $a_1$ in turn fixes $sk$. All that is left to hide is which proofs of the children were used. To hide more, a step needs a header that is not chained to its children's, and another decreasing measure in place of the count of Lemma 6. Section D of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) weighs the choices.

**A name can be a tag.** A set can have several names (Proposition 7). So a public name must be recomputed by the decider, or equal data on the chain.

**A retried fold leaks.** A folding challenge that was kept because it made a secret fold short says something about the secret. The hiding release gives up the nonce, and tests its input once, before any challenge.

We sketch another way, which chooses signs as [Ducas](https://eprint.iacr.org/2014/874) does for BLISS. Let the inner prover read $c$ from hidden, shifted challenges and fold with $e_jc_j(X^l)$, where $e$ is a row of a Hadamard matrix and $l$ is a power of 5 modulo 128. The columns of the matrix are orthogonal, so the cross terms of the squared norm cancel in the mean over $e$. The values $\pm l$ cover all odd residues, so the mean of $|\phi(c_j(X^l))|^2$ is $\Vert c_j\Vert^2$ at every complex embedding $\phi$. The mean squared norm over the pairs $(e,l)$ is thus $\sum\Vert c_j\Vert^2\Vert s_j\Vert^2$. From $c$ and caps on the $\Vert s_j\Vert$ alone, the prover can then bound this mean, and tell when the bound is small enough that a short fold must exist, though the pair that it picks must stay hidden. Whether a merge with this choice is sound is open.

## F. Parameters and costs

### The two lattice problems

We estimate each problem by the BKZ block size $\mathfrak{b}$ needed to solve it, as in the [core-SVP method](../../conventions.md#lattices). For rank $\kappa$, degree $d$, modulus $q$ and norm $\beta$, the usual formula is

```math
\log^2\beta=4\kappa d\log q\log\delta(\mathfrak{b}),\qquad\delta(\mathfrak{b})=\left((\pi\mathfrak{b})^{1/\mathfrak{b}}\frac{\mathfrak{b}}{2\pi e}\right)^{1/(2\mathfrak{b}-2)}.
```

Using it at a 255-bit modulus is an extrapolation. So we also apply [the modulus-switch lemma](release-then-absorb.md#lemma-modulus-switch-trading-modulus-for-rank) of the page on releasing and absorbing proofs. It turns a solver for either problem into one for Module-SIS in normal form, at a modulus near $2^{42}$, with a larger norm and a third of the advantage. [A script](../../code/recursion/module-sis-closed-merge/lattice_sizes.py) computes both block sizes. The first is our estimate, and the second is what that lossy reduction guarantees under the same formula. For comparison, ML-DSA-44, -65 and -87 have 423, 638 and 909.

| Key | Norm | Block size | Norm after switching | Block size after switching |
|-|-|-|-|-|
| $A$ | $2^{30.1}$ | 800 | $2^{36.5}$ | 471 |
| $B$ | $2^{8.5}$ | 1,444 | $2^{13.4}$ | 425 |
| $B$, digesting one commitment at a time | $2^8$ | 1,686 | $2^{12.9}$ | 473 |

Rank 3 would lower the estimate for $A$ to 540, and degree 16 that for $B$ to 574. The last row is a variant that would cost 15 of the circuit's 21 spare permutations. Another switch, Lemma M+ of [the lattice merge proof](lattice-proof-node.md), guarantees about 560 for $A$, even at norm $2^{30.6}$.

### Sizes and times

[A count](../../code/recursion/module-sis-closed-merge/constants.out) gives a proof of Section B 572 kB beside its set, at two bytes per cell of the fold. Of these, 262 go to the fold, 232 to $`\mathsf{G}_1`$ and 64 to $`\mathsf{G}_3`$. In the circuit, each child uses 50 permutations of the sponge, whose rate matters. At rate 4 rather than 7 a child would need 85, and the circuit has room for 128 in total. This count does not settle whether it has room for the other checks; the fold of the lattice-node design [uses](../../code/systems/lattice-node-design/fold-check/tables.out) 509 and 510 of the 512 groups in its two halves.

[That design's](../systems/lattice-node-design.md) fold has 31 columns, hashes with Poseidon at rate 4, and cuts the number of permutations with a shorter digest (Part 4 of [the lattice merge proof](lattice-proof-node.md)). On one core of a Xeon Platinum 8375C with AVX-512 IFMA, [it spends](../../code/systems/lattice-node-design/times/tables.out) 23 ms on a step with no child, 38 ms on an identity step and 49 ms on a merge. Across complete runs a merge needs 54–57 ms from small sets to large (68–73 ms without IFMA), meaning the sets account for only a small share of its time. A released proof packs into 497 kB; receiving and checking it requires 24 ms.

### Comparison

Without the fold, our proof is 310 kB of messages, mostly commitments. Published folding steps, at other parameters, send far less. Leaving out the witness, [Osadnik](https://eprint.iacr.org/2026/1809) reports 5.5 kB beyond the commitments to fresh inputs, and [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359) about 30 kB. Our digests cut a different cost: hashing, which [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) find dominates the circuit for LatticeFold's verifier.

Against our own hash-based proofs, the gain is latency. [Hash-based recursion](release-then-absorb.md) (Appendix C there) needs about 0.3 s for each merge, versus roughly 50 ms here, or 100 ms with both checks on receipt, but its proofs are 115 kB rather than 497. When many proofs are to be merged, the gain shrinks or disappears. A binary tree spends one of our merges on each wallet proof, roughly 80 ms counting the check on receipt. A hash-based [tree of 16-to-1 and 8-to-1 merges](../short-proofs/blake3-leaf-proof.md) spends 73 ms on each, and [a wide prover](../short-proofs/wide-aggregation-level.md) about 10 ms, both from separate runs.
