# Folding polynomial oracles with Module-SIS at the circuit's own prime

A recursive step in Tachyon merges two proofs, and can open committed polynomials as it does so. This is how Tachyon handles sets: a set is the polynomial with those roots, and a union is a product. Whoever designs a step can treat each polynomial as an ideal oracle. Pedersen commitments make that cheap, because they *fold*: one random linear combination replaces many commitments, and the costly check is deferred ([Chapter 7](../../07-recursion.md)).

Can a lattice commitment stand in for them? An Ajtai commitment $U=As$ also adds, but it binds only while $s$ is short, and sums grow. We compile a step that makes linear claims about ideal oracles into one over Ajtai commitments. Under Module-SIS, we prove that one interactive step is knowledge-sound against classical provers, with the same norm bound on its output as on its inputs. The price is size: a commitment takes 8.2 kB, against 32 bytes on a curve.

## Three ideas

**Commit modulo the circuit's prime.** We take the prime $p\approx 2^{254}$ of the circuit's field as the lattice modulus, so a commitment is 256 elements of that field. To commit to a polynomial, write each coefficient as 32 bytes $x_u$ and commit to the bytes. A linear claim about the polynomial is then a linear claim about its bytes. Nobody has to prove that they really are bytes. As long as the folded vector below is short, each commitment still binds one vector of field elements, large or small (Lemma 1). Whatever they are, $\sum 256^ux_u$ is some coefficient, and an ideal oracle could have held any polynomial anyway.

**Recommit combinations.** A step may want to pass on $f+\alpha g$, for a random field element $\alpha$. Multiplying a commitment by $\alpha$ would leave its opening far from short. So the prover commits afresh to the bytes of $f+\alpha g$, and one evaluation at a random point ties the new commitment to the old ones. The step's field coefficients never touch a commitment.

**Prove only the folded vector short.** A sumcheck reduces the step's claims to one evaluation of each committed vector. Small random multipliers then fold all the vectors into one, $z$, whose commitment and evaluation form the *accumulator*. An honest $z$ usually fits in two bytes per entry. The next step splits it into two vectors of bytes and folds those with its own, so nothing grows from step to step.

That next step must prove that $z$ was short, since everything before rests on it. Here the large modulus helps. A crude randomized test shows only that no entry exceeds $2^{112}$, where honest entries reach about $2^{15}$. But $z$ has $2^{17}$ entries, so the sum of their squares is at most $2^{241}$ and cannot wrap around $p$. One claim about that sum, made modulo $p$, therefore gives the exact norm.

## What it gives, and where it stops

At our parameters, the compiled step adds less than $2^{-132.2}$ to the error of the ideal step, plus the advantage of a Module-SIS solver that runs in expected time (Theorem 6). That figure is for one attempt, and uses one fact about $p$, which a program checks by exhaustive search. The proof rewinds the prover, and it leaves open Fiat–Shamir, deep recursion and quantum provers.

We use Module-SIS over a ring of degree 64, at rank 4 and norm $2^{30.5}$. The core-SVP estimate, extrapolated to this modulus, gives a block size of 772, against 638 for ML-DSA-65 and 909 for ML-DSA-87. A lossy reduction, which switches to a modulus near $2^{42}$, guarantees only 457, and a tighter one 565 (Section H).

A step that merges two sets into a third folds 11 vectors. We compute 376 kB for $z$ with the sumcheck and the commitments and evaluations that were folded, and the set that it carries adds 262 kB. The compiler's own passes over the data take 22–23 ms on one core. It does not cover value commitments, or the rerandomization of signing keys inside a step, and we do not compress its output into a final proof for a block.

To recurse, each step must also prove that the verifiers of its two inputs accepted. Section E sketches this *closed loop*, which relies on a further SIS instance to digest commitments. It sets five conditions, with an example of how our design fails without each. Whether the five suffice is open. [The closed merge over Module-SIS](module-sis-closed-merge.md) specifies a variant of the loop for one circuit and proves one interactive merge sound against classical provers, assuming a correct circuit.

Privacy is harder. Because the bytes are unchecked, one polynomial has several valid commitments, and so several of the 32-byte names to which Section F hashes them. A name that nobody recomputes can therefore act as a tag. Section G tries to release a proof by running two more steps with masks. Anyone who knows the inputs can link that release to them, and it cannot be applied twice. [The hiding lattice release](../zero-knowledge/hiding-lattice-release.md) makes the closed merge hide, under stated conditions.

## Related work

Splitting a witness into digits before folding it is the approach of [Boneh and Chen](https://eprint.iacr.org/2024/257)'s LatticeFold and its successor [LatticeFold+](https://eprint.iacr.org/2025/247). Reducing old and new claims by one sumcheck to evaluations at a common point comes from [Kothapalli and Setty](https://eprint.iacr.org/2023/573)'s HyperNova. [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964) fold over unstructured lattices in Lova. [Nguyen and Setty](https://eprint.iacr.org/2025/294)'s Neo and [SuperNeo](https://eprint.iacr.org/2026/242) commit modulo the prime of the constraint field, as we do, but for small fields. [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359) make the opposite choice to ours in Cyclo: they range-check only the fresh witness, and let the accumulator's norm grow additively.

Our third idea follows [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397) and [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284): a loose proof of shortness shows that the squared norm does not wrap around the modulus, and one equation then gives it exactly. Our modulus leaves room for a slack of $2^{69}$. In the same spirit, [Zhang, Chow, Gao and Xiao](https://eprint.iacr.org/2025/1903) pair an inner product with a check that prevents wraparound, and [Kuriyama, Lai, Osadnik and Tucci](https://eprint.iacr.org/2025/2124) check the norm by sumcheck. Closest to our use of it, [Osadnik](https://eprint.iacr.org/2026/721) combines a random projection with an exact norm check inside LatticeFold+. Section C gives the sources of our test.

## A. Commitments and challenges

### Notation

Let $p$ be an odd prime, $`\mathbb{F}=\mathbb{F}_p`$, $d$ a power of two, $R=\mathbb{Z}[X]/(X^d+1)$ and $R_p=R/pR$. The norm $\Vert\cdot\Vert$ is the Euclidean norm of integer coefficient vectors, so $\Vert X^ux\Vert=\Vert x\Vert$. The *size* $|x|$ of $x\in\mathbb{F}$ is the absolute value of its representative in $(-p/2,p/2)$. Size is symmetric and subadditive. For a vector or polynomial over $\mathbb{F}$, $`|\cdot|_{\infty}`$ is the largest size of an entry.

We commit to *columns*, which are vectors $s\in R_p^{\hat{n}}$. The entries $s_i$ of a column are its *rows*, and their coefficients $s[i,u]\in\mathbb{F}$ are its *cells*. A tilde marks the multilinear extension in the row index. For $r\in\mathbb{F}^{\nu}$ it is $\tilde{s}(r)=\sum_i\mathrm{eq}(r,i)s_i$, where $i$ ranges over $`\{0,1\}^{\nu}`$ and $\mathrm{eq}(r,i)=\prod_l(r_li_l+(1-r_l)(1-i_l))$.

Three things are fixed for the whole system: a key $A$ of *rank* $\kappa$, uniform in $R_p^{\kappa\times\hat{n}}$, a norm bound $b_z$, and a distribution $\mathcal{C}$ of folding challenges in $R$. The commitment to a column $s$ is $U=As$.

An accumulator claims that a commitment opens to a short column with a given evaluation. For $n=2^{\nu}\le\hat{n}$, the relation $`\mathrm{Acc}_n`$ has instances $(U,r,V)\in R_p^{\kappa}\times\mathbb{F}^{\nu}\times R_p$. A witness is a vector $z\in R^{\hat{n}}$ with

```math
z_i=0\ \text{ for } i\ge n,\qquad\Vert z\Vert\le b_z,\qquad Az=U,\qquad\sum_{i<n}\mathrm{eq}(r,i)z_i=V.
```

The number $n$ of rows in use is the accumulator's *shape*. It is public, since the length of $r$ fixes it.

### What a commitment binds

A folding prover opens only a combination $\sum c_jU_j$. If we rewind it, change one $c_j$ and subtract the two openings, we get a short opening of a multiple of $U_j$. That is the kind of opening that we have to work with.

A *difference* is $\bar{c}=c-c'$ for $c,c'$ in the support of $\mathcal{C}$. Two numbers describe the differences. The number $T\ge 1/2$ bounds how much they stretch a vector: $\Vert\bar{c}x\Vert\le 2T\Vert x\Vert$ for all of them. And $\mu$ bounds how often we cannot divide by one:

```math
\mu=\max_c\Pr_{c'\gets\mathcal{C}}[c-c'\text{ is not a unit of }R_p].
```

A *loose opening* of $U$, also called a relaxed opening, is a pair $(\bar{z},\bar{c})$ with $\bar{z}\in R^{\hat{n}}$, $\Vert\bar{z}\Vert\le 2b_z$ and $A\bar{z}=\bar{c}U$, where $\bar{c}$ is 1 or a difference that is a unit of $R_p$. Its *view* is the column $s=\bar{c}^{-1}\bar{z}$, which satisfies $As=U$.

A Module-SIS solver gets $A$ and outputs $x\in R^{\hat{n}}$ with $x\not\equiv 0$ and $Ax\equiv 0$ modulo $p$, and $\Vert x\Vert\le\beta$. Its success probability is $`\mathrm{Adv}_{\mathrm{MSIS}}(\beta)`$. Throughout, $`\beta=8Tb_z<p`$. Our solvers run in expected time, and a strict time bound costs a truncation by Markov's inequality, which we price after Theorem 6. The following lemma is standard.

**Lemma 1 (binding).** Two loose openings of one commitment with different views give a Module-SIS solution of norm at most $\beta$.

*Proof.* Put $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'$. Then $Ax=\bar{c}'\bar{c}U-\bar{c}\bar{c}'U=0$ and $\Vert x\Vert\le 2\cdot 2T\cdot 2b_z$. Modulo $p$, $x=\bar{c}\bar{c}'(s-s')$, which is nonzero because $\bar{c}\bar{c}'$ is a unit. ∎

[Lean](../../lean/recursion/polynomial-oracle-folding/) proves the lemma for this $x$, with the bound $2T$ on the operator norm as a hypothesis (`loose_opening_binds`).

The cells of a view need not be small, because we divided by $\bar{c}$. So a commitment binds a vector of field elements, with no promise about their size. It is the honest prover who needs small cells, so that its fold comes out short.

### Two challenge sets

We want $T$ small, since $\beta$ grows with it, and $\mu$ negligible. At degree 32, every nonzero difference in our set is a unit, simply because its field norm is below $p$. Degree 64 allows much smaller coefficients, but needs a fact about the prime. [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523) show that short elements are units when $X^d+1$ has few factors modulo the prime. [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517) let it split completely, and bound the chance that a challenge takes a given value modulo one factor.

**Lemma 2 (challenge sets).** (a) Let $d=32$, with odd-indexed coefficients uniform in $`\{\pm 1,\ldots,\pm 8\}`$ and even-indexed ones uniform in $`\{\pm 1,\ldots,\pm 16\}`$. For every prime $p>2^{230}$, $\mu=2^{-144}$ and $`2T<490`$.

(b) Let $d=64$, with coefficients uniform in $`\{-2,\ldots,2\}`$. Then $`2T<163`$, and each challenge has operator norm below $81.5$. Let $p\equiv 1\pmod{128}$, and suppose that a prime ideal above $p$ has no nonzero element of Euclidean norm at most 27. Then $`\mu\le 129\cdot 5^{-64}<2^{-141.5}`$.

*Proof.* Let $\phi$ range over the $d$ complex embeddings of $R$. The mean of $|\phi x|^2$ is $\Vert x\Vert^2$. So multiplication by $x$ has operator norm $`\max_{\phi}|\phi x|`$, and the AM–GM inequality bounds the field norm by $|\mathrm{Nm}(x)|\le\Vert x\Vert^d$.

*Operator norms.* Let $\varpi$ be a primitive $2g$-th root of unity, with $g$ a power of two, and let $|x_j|\le w$ for $`j<g`$. The numbers $\pm\varpi^j$ are all the $2g$-th roots of unity. In any direction, the component of $\sum x_j\varpi^j$ is largest for $x_j=\pm w$, with the signs that select the $g$ roots of a half plane. These roots are consecutive, and their sum has modulus $1/\sin(\pi/(2g))$. In (b) this gives $`4/\sin(\pi/128)<163`$ for a difference, and half of that for a single challenge. In (a) a difference is a vector bounded by 16 plus a second such vector on the even positions, which gives $`16/\sin(\pi/64)+16/\sin(\pi/32)<490`$.

*Units in (a).* A nonzero difference has $\Vert\bar{c}\Vert^2\le 16\cdot 16^2+16\cdot 32^2=20480$, so $`0<|\mathrm{Nm}(\bar{c})|\le 20480^{16}<2^{229.2}<p`$. The field norm is the determinant of multiplication by $\bar{c}$, so $\bar{c}$ is a unit modulo $p$. The set has $16^{16}32^{16}=2^{144}$ elements.

*Units in (b).* The prime $p$ splits into 64 prime ideals, and a non-unit lies in one of them. The maps $X\mapsto X^j$ for odd $j$ permute these ideals transitively, and act on coefficients as signed permutations. So the hypothesis holds for all 64. Fix $c$ and an ideal, and let $x_1,\ldots,x_t$ be the challenges congruent to $c$. They have norm at most 16 and pairwise distance above 27. From $`\sum_{i<j}\Vert x_i-x_j\Vert^2\le t\sum\Vert x_i\Vert^2\le 256t^2`$ we get $`(t-1)/t<512/729`$, so $t\le 3$. One of them is $c$ itself, so all the ideals together account for at most $1+64\cdot 2$ challenges. ∎

Our figures use the set (b) with $p=2^{254}+45560315531419706090280762371685220353$, the smaller prime of the Pasta cycle. For this prime, [an exhaustive search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) checks the hypothesis in integer arithmetic. Let $G$ be the Gram matrix of a basis of the ideal. The program takes an upper triangular integer matrix $M$, and shows from the signs of the leading minors that $2^{40}G-M^{\top}M$ is positive definite. An element of squared norm at most 729 then has coordinates $x$ with $\Vert Mx\Vert^2\le 729\cdot 2^{40}$. Because $M$ is triangular, all such $x$ can be listed one coordinate at a time, from the last to the first. The search visits $2^{30.4}$ partial vectors and [finds only zero](../../code/recursion/polynomial-oracle-folding/enumerate.out).

The set (a) needs no computation, but it is expensive. The variances of its coefficients sum to 1,904, against 128 for (b), so $\beta$ grows by a factor $(490/163)\sqrt{1904/128}\approx 11.6$. A fold would also need three bytes per cell: with 12 to 22 columns of uniform bytes, a Gaussian estimate has about 440 to 4,000 of the $2^{17}$ folded cells overflowing two. [A short script](../../code/recursion/polynomial-oracle-folding/constants.py) computes these figures and the constants of Sections C and D.

## B. Steps over ideal oracles

### The model

Take the merge of two sets, held as polynomials $f$ and $g$. The prover supplies a third oracle $h$, meant to be $fg$. The verifier picks a random point $\alpha$, and the prover announces two values $y_1$ and $y_2$. The verifier never looks inside an oracle. It only records three claims, $f(\alpha)=y_1$, $g(\alpha)=y_2$ and $h(\alpha)=y_1y_2$, and passes $h$ on. Each claim is linear in the coefficients of an oracle. Our model describes steps of this kind.

An instance is public data $x$ and a list of distinct *names*, which stand for oracles. A witness gives each name $j$ a *content* $w_j\in\mathbb{F}^m$. An *oracle reduction* $\Pi$ from a relation $`\mathcal{R}_{\mathrm{in}}`$ to a relation $`\mathcal{R}_{\mathrm{out}}`$ has rounds $`1,\ldots,\rho_{\Pi}`$. In each round the prover sends field elements and fresh names with contents, and the verifier answers with uniform challenges. The verifier reads $x$, the field elements and the challenges, but never a name or a content. Both relations are decidable in polynomial time on contents.

At the end the verifier outputs a bit, data $x'$, some *claims* $\sum_j\langle\lambda_j,w_j\rangle=y$ with $\lambda_j\in\mathbb{F}^m$, and the output names. An output name is either an existing name or a *virtual* name, whose content is a combination $\sum_ja_jw_j$. The values $\lambda_j$, $y$ and $a_j$ are arbitrary functions of the transcript. Which names exist, and which are output or virtual, is fixed in advance.

$\Pi$ has *ideal error* $\varepsilon$ if no unbounded prover wins the following game with probability above $\varepsilon$. The prover picks $x$ and the input contents with its first message. It wins if the verifier accepts, all claims are true, $`\mathcal{R}_{\mathrm{out}}`$ holds and $`\mathcal{R}_{\mathrm{in}}`$ fails. All contents are allowed, including the zero vector.

Two things lie outside the model. One is a step that reads a name as a wire of its circuit, say to hash it. The other is a quadratic claim, such as an inner product of two contents, unless it is part of a relation on names that are carried to the next step.

### A normal form

Some names, like a set, are *carried*: a later step needs their contents. Others are *terminal*, and exist only to hold linear claims whose check has been deferred. We assume that each relation consists of a part $\mathcal{R}^{\mathrm{car}}(x;\text{carried contents})$ and, for each terminal name $t$, linear conditions on $w_t$ alone, with their weights and values in $x$. Let $`w_t^{*}(x)`$ be a public solution of those conditions. For evaluation claims it is the interpolating polynomial.

We can do without both terminal and virtual names. A step can check its terminal conditions at once, as claims, and the next step can then use the public solution. A carried virtual name can be sent afresh. This gives the *normal form* $\Pi_0$, a reduction from $`\mathcal{R}_{\mathrm{in}}^{\mathrm{car}}`$ to $`\mathcal{R}_{\mathrm{out}}^{\mathrm{car}}`$:

1. Reject if some $`w_t^{*}(x)`$ does not exist. Otherwise run $\Pi$ with each input terminal content replaced by $`w_t^{*}(x)`$. An input terminal name that is output as carried counts as virtual.
2. Turn the conditions on output terminal names into claims.
3. After the last challenge of $\Pi$, the prover sends a fresh name $i'$ for each carried virtual output $`\sum_ja_{ij}w_j`$. The verifier draws $\eta\in\mathbb{F}$, claims $`\langle(1,\eta,\ldots,\eta^{m-1}),\,w_{i'}-\sum_ja_{ij}w_j\rangle=0`$, and outputs $i'$ in place of the virtual name.

**Theorem 3 (normal form).** $\Pi_0$ has $`\rho_{\Pi}+1`$ rounds, no virtual name, and ideal error at most $\varepsilon+(m-1)/p$. It is as complete as $\Pi$ on instances for which every $`w_t^{*}(x)`$ exists.

*Proof.* A prover for $\Pi_0$ defines one for $\Pi$ that gives the input terminal names the contents $`w_t^{*}(x)`$. Suppose that the prover for $\Pi_0$ wins. If every $`w_{i'}`$ equals its combination, then the prover for $\Pi$ wins too: the verifier accepts, the claims hold, both parts of $`\mathcal{R}_{\mathrm{out}}`$ hold, and $`\mathcal{R}_{\mathrm{in}}`$ fails because its carried part does. This has probability at most $\varepsilon$. Otherwise take the first $i$ for which $`w_{i'}-\sum_ja_{ij}w_j`$ is nonzero. It is a polynomial of degree below $m$, fixed before $\eta$, so it vanishes at $\eta$ with probability at most $(m-1)/p$.

For completeness, a carried witness together with the $`w_t^{*}(x)`$ satisfies $`\mathcal{R}_{\mathrm{in}}`$. So the honest prover of $\Pi$ runs, and exact recommitments satisfy the new claims. ∎

The coefficients $`a_{ij}`$ now appear only in claims, where they multiply field elements. [Lean](../../lean/recursion/polynomial-oracle-folding/) proves the count of roots (`identity_step`) and the sum of the two errors (`error_accounting`), but has no model of oracle reductions.

### From names to commitments

We compile a name $j$ to a tuple of commitments, with a fixed $\mathbb{F}$-linear *reading* $g_j$ that maps the tuple of columns to a content in $\mathbb{F}^m$. One reading takes each 32 cells $x_u$ to the entry $\sum 256^ux_u$, and another takes one cell to one entry. The reading belongs to the name and is the same in every step. At $nd=2^{17}$ cells per column, a polynomial of $2^{13}$ coefficients fills two columns of bytes. That is what our costs call a *set*.

A relation $\mathcal{R}$ on contents becomes a relation $\mathcal{R}[\mathrm{loose}]$ on commitments. Its witness is one loose opening per commitment, such that the readings of the views satisfy $\mathcal{R}$. Where two inputs of a step refer to one name, the verifier compares the commitments as strings, and the name is listed once.

## C. The shortness test

We need to show that no cell of a long vector is huge. The bound that the test proves may exceed the bound that it checks by a large factor, its *slack*, as long as the squared norm cannot wrap around $p$.

The simplest test takes a random subset sum of the cells, and checks that it is small. If one cell is huge, the sums with and without it cannot both be small, so the test fails at least half the time. Repeating it $D$ times leaves an error of $2^{-D}$, as in [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759)'s proofs of shortness. We can write all the repetitions as one sum, by weighting each cell with a random binary polynomial of $D$ terms in a new variable $T_0$.

But the verifier cannot afford to read a polynomial for every cell. So we arrange the cells in a cube, draw one polynomial for each position along each axis, and weight a cell by the product of its three. For $2^{18}$ cells that takes only $3\cdot 64$ polynomials. Structured projections serve the same purpose for [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220), as do the layered ones of [Osadnik](https://eprint.iacr.org/2026/1809) and the tensor trains of [Geng and Plançon](https://eprint.iacr.org/2026/2146). A hash-based proof can afford a dense projection, and [note 000005](../../../000005-pq-voprf/README.md) uses a masked ternary one.

Summing along one axis at a time, we now apply the test three times, and the second and third apply it to polynomials. Their coefficients can cancel:

```math
(1-T_0)(1+2T_0+3T_0^2+2T_0^3+T_0^4)=1+T_0+T_0^2-T_0^3-T_0^4-T_0^5.
```

We can still bound the second factor from the product, by solving for its coefficients from both ends. The bound doubles with each coefficient, so the slack is exponential in the length. The same triangular system appears in the amortized proofs of [Cramer, Damgård and Keller](https://eprint.iacr.org/2015/446) and of [Damgård, Pastro, Smart and Zakarias](https://eprint.iacr.org/2011/535).

To shorten it, we space the terms of a weight $\sigma$ apart. Only coefficients whose exponents agree modulo this *stride* can then cancel. Larger strides mean less slack but a longer output. At $D=134$ the trade looks like this:

| Strides of the three axes | Output coefficients | Slack from Lemma 4(a) |
|-|-|-|
| 1, 1, 1 | 400 | $2^{202}$ |
| 1, 2, 6 | 1,198 | $2^{69}$ |
| $1,D,D^2$ | 2.4 million | $2^3$ |

The first slack is too large, since its square exceeds $p$. The last output is longer than the vector under test. We take the middle row.

Formally, a *test polynomial* of stride $\sigma$ is $`\zeta=\sum_{j<D}\epsilon_jT_0^{\sigma j}`$, with independent uniform bits $\epsilon_j$. A *window of width* $2Y$ is a set $J\subseteq\mathbb{F}$ with $|x-x'|\le 2Y$ for all $x,x'\in J$. Fix such a window that contains 0. A polynomial *passes* if all its coefficients lie in it.

**Lemma 4 (shortness test).** (a) Let $u_t\in\mathbb{F}[T_0]$ be fixed polynomials of degree below $\ell$, let $h=\lceil\lceil\ell/\sigma\rceil/2\rceil$, and let $`|u_{t^{*}}|_{\infty}>2^hY`$ for some $`t^{*}`$. For independent test polynomials $\zeta_t$ of stride $\sigma$, the sum $\sum_t\zeta_tu_t$ passes with probability at most $2^{-D}$.

(b) Let $D=134$, and let $s$ be a fixed vector over $\mathbb{F}$ indexed by triples $(t_1,t_2,t_3)$. Let $`\psi_{t_1t_2t_3}=\zeta_{1,t_1}\zeta_{2,t_2}\zeta_{3,t_3}`$, for independent test polynomials of strides 1, 2 and 6, and put $`y=\sum\psi_{t_1t_2t_3}s_{t_1t_2t_3}`$. If $`|s|_{\infty}>2^{69}Y`$, then $y$ passes with probability at most $1-(1-2^{-D})^3\le 3\cdot 2^{-D}$. For every $s$, the degree of $y$ is at most $`1197<9D`$, and $`|y|_{\infty}\le 2993\sum|s_{t_1t_2t_3}|`$.

*Proof.* (a) Fix every test polynomial but $`\zeta_{t^{*}}`$. We show that at most one of its $2^D$ values passes. Suppose that two do. Their difference is $\delta(T_0^{\sigma})$, where $\delta(S)=S^{\alpha}(\delta_0+\ldots+\delta_gS^g)$ has all $`\delta_j\in\{-1,0,1\}`$ and $\delta_0,\delta_g=\pm 1$. Then $`\delta(T_0^{\sigma})u_{t^{*}}=e`$ in $\mathbb{F}[T_0]$, with $`|e|_{\infty}\le 2Y`$.

This equation restricts to each residue class of exponents modulo $\sigma$. Let $`v_0,\ldots,v_{\ell'-1}`$ be the coefficients of $`u_{t^{*}}`$ in one class, so that $\ell'\le 2h$. The coefficient at $S^{\alpha+j}$ gives $`|v_j|\le 2Y+\sum_{i<j}|v_i|`$, so $|v_j|\le 2^{j+1}Y$ by induction. From the other end, the coefficient at $S^{\alpha+g+\ell'-1-j}$ gives the same bound for $`v_{\ell'-1-j}`$. The indices $`j<h`$ from both ends cover the class, so $`|u_{t^{*}}|_{\infty}\le 2^hY`$, a contradiction.

(b) Put $`u_{t_2t_3}=\sum_{t_1}\zeta_{1,t_1}s_{t_1t_2t_3}`$, of degree below 134, and $`v_{t_3}=\sum_{t_2}\zeta_{2,t_2}u_{t_2t_3}`$, of degree below 400, so that $`y=\sum\zeta_{3,t_3}v_{t_3}`$. The values of $h$ at the three levels are 1, 34 and 34. Let $`(t_1^{*},t_2^{*},t_3^{*})`$ index a large entry. The elements of size at most $Y'$ form a window of width $2Y'$, so we can apply (a) at each level. With probability at least $1-2^{-D}$, $`|u_{t_2^{*}t_3^{*}}|_{\infty}>2^{68}Y`$. Given this and the first level's test polynomials, $`|v_{t_3^{*}}|_{\infty}>2^{34}Y`$ with at least that probability. Given that, $y$ fails with at least that probability again.

The degree of $y$ is at most $133\cdot 9$. A coefficient of $\psi$ is at most the number of solutions of $j_1+2j_2+6j_3=l$ with $`0\le j_i<134`$, and we compute that the maximum over $l$ is 2993. ∎

[Lean](../../lean/recursion/polynomial-oracle-folding/) proves the bounds $2^{-D}$ and $3\cdot 2^{-D}$ (`coin_count_single`, `coin_count_strided`).

At our parameters the error in (b) is tight. A vector whose only nonzero entry is $1/2\in\mathbb{F}$ passes exactly when one of its three test polynomials is zero, since otherwise $\psi$ has an odd coefficient. It also matters that the vector is fixed first. Once the test polynomials are known, $y=0$ is just 1,198 linear equations, which a longer vector can satisfy with huge entries.

## D. The open step

We now put the pieces together. The step takes the accumulators of its *children*, the proofs being merged, runs $\Pi_0$ with commitments in place of names, and outputs one accumulator. We call it *open* because its verifier sees the children's instances and all messages in the clear.

### The protocol

The step has a shape $n=2^{\nu}\le\hat{n}$, so that a column has $N=nd$ cells in use. It has $a$ children $(U_I,r_I,V_I)$, of shapes $n_I\le n$ and with witnesses $z_I$. It folds $k$ columns $s_j$, of three kinds:

- Each child has two *digit columns*, with $`z_I=s_{I,0}+bs_{I,1}`$ in base $b=256$. An honest prover fills them with centered bytes, in $[-128,127]$.
- The *range-checked columns* hold the output $y$ of the shortness test. Their cells $`\delta_{l,t}`$ are base-4 digits, $L$ to a coefficient, and define $`y_l=\sum_{t<L}4^t\delta_{l,t}`$ for $l\le 1197$. These are the only cells whose range is checked: each must be a root of $\mathrm{Rng}(x)=(x+1)x(x-1)(x-2)$.
- The rest are the columns of *folded* names, which have at most $n$ rows. Fresh names are folded. An input name is either folded or *passed*, and a passed name must be an output name that occurs in no claim.

One test covers all the children. For it, the cells $(I,i,u)$ with $`i<n`$ are mapped injectively to triples, with $t_1=u$ and with $(t_2,t_3)$ a split of the bits of $(I,i)$. The $L$ digits confine each $y_l$ to a window of width $2Y$, where $Y=4^L/2$. So that squared norms cannot wrap, we require

```math
N(2^{69}Y)^2=N\cdot 2^{4L+136}<p\qquad\text{and}\qquad b_z^2<p.
```

With $N=2^{17}$ and $L=22$, the test bounds a cell by $2^{69}Y=2^{112}$, and so a squared norm by $2^{241}$. Lean proves the probability in Lemma 4(b) for this window and this bound (`strided_instance`).

The protocol has four phases. The first two run $\Pi_0$, over $`\rho=\max(2,\rho_{\Pi}+1)`$ rounds.

1. **Split.** For each child the prover sends a commitment $`U_{I,1}`$ to the upper digit column, and an integer $\chi_I$, which is honestly $\Vert z_I\Vert^2$. It also sends the first message of $\Pi_0$. The verifier sets $`U_{I,0}=U_I-bU_{I,1}`$ and checks that $0\le\chi_I\le b_z^2$. It draws all the test polynomials, along with the first challenge of $\Pi_0$.
2. **Test.** The prover sends the commitments to the range-checked columns, along with the second message of $\Pi_0$. Rounds $3,\ldots,\rho$ follow, and the verifier of $\Pi_0$ must accept. Through the readings, its $E$ claims become linear claims on cells: $`\sum_{j,i,u}\Lambda_{e,j}[i,u]s_j[i,u]=y'_e`$ for $e=1,\ldots,E$, summed over $`i<n`$.
3. **Sumcheck.** The verifier draws $\gamma,\omega,\xi,\theta\in\mathbb{F}$ and $\tau\in\mathbb{F}^{\nu}$. Everything still to be checked is written as a *defect* $\Delta_e$ that should be zero, as in the table below. One sumcheck of degree 5, over the $\nu$ row variables, shows that $`\Delta_0+\sum_{e\ge 1}\gamma^e\Delta_e=0`$. Its summand is built from the extensions $`\tilde{s}_j`$ and those of the weights. It ends at a point $r$.
4. **Fold.** For every folded column the prover sends $V_j\in R_p$, which is honestly $`\tilde{s}_j(r)`$. The verifier makes the last check of the sumcheck with $V_j$ in place of $`\tilde{s}_j(r)`$, coefficient by coefficient, and draws $c\gets\mathcal{C}^k$. The output is the accumulator $`(\sum c_jU_j,\ r,\ \sum c_jV_j)`$ with witness $z=\sum c_js_j$, together with $x'$ and the carried names.

In the defects, $z_I$ stands for $`s_{I,0}+bs_{I,1}`$, and all sums are over $`i<n`$. The range defect is $\Delta_0$. In it $j$ runs over the range-checked columns, and the exponents $`f(j,u)<dk`$ are distinct. The evaluation defect reads $V_I$ as a polynomial of degree below $d$.

| Defect | What it checks | Value |
|-|-|-|
| Range | The digits of $y$ lie in $`\{-1,0,1,2\}`$ | $`\sum_i\mathrm{eq}(\tau,i)\sum_{j,u}\omega^{f(j,u)}\mathrm{Rng}(s_j[i,u])`$ |
| Claim, $E$ of them | A claim of $\Pi_0$ holds | Its left side minus its right side |
| Evaluation, per child | $z_I$ evaluates to $V_I$ at $r_I$ | $`\sum_{i<n_I,u}\mathrm{eq}(r_I,i)\xi^uz_I[i,u]-V_I(\xi)`$ |
| Support, per child | $z_I$ is zero on rows $`n_I\le i<n`$ | $`\sum_{i\ge n_I,u}\mathrm{eq}(\tau,i)\xi^uz_I[i,u]`$ |
| Projection | $y$ is the output of the test | $`\sum_{I,i,u}\psi_{I,i,u}(\theta)z_I[i,u]-\sum_ly_l\theta^l`$ |
| Norm, per child | $\Vert z_I\Vert^2\equiv\chi_I$ modulo $p$ | $`\sum_{i,u}z_I[i,u]^2-\chi_I`$ |

The fold also allows an optional *mask*, which Section G uses. Along with the $V_j$, the prover may send a pair $(U_0,V_0)$. The verifier checks nothing about it, and adds it to the output with coefficient 1.

The compiler thus costs two columns and one new commitment per child, one name per carried virtual name, a range-checked column, one round for recommitments, and the sumcheck. The verifier is succinct when the weights are tensor products in $i$, as powers, $\mathrm{eq}$ and $\psi(\theta)$ are. Dense weights cost it linear time or an inner sumcheck, but do not affect soundness.

### Soundness

In the knowledge game, a classical adversary $`P^{*}`$ with a random tape gets $A$, outputs an input instance, plays the prover, and outputs a witness. Its *success* $\mathcal{S}$ is the event that the verifier accepts and the witness is valid for the output instance. A *run* is one such execution with its checks, and we count costs in units of a run's expected time.

We first take the fold apart, by changing one challenge at a time, as in the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846).

**Lemma 5 (opening the columns).** There is an extractor of expected cost $k+1$ that, except with probability $k\mu$, extends a run in $\mathcal{S}$ by loose openings of all folded commitments $U_j$. Their views $s_j$ vanish on rows $i\ge n$ and satisfy $`\sum_i\mathrm{eq}(r,i)s_{j,i}=V_j`$. The bound on the cost also holds conditionally on any state before $c$, relative to the conditional cost of a run.

*Proof.* After a success, for each $j$, rewind to the state before $c$ and redraw $c_j$ alone until $\mathcal{S}$ recurs, with challenge $`c'_j`$ and witness $z'$. Fix the state and the other coordinates of $c$, and let $\alpha$ be the probability that $c_j$ succeeds. The loop is entered with probability $\alpha$, and by Wald's identity it costs $1/\alpha$ times the mean cost over $c_j$. Averaging gives at most one run for each $j$. Given $c_j$, the value $`c'_j`$ follows $\mathcal{C}$ conditioned on success. So the difference is a non-unit with probability at most $\mu/\alpha$ once the loop is entered, and at most $\mu$ overall.

Otherwise put $\bar{z}=z-z'$ and $`\bar{c}=c_j-c'_j`$, and subtract the two $`\mathrm{Acc}_n`$ relations. A mask cancels, and we get $A\bar{z}=\bar{c}U_j$, $`\sum\mathrm{eq}(r,i)\bar{z}_i=\bar{c}V_j`$, $\Vert\bar{z}\Vert\le 2b_z$, and $`\bar{z}_i=0`$ for $i\ge n$. The weights $\mathrm{eq}(r,i)$ are scalars, so we can divide by $\bar{c}$. ∎

**Theorem 6 (the open step).** Let $\Pi$ be an oracle reduction as in Section B, with ideal error $\varepsilon$ and contents of length $m$, whose normal form makes $E$ claims. Let $D=134$, $`N(2^{69}Y)^2<p`$ and $`b_z^2<p`$, and give the step the output relation $`\mathrm{Acc}_n\times\mathcal{R}_{\mathrm{out}}^{\mathrm{car}}[\mathrm{loose}]`$. For every $`P^{*}`$ there are an extractor of expected cost $k+1$ and a Module-SIS solver of expected cost $(\rho+1)(k+1)$ with the following property. The probability that $\mathcal{S}$ holds and the extractor returns no witness for $`\prod_I\mathrm{Acc}_{n_I}\times\mathcal{R}_{\mathrm{in}}^{\mathrm{car}}[\mathrm{loose}]`$ is at most

```math
\varepsilon+3\cdot 2^{-D}+k\mu+\frac{m+6\nu+4dk+9D+E}{p}+\mathrm{Adv}_{\mathrm{MSIS}}(8Tb_z).
```

The three middle terms come from the shortness test, from differences that are not units, and from unlucky challenges in $\mathbb{F}$. With our prime and challenge set, $n=2^{11}$, $m=2^{13}$, $E\le 1000$ and $k\le 64$, they total less than $2^{-132.2}$.

The last term can be larger, because the solver runs in expected time. In the merge of two sets the prover of $\Pi$ speaks twice, so $\rho=3$. With $k=11$, the solver costs 48 runs. Suppose that strict time $t$ solves Module-SIS with probability at most $t/\mathcal{W}$, and that a run takes expected time $t_0$. Then the truncation lemma in Section B of [extraction from a tree of folds](release-then-fold-extraction.md) bounds the term by $2\sqrt{48t_0/\mathcal{W}}$. With $\mathcal{W}$ the classical core-SVP cost at block size 772, and $t_0$ in its units, that is $2^{-108.9}\sqrt{t_0}$. Through the modulus switch in the table of Section H, at block size 457 and with its losses in time and success, it is about $2^{-61}\sqrt{t_0}$.

The difficulty in the proof is one of timing. The sumcheck, the test and $\Pi_0$ are sound for columns that are fixed before their challenges, but we extract the columns only at the end. So we imagine *predicting* each column as soon as its commitment is sent, by sampling what a failed extraction from that point would find. If the extraction then fails and finds some other column, we have two views of one commitment and can solve Module-SIS. If it finds the predicted one, that column was fixed in time, and the usual arguments apply.

*Proof.* **The extractor.** Let $\mathcal{X}$ be a run followed by the extraction of Lemma 5. For each child it returns the centered lift of $`s_{I,0}+bs_{I,1}`$ to the integers. For folded input names it returns the extracted openings, and for passed names the openings that the run outputs. Let Bad be the event that $\mathcal{S}$ holds, all differences are units, and this witness is invalid. Bad is efficiently decidable, and the extractor fails with probability at most $k\mu+\Pr[\mathrm{Bad}]$.

**The solver.** Let the state $`\mathrm{st}_l`$ consist of the key, the tape and the challenges before round $l$. It determines the transcript up to message $l$. We index commitments by their positions, not by their strings, and say that a position is *bound at* $l$ if message $l$ first determines its commitment. The digit columns and all input names, folded or passed, are bound at 1. On Bad, let $W^{(l)}$ be the views that $\mathcal{X}$ holds for the positions bound at $l$.

Let Col be the event that $\mathcal{X}$ holds two openings, extracted or output, of equal strings with different views. This covers a string repeated at two positions, and a folded carried name whose output view differs from the extracted one.

The solver runs $\mathcal{X}$, and stops unless Bad holds. On Col it applies Lemma 1. Otherwise, for each $l\le\rho$, it repeats $\mathcal{X}$ from $`\mathrm{st}_l`$ with fresh challenges until Bad recurs. This gives views $W^{\prime(l)}$ of the same commitments, and it applies Lemma 1 if $W^{\prime(l)}\ne W^{(l)}$. With $`\pi=\Pr[\mathrm{Bad}\mid\mathrm{st}_l]`$, loop $l$ is entered with probability at most $\pi$, and costs $1/\pi$ times the conditional cost of $\mathcal{X}$. So each loop costs at most $k+1$ on average. We get $`\Pr[\mathrm{Bad}]\le\mathrm{Adv}_{\mathrm{MSIS}}+\Pr[\mathcal{G}]`$, where $\mathcal{G}$ is the event that Bad holds, Col does not, and $W'=W$.

**Predicting the views.** Let $`\mathcal{L}(\mathrm{st}_l)`$ be the distribution of $W^{(l)}$ given $`\mathrm{st}_l`$ and Bad, or the point mass at zero if $\pi=0$. Consider an execution of $\mathcal{X}$ in which, right after message $l$, a sample $`\hat{W}^{(l)}\gets\mathcal{L}(\mathrm{st}_l)`$ is drawn with private randomness and shown to nobody. Given a whole execution in Bad, the $\hat{W}^{(l)}$ are independent with distributions $`\mathcal{L}(\mathrm{st}_l)`$, exactly as the $W^{\prime(l)}$ are. So $\Pr[\mathcal{G}]$ is the probability that Bad holds, Col does not, and $\hat{W}=W$. In this experiment each challenge is uniform given all earlier messages and samples.

**The ideal game.** That event says several things about the transcript and the columns $`\hat{s}_j`$ in $\hat{W}$. The verifier accepts. Each folded $`\hat{s}_j`$ vanishes on rows $i\ge n$, satisfies $`A\hat{s}_j=U_j`$, and has $V_j$ as the true value of its extension at $r$. The readings satisfy $`\mathcal{R}_{\mathrm{out}}^{\mathrm{car}}`$, because Col fails. Yet some lifted $`\hat{z}_I`$ is outside $`\mathrm{Acc}_{n_I}`$, or the readings fail $`\mathcal{R}_{\mathrm{in}}^{\mathrm{car}}`$. Evaluate the defects on $\hat{W}$. One of four cases holds.

1. *The batched defect is nonzero at the drawn challenges.* The summand is fixed before the sumcheck and has degree at most 5 in each variable, and the last check uses its true value. So the verifier accepts with probability at most $5\nu/p$.
2. *The batched defect vanishes, but some defect is a nonzero polynomial in* $(\tau,\omega,\xi,\theta)$. The batched defect is then a nonzero polynomial, whose coefficients are fixed before $\gamma,\tau,\omega,\xi,\theta$. Its total degree is at most $\nu+dk+d+9D+E+3a+1$. Since $k>2a$, the Schwartz–Zippel lemma bounds this case by $(\nu+4dk+9D+E)/p$.
3. *All defects vanish identically, and some cell of a* $`\hat{z}_I`$ *has size above* $2^{69}Y$. Setting $\tau$ to a Boolean point and reading off the coefficients of $\omega$ gives $\mathrm{Rng}=0$ on each range-checked cell, which therefore lies in $`\{-1,0,1,2\}`$. Each $y_l$ then lies in the image of an integer interval of length $4^L-1$ that contains 0, which is a window of width $2Y$. The projection defect gives $\sum y_lT_0^l=\sum\psi\hat{z}$ in $\mathbb{F}[T_0]$. The vector $\hat{z}$ is determined by $\hat{W}^{(1)}$, which was drawn before the test polynomials. Lemma 4(b) bounds this case by $3\cdot 2^{-D}$.
4. *All defects vanish identically, and all those cells have size at most* $2^{69}Y$. The lift has $`0\le\Vert\hat{z}_I\Vert^2\le N(2^{69}Y)^2<p`$. This squared norm is congruent to $\chi_I\in[0,b_z^2]$, so the two are equal. Also $`A\hat{z}_I=U_{I,0}+bU_{I,1}=U_I`$, the support defect clears rows $`n_I\le i<n`$, and the evaluation defect gives $V_I$. So every $`\hat{z}_I`$ is a witness for $`\mathrm{Acc}_{n_I}`$, and it is $`\mathcal{R}_{\mathrm{in}}^{\mathrm{car}}`$ that fails. Now take the unbounded prover that simulates the key, $`P^{*}`$, the step's own challenges and the samples, and sends the readings of $\hat{W}^{(l)}$ as its contents in round $l$. It wins against $\Pi_0$, so Theorem 3 bounds this case by $\varepsilon+(m-1)/p$.

Summing gives the bound. ∎

The proof is on paper. Of its steps, [Lean](../../lean/recursion/polynomial-oracle-folding/) proves the parts of Lemmas 1 and 4 named there, and the lift of the norm to the integers in case 4 (`norm_lifts`).

The proof never uses the value of $b$. It also covers three digit columns per child, with $`U_{I,0}=U_I-bU_{I,1}-b^2U_{I,2}`$ and $`z_I=s_{I,0}+bs_{I,1}+b^2s_{I,2}`$.

The extracted witnesses meet the same bound $b_z$ as the output, so the relation does not drift with depth. The extractor's cost does grow, by a factor $k+1$ for each level of nesting, which is why deep recursion stays open. Nor does the theorem give a round-by-round error, the usual route to a non-interactive proof. Under Fiat–Shamir we intend every challenge to hash all of the following: the parameters (among them $b$, $L$, the map to triples and Section E's matrix $B$), the key's seed, a digest of $\Pi$ and of which names are folded or passed, the shapes, tags for the readings, the instances, a retry nonce and all earlier messages.

Theorem 6 covers linear claims and the one family of range checks on $y$. The closed loop of Section E goes further, with degree-5 gates, checks of bits and base-5 digits, and more range-checked columns. Checks that read one row at a time could join the sumcheck just as the range defect does. So we conjecture that the theorem extends to $E'$ row-local polynomial claims of degree at most 5. The sumcheck would then have degree 6, and the bound would have $7\nu$ and $E+E'$ in place of $6\nu$ and $E$.

### Completeness

Soundness allows any loose opening, but an honest prover needs small cells to fold. Many of its columns come from strangers: eight of the 11 in a merge of two sets. So whoever receives a mergeable proof tests that its witness lies in a narrower *honest class*, and we claim completeness only for that class.

An honest accumulator has a valid witness with all cells in $[-32896,32639]$, the range of two centered bytes. An honest name has openings with $\bar{c}=1$, canonical digits and zeros in unused cells, and each of its columns meets a cap on the norm. For a content read from bytes, the canonical digits of an entry are the centered bytes of its representative in $[0,p)$. Their range alone does not fix them: as in Lemma 12, 32 centered bytes spell almost every element in four ways. When a fold lands outside the class, the prover tries again.

**Lemma 7 (completeness).** Take the challenges of Lemma 2(b) and no mask, and let $`2993\,a\sqrt{N}\,b_z\le(4^L-1)/3`$. On inputs in the honest class, the verifier accepts whenever the verifier of $\Pi_0$ accepts with true claims. Put $`S_i^2=\sum_j\Vert s_{j,i}\Vert^2`$, summed over the folded columns, and $S^2=\sum_iS_i^2$. The output accumulator is honest except with probability at most

```math
\frac{128S^2}{b_z^2}+2d\sum_i\exp\left(-\frac{32639^2}{4S_i^2}\right).
```

*Proof.* By Lemma 4(b) and the Cauchy–Schwarz inequality, $`|y_l|\le 2993\,a\sqrt{N}\,b_z`$. Adding 1 to each digit shows that every integer in $`[-(4^L-1)/3,\,2(4^L-1)/3]`$ has $L$ digits in $`\{-1,\ldots,2\}`$. So all defects vanish, and the linear conditions on $z$ hold by linearity.

The first term bounds the probability that $z$ is too long. The coefficients $x$ of the challenges are independent, with mean 0 and variance 2. So $\mathbb{E}\Vert z\Vert^2=2dS^2$, and Markov's inequality applies.

The second bounds the probability that a cell overflows. We have

```math
\mathbb{E}e^{\lambda x}=1+\sum_{t\ge 1}\frac{2(1+4^t)}{5}\frac{\lambda^{2t}}{(2t)!}\le e^{\lambda^2},
```

because $2(1+4^t)/5\le(2t)!/t!$. Equality holds there at $t=1$, and with each increase of $t$ the left side grows by a factor below 4 and the right by at least 6. A cell in row $i$ of $z$ is the sum of all the challenge coefficients, each times a signed cell from row $i$ of its column. So its moment generating function is at most $e^{\lambda^2S_i^2}$, and Chernoff's bound gives the second term. ∎

If $b_z$ is 1.4 times the root mean square norm of the fold, so that $b_z^2=1.4^2\cdot 128S^2$, the first term is 0.51. For columns of $2^{17}$ uniform bytes, with each $S_i^2$ at its mean, the second stays below 0.012 up to $k=45$. With two children, $L=22$ meets the lemma's hypothesis up to $k=40$, and $L=23$ covers the rest. An attempt then succeeds with probability at least 0.47.

The caps are needed because a stranger's bytes need not be uniform. A column whose bytes all have size 128 has three times the squared norm of a uniform one, so 24 such columns count as 72. Our bound at rank 4, $b_z=2^{21.15}$, is the root mean square norm of a fold of only 59. Cells overflow too: in a fold of 22, 29 or 36 extreme columns, a Gaussian estimate puts about 0.2, 3.5 or 21 of them out of range.

The merge of Section H needs no cap on the norm. Even if all ten of its columns of bytes are extreme, the two terms of Lemma 7 total less than 0.51 at $b_z=2^{21.15}$. Beside one range-checked column, the lemma's bound stays below 1 for up to 17 extreme columns, and exceeds it from 18 on. For larger steps we leave the value of the cap open. Heuristically, digit columns and the sets that the chain determines should meet a useful one. A full design would still need a rule for a set that the chain fixes and that exceeds the cap.

## E. Closing the loop: five conditions

The open step leaves work for its verifier, who must follow the sumcheck and combine $k$ commitments. To recurse, we hand that work to the next step: the parent proves, as part of its reduction $\Pi$, that the verifiers of its children accepted. Here the choice of modulus pays off again. A commitment consists of elements of $\mathbb{F}$, so the parent's circuit computes with it directly and needs no second field.

### A sketch

Challenges now come from a hash $G$ over $\mathbb{F}$. We have in mind a sponge such as [Grassi et al.](https://eprint.iacr.org/2019/458)'s Poseidon, though no lemma depends on that. Because the parent's circuit computes $G$, the design leaves the random-oracle model, and its soundness is heuristic ([Chapter 7](../../07-recursion.md)).

The parent needs the child's pairs $(U_j,V_j)$, each of which is 320 field elements at rank 4. Rather than hash them, the child's prover packs them as unchecked bytes into *stage columns*, in one *group* for each round. The commitments to these columns become carried names. The parent folds the stage columns with its own, and so can make claims about what they hold.

Even a stage commitment is shortened before it is hashed. The prover writes its elements as a list $\delta$ of base-4 digits, and the transcript absorbs the *digest* $B\delta$. Here $B$ is a uniform matrix over $\mathbb{F}$, with 24 rows in Section H. Two lists with one digest differ by a short kernel vector of $B$, so the digest binds under SIS.

A proof now has a *header*, which is its public statement, and *slots* for the polynomials that it carries. The wiring of all the step circuits and the entries of $B$ form one public table, the *registry*. They give dense weights, so an *inner sumcheck* reduces the claims that use them to claims about this table. A further sumcheck merges those with the children's claims about it, so that each proof carries just one.

We set five conditions on this design. For each, we drop one clause and show how our design then fails: four times it accepts something false, and once it loses a unique encoding. Whether every clause is needed, and whether together they suffice, is open. From here on, the folding challenges are those of Lemma 2(b), and $p$ is the prime given after it.

### Rows that nobody reads

Section D lets a step absorb children of a smaller shape, at the price of the support defect.

**Condition 1 (one key shape).** The key, the bound $b_z$ and the definition of a loose opening are the same throughout the system, and the support defect is checked.

Without that defect, a prover can open a commitment to a column of its choice, and hide a huge correction in rows that the small steps never read. The correction is far too long for a witness, but our own step shortens it. Splitting off a byte divides it by 256, and folding multiplies it by at most 81.5. After enough small steps it really is short.

**Proposition 8 (unread rows).** Drop the support defect, so that a step of shape $\hat{n}$ accepts a child $(U,r,V)$ of shape $n\le\hat{n}-\kappa$ with any witness on $\hat{n}$ rows. Let $\kappa=4$, and let the part $A'$ of the key that multiplies some four rows $i\ge n$ be invertible. Let $U=As$, and let $s'$ be any other column of bytes on the first $n$ rows. A prover can fold $U$ in a step of shape $n$ with the claims of $s'$, run 148 further steps of shape $n$, and hold an opening on $\hat{n}$ rows for the last accumulator. Its first $n$ rows are those of an honest prover with content $s'$, and its other rows have norm at most $2^{18}$.

*Proof.* Solve $A'x=A(s-s')$, and let $f$ be $s'$ with $x$ on those four rows, so that $Af=U$. Run the honest prover on whole columns of $\hat{n}$ rows, splitting each integer cell as a centered byte plus 256 times an integer. Commitments are computed on all rows, so $`U_{I,0}+bU_{I,1}=U_I`$. Every defect reads only the rows $`i<n`$, where the run is honest for $s'$.

Let $x_l$ be the norm of the 256 extra cells after $l$ further steps, so that $x_0\le 8p$ after centering. Their low part has norm at most 2048 and their high part at most $x_l/256+8$. So $`x_{l+1}\le 81.5(x_l/256+2056)`$. This bound contracts to a fixed point below $2^{17.91}$, and is below $2^{18}$ after 148 steps. ∎

At $b_z=2^{21.15}$, the bound of Section H, the extra rows use under 2% of $b_z^2$. Whenever the honest rows leave that much room, the large step accepts, and with it a false evaluation of $U$.

Even with the defect, small shapes have limited use. A step's shape is at least that of its children. And rows in use almost always stay in use, since a fold of integral columns vanishes on a row where one of them is nonzero for at most one value of that column's challenge (Lemma 15(a)). A full set fills every row, so every step that opens one, or descends from such a step, has the largest shape. Names likewise fix $A$, $\kappa$, $\hat{n}$ and $B$ from the start of the chain.

### Challenges as cells

The parent has to turn outputs of $G$ into the bits of the test polynomials and the coefficients of the folding challenges. The prover supplies these as cells, and the circuit checks that they recompose to the hash output.

**Condition 2 (challenge cells).** The cells that decompose a hash output into test polynomials satisfy $x(x-1)=0$, with at most 254 to an element. Those of the folding challenges satisfy $x(x^2-1)(x^2-4)=0$, with for example 109 base-5 digits and one bit to an element. The squared norms $\chi_I$ are range-checked.

This leaves the prover almost no choice, since $`2^{254}<p<2\cdot 5^{109}<2p`$. An element has at most one string of bits, and a uniform element has none with probability $2^{-128.9}$. It has at most two strings in base 5, and a given list of 109 digits is available for at most two elements. So choosing between strings raises the probability of any set of values by a factor of at most $`2\cdot 5^{109}/p<1.07`$ per element.

It might seem enough to check the bits with $\mathrm{Rng}$, which the step already has. But $\mathrm{Rng}$ allows the digit 2. A prover can then move each bit down one place and double it, which makes a test polynomial even. An even test polynomial does not notice cells equal to $1/2$, although no element of $\mathbb{F}$ is larger.

**Proposition 9 (an even test polynomial).** Suppose that the cells $x_j$ of the test polynomials are checked only by $\mathrm{Rng}$ and by $\sum 2^jx_j=G(\cdot)$, and that a third-level test polynomial $`\zeta_{3,t}`$ occupies positions $o,\ldots,o+133$ of one element. Then there is an instance $(U,r,V)$ for which any witness would solve Module-SIS at norm $2b_z+8$. Yet a prover can make all defects vanish on it, except with probability about $2^{-o-1}$, and with probability above $1/2$ its digit columns fold to an integral vector of norm at most 326. The same holds, without the exception, if instead the projection defect is dropped.

*Proof.* Let $\epsilon_j$ be the bits of the element. Put $`x_j=2\epsilon_{j+1}`$ for $`o\le j<o+133`$, and $`x_{o+133}=0`$. This loses the bit $\epsilon_o$. If that bit is 1, let $`j^{*}<o`$ be the highest position with $`\epsilon_{j^{*}}=0`$, and put $x_j=2$ for $`j^{*}\le j<o`$, which adds $`2^{j^{*}+1}+\sum_{j^{*}<j<o}2^j=2^o`$. The other cells keep their bits. This fails only if the low $o+1$ bits are all 1. Now $`\zeta_{3,t}=2\zeta'`$ with $\zeta'$ binary.

Let $q_0=1+X+\ldots+X^{d-1}$, so that $(1-X)q_0=2$ in $R$. Choose a row $i$ whose third index is $t$, and let $z^{\circ}$ be $q_0/2\in R_p$ on row $i$ and zero elsewhere. Take $U=Az^{\circ}$, the matching $V$, the digit columns $(z^{\circ},0)$ and $\chi=d/4$, with zero accumulators for the other children. The norm defect vanishes. The output $\sum\psi z^{\circ}$ of the test has integer coefficients of at most $4\cdot 64\cdot 2993$, where the factor 4 allows for changed cells in the other two levels.

The product $cq_0/2=c/(1-X)$ is integral when the coefficient sum of $c$ is even. That has probability $(1+5^{-64})/2$, because each coefficient $x$ has $\mathbb{E}(-1)^x=1/5$. The product's norm is at most $81.5\cdot 4$. Finally, if $z$ were a witness for $U$, then $2z$, less $q_0$ on row $i$, would be a kernel vector with some odd coefficients and norm at most $2b_z+8$. ∎

If the test polynomials are packed end to end, four at the third level have $104\le o\le 118$, so the exception is negligible. The base-5 check has to be exact too. Three free bits for each digit would let $c$ leave the set for which $T$ and $\mu$ are proved.

### The order of messages

The parent must check the child's fold, $U=\sum c_jU_j$ and $V=\sum c_jV_j$. These are $\kappa+1$ equations in $R_p$, and it checks them at a random point. Let $P_w$ be the difference of the two sides of equation $w$, not reduced modulo $X^d+1$. The prover supplies quotients $q_w$, honestly with $P_w(X)=q_w(X)(X^d+1)$. For challenges $\alpha$ and $\xi'$, the circuit tests

```math
\sum_w\alpha^{w-1}\left(P_w(\xi')-q_w(\xi')(\xi^{\prime d}+1)\right)=0.
```

**Condition 3 (order and separate groups).** All the quotients, the digits of $c$ and the packed commitments precede $\alpha$ and $\xi'$. The products in the test follow in the next round's group. They and the digits $\delta$ are checked with challenges drawn after that group. Each group is its own column, with its own folding challenge.

**Lemma 10 (checking a fold).** (a) If all $P_w$ and all $q_w$ are fixed first, with $`\deg q_w<d`$, a false fold passes the test with probability at most $(2d+\kappa)/p$. (b) If a quotient may be sent after $(\alpha,\xi')$, every $(U,V)$ passes unless $\xi^{\prime d}=-1$ or $\alpha=0$. (c) If only the sum of the commitments from different rounds is folded, the earlier ones bind nothing.

*Proof.* (a) A false equation makes the left side a nonzero polynomial of total degree at most $2d-1+\kappa$. (b) Solve the test for a constant $q_w$. (c) After the challenges, choose any column $s$, and send $As$ minus the earlier commitments as the last one. ∎

### The base case

The recursion has to start somewhere, so a step can set a *base flag* in place of a child. The prover should have no say in what the absent child contributes. Nor can a step take it for granted that a polynomial is nonzero.

**Condition 4 (base case).** The ideal error is taken with zero contents allowed. A base flag forces the trivial header, slots that the step cannot refer to, and a zero claim on the registry. Unused outputs are fixed to the constant 1, and columns added as padding keep their folding challenges.

**Lemma 11 (zero contents).** A test $U\ne 0$ on commitments does not exclude the zero content, and a product check $f(\eta)g(\eta)=h(\eta)$ accepts $f=h=0$ with any $g$.

*Proof.* The 32 centered bytes of $p$ lie in $[-103,77]$ and read as 0. A column that holds them is nonzero and has norm below $\beta$, so its commitment is nonzero unless the column solves Module-SIS. The product check reads $0=0$. ∎

So a union with the zero polynomial says nothing about the other set, and a glance at the commitment will not catch it. We have not shown that the values fixed by Condition 4 suffice for the steps of a ledger.

### The digits of a commitment

Our prime is just above $4^{127}$. With 127 base-4 digits we miss a few field elements, and with 128 we hit almost every one four times.

**Condition 5 (digits of commitments).** Use 127 digits for each element, keep the strings in the witness, and add the SIS advantage for $B$ to the error.

**Lemma 12 (digit strings).** With 128 base-4 digits in $`\{-1,\ldots,2\}`$, all but a $2^{-126.9}$ fraction of the elements have four strings. With 127 digits every element has at most one, and a $2^{-128.9}$ fraction have none.

*Proof.* The strings correspond bijectively to $2^{256}$, or $2^{254}$, consecutive integers. We have $`3p<2^{256}<4p`$ with $4p-2^{256}\approx 2^{127.1}$, and $p-2^{254}\approx 2^{125.1}$. ∎

At rank 4, four strings per element would let a prover choose among about $4^{256}$ hash inputs for one commitment, or $2^{1024}$ for a set. Uniqueness has a small price: two uniform commitments include an element with no string with probability $2^{-119.9}$. The honest class must exclude such commitments, and we leave open what to do if the chain fixes a set that has one.

## F. Names of 32 bytes

A set's two commitments take 16 kB at rank 4, and we would like to refer to them in 32 bytes. So let a name be $h(B\delta)$, where $h$ is a hash and $\delta$ lists the digits of a tuple of commitments. Names may have a matrix $B$ of their own, which we size at 32 rows and two commitments wide. An opening of the name is a list $\delta$ with entries in $`\{-1,\ldots,2\}`$, together with loose openings of the commitments that it recomposes to.

**Lemma 13 (hashed names).** (a) Two openings of one name with different views give a collision of $h$, a nonzero kernel vector of $B$ with entries in $[-3,3]$, or a Module-SIS solution of norm at most $\beta$. (b) In the step of Section D, a content that is read from bytes has several accepted names.

*Proof.* (a) If $B\delta\ne B\delta'$, we have the collision. If $B\delta=B\delta'$ with $\delta\ne\delta'$, we have the kernel vector. If $\delta=\delta'$, the commitments agree and Lemma 1 applies.

(b) Add 256 to a byte, and subtract 1 from the next byte of the same element. The reading is unchanged, and no defect sees a name's unchecked bytes except through its reading. Of the many such carries, take one whose commitment has digits. The two views differ, so by (a) the names differ, unless we have found a collision, a kernel vector or a solution. ∎

If $h$ gives one element of $\mathbb{F}$, [the generic count](../../conventions.md#profiles-p1-and-p2) puts a collision at about $2^{127}$ classical queries or $2^{85}$ quantum ones.

Part (a) fixes the views. To fix the content, the reading and the number of commitments must be fixed too, either by the name's place or by a tag that $h$ absorbs. Otherwise the same columns can be read in two ways, and a zero commitment, whose digits are all 0, can be appended without changing $B\delta$. With these fixed, a name determines its content, but a content determines its name only where someone recomputes it from canonical bytes. A name made inside a proof can be a private tag that the chain cannot rebuild. No state should be tied to such a name.

## G. Hiding: a linkable release and masking lemmas

Tachyon wants [a released proof to be unlinkable](../../goals.md#r18) to the proofs that it was made from. That calls for hiding even from the parties who made or saw those proofs. A natural attempt is to bury the inputs under two more steps, and mask the last. We show two ways in which our version of it fails. Then come three lemmas on masking, which apply beyond it.

### The two-step release

The releaser runs two closed steps. The *inner* step absorbs the inputs. Only its stage columns are randomized, and its other columns and its round messages are determined by the inputs and the earlier challenges. Each challenge is $G$ of a prefix of the transcript, which consists of the parameters, the children's instances, a retry nonce with polynomially many values, the digests of the stage commitments and the messages sent in the clear.

The *outer* step absorbs the inner accumulator $(U_A,r_A,V_A)$, whose witness is $z_A$, and folds the inner stage columns. It splits $z_A$ over three columns $s_0,s_1,s_2$. In each it fills a reserved set $\Omega$ of 128 rows with random cells, the *blinders*, which are meant to hide that column's commitment and evaluation. It adds a mask column to hide the fold. With $`A_{\Omega}`$ the part of the key that multiplies the rows in $\Omega$, it proves that the columns recompose to $U_A$ once the blinders are taken out:

```math
U_A=\sum_tb^tAs_t-A_{\Omega}\sum_tb^ts_{t,\Omega}.
```

The released proof shows the outer step's pairs $(U_j,V_j)$. It also shows the point $r_A$, which the last check of the outer sumcheck needs.

That point gives the inputs away. It is a hash of the inner transcript, and the only randomness in that transcript is in the stage commitments, which the release shows, and in the nonce, which has few values. Consider an adversary that supplies two valid inputs for one public output, receives the release of one, and guesses which. Its advantage is the difference between its probabilities of answering 0 in the two cases.

**Proposition 14 (the release is linkable).** If the two inputs differ in a child's instance, an efficient adversary has advantage at least $`1-\mathrm{Adv}_{\mathrm{coll}}(G)`$, where the last term is the probability of finding a collision of $G$.

*Proof.* The inner stage commitments are among the $U_j$ shown. From these and input 0, recompute the inner transcript round by round, once for each value of the nonce: each clear message follows from the input and the earlier challenges, and each challenge from the prefix. Answer 0 if some result is $r_A$. For a release of input 0, the nonce that it used gives a match. For a release of input 1, a match gives two prefixes with different instances and equal hashes, which a simulation of the game outputs as a collision. ∎

So a release must show no inner challenge that can be recomputed from a candidate input. A secret salt would hide only computationally, under an assumption on the hash. Another candidate puts the instances, headers and $\chi_I$ in blinded groups, masks the sumcheck messages, merges the inner registry claim under the masks, and gives all steps one shape. We have no proof that it hides.

The second failure is that the reserved rows can be used only once.

**Lemma 15 (support; second release).** (a) If a folded integral column is nonzero on row $i$, then $z_i=0$ with probability at most $5^{-64}$. If $z_i\ne 0$, then a digit column of $z$ is nonzero on row $i$. (b) Let $z_A$ be nonzero on $\Omega$. Columns that satisfy the equation for $U_A$ above, and that recompose outside $\Omega$ to norm at most $b_z$, solve Module-SIS at norm $2b_z$.

*Proof.* (a) Fix the other challenges. Two values of $c_j$ with $z_i=0$ give $`\bar{c}s_{j,i}=0`$ in the integral domain $R$, so $\bar{c}=0$. The second claim holds because the digit columns recompose to $z$. (b) Let $z'$ be $\sum b^ts_t$ with the rows in $\Omega$ set to zero. The equation says that $Az'=U_A=Az_A$, and $z'\ne z_A$. ∎

A release has blinders on $\Omega$, and a full set fills every row, so descendants of either cannot be released. Yet Tachyon releases a proof again after merging it, unmerging it or moving it to a later state of the chain. One could try holding the $\Omega$ part of $z_A$ in other cells, but we have not proved that this works.

### How much randomness hides a commitment

Anyone who can guess a column $s$ can test the guess against $As$. Blinders add a random term $W$ to the commitment. If that term is independent of $s$, it can hide statistically only by being close to uniform on the whole group that changes of $s$ generate.

**Lemma 16 (free entropy).** Let $\Phi$ map columns additively to a finite group. Let $H$ be generated by the differences $\Phi(s)-\Phi(s')$ of the pairs to be confused, with each element of $H$ a signed sum of at most $\ell$ of them. Let the blinding term $W\in H$ be independent of $s$.

(a) If $\Phi(s)+W$ and $\Phi(s')+W$ are within statistical distance $\epsilon$ for all such pairs, then $W$ is within $\ell\epsilon$ of uniform on $H$.

(b) Let $d=64$, and let $W\in R_p^6$ be a function of 8,192 integer cells with mean square at most $810^2$. Then $W$ is at distance above 0.23 from uniform on $R_p^6$.

*Proof.* (a) $W$ and $W\pm g$ are within $\epsilon$ for each generator $g$, so $W$ and $W+g$ are within $\ell\epsilon$ for all $g\in H$. The average of the distributions of $W+g$ is uniform.

(b) Let $M=8192$. By Markov's inequality, the cells have norm at most $1.14\cdot 810\sqrt{M}$ with probability at least $1-1.14^{-2}>0.2305$. Unit cubes around such points lie in a ball of radius $923.9\sqrt{M}$, whose volume is at most $`(2\pi e\cdot 923.9^2)^{M/2}<2^{384\cdot 254-61}`$. So $W$ falls with probability above 0.2305 in a set of uniform mass below $2^{-61}$. ∎

Take $\Phi(s)=As$, and let any two columns of bytes be a pair. For almost all keys, the commitment to uniform bytes is close to uniform, as Lemma 3 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) shows at rank 4, by a count that has ample room for rank 5. So these commitments cover more than half of $R_p^{\kappa}$, and every element is a difference of two of them. Hence $H$ is all of $R_p^{\kappa}$, with $\ell=1$. For $\Phi(s)=(U,V)$ at a fixed point $r$, its dimension over $\mathbb{F}$ is up to $(\kappa+1)d$, less the evaluations that the ideal step shows anyway. So each hidden column needs about 320 free field elements at rank 4, and 384 at rank 5. Part (a) does not cover computational hiding, or challenges that depend on $s$.

Part (b) is our 128 rows of blinders at rank 5, at a width that suits Lemma 18 below. Carries between bytes stretch the integers by up to 257, so that lemma wants a standard deviation above 601, for the smoothing width 5.86 of [the closed merge](module-sis-closed-merge.md). At 810, with 22 masked columns folded by a map of squared operator norm 4,250, as in the hiding release, [we compute](../../code/recursion/polynomial-oracle-folding/sizes.out) a deviation of 58,400 for the mask, and a norm of $2^{24.65}$ for the masked fold. At that width the blinders fall just short. Gaussian cells lack the entropy of about six field elements, and would need at least 131 rows. How many rows suffice is open, and randomizing the data cells as well may cover the deficit.

### The mask's coefficient

It would be natural to fold the mask $y$ like any other column, with a challenge of its own. But half of the challenges have an even coefficient sum, and a mask multiplied by one of those hides no parity.

**Lemma 17 (mask coefficient).** Let $`z=c_0y+\sum_{j=1}^kc_js_j`$, with integral columns and all challenges drawn from $\mathcal{C}$. Let $s_1+bs_2+b^2s_3=x$ on row $i$, with $b$ even. With probability above $2^{-k-2}$ over the public $c$, the fold $z$ reveals the parity of the coefficient sum of $x_i$, for all such rows at once.

*Proof.* Reduction modulo $1-X$ maps $R$ onto $`\mathbb{F}_2`$ by that parity. With probability at least $2^{-k}(1-5^{-64})/2$, the challenge $c_1$ is odd and all the others are even. Then $`z_i\equiv s_{1,i}\equiv x_i`$. ∎

This is why the mask of Section D takes the coefficient 1.

### Masking with carries

The freedom that gave one content several names can also hide it. In base 10, the digits $(7,3)$, $(17,2)$ and $(-3,4)$ all read as 37. In the same way, the cells with a given reading form a coset of a lattice $\Lambda$ of carries. The claims of $\Pi_0$ speak only of readings, so a prover may draw its cells from a Gaussian on that coset. If this Gaussian and the mask are wide enough, the fold forgets the coset, except for its component orthogonal to $\Lambda$. [Lyubashevsky](https://eprint.iacr.org/2011/537)'s rejection sampling removes that component.

[Bourse, Del Pino, Minelli and Wee](https://eprint.iacr.org/2016/381) randomize digits in this way to make homomorphic encryption hide its circuit. [Hwang, Seo and Song](https://eprint.iacr.org/2024/306) draw encodings from cosets to avoid rejection sampling in a polynomial commitment. [Dall'Ava](https://eprint.iacr.org/2026/1857) blinds a whole interactive lattice fold, with masked sumchecks and rejection sampling.

For the lemma, $s$ is a Gaussian width. Let $\varrho_s(x)=e^{-\pi\Vert x\Vert^2/s^2}$, and let $`D_{Z,s}`$ be the distribution on a set $Z$ proportional to $\varrho_s$. The smoothing parameter $`\eta_{\epsilon}(\Lambda)`$ is the least $\eta$ with $`\varrho_{1/\eta}(\Lambda^{*}\setminus 0)\le\epsilon`$, where the dual is taken in the span of $\Lambda$.

**Lemma 18 (carry masking).** Let $\Lambda\subseteq\mathbb{Z}^{kN}$ be a lattice of any rank, covering all rows at once, with span $\mathcal{H}$. Let $u\in\mathbb{Z}^{kN}$, and let $u^{\perp}$ be its projection orthogonal to $\mathcal{H}$. Let $C:\mathbb{Z}^{kN}\to\mathbb{Z}^N$ be the fold by $c$, of operator norm at most $S_c$, and let $v=Cu^{\perp}$ have $\Vert v\Vert\le v_0$. For some $\epsilon\le 1/2$ and $\epsilon_0\le 1/32$, let the widths satisfy

```math
s^{-2}+S_c^2s_0^{-2}\le\eta_{\epsilon}(\Lambda)^{-2}\qquad\text{and}\qquad s_0\ge\eta_{\epsilon_0}(\mathbb{Z}^N).
```

Draw the cells $`w\gets D_{\Lambda+u,s}`$ and the mask $`y\gets D_{\mathbb{Z}^N,s_0}`$, independently of each other and of $c$. With $\sigma_0=s_0/\sqrt{2\pi}$ and $\alpha=\sigma_0/v_0$, keep $y$ with probability

```math
\min\left(1,\frac{\varrho_{s_0}(y+v)}{M\varrho_{s_0}(y)}\right),\qquad\text{where } M=e^{13.33/\alpha+1/(2\alpha^2)}.
```

Then, given $c$, the decision depends on $(y,v)$ only, and its rate lies in $`[(1-2\epsilon_0)(1-2^{-128})/M,\,1/M]`$. The kept fold $z=y+Cw$ is within $4\epsilon+2^{-128}$ of a distribution that depends on $(c,\mathcal{H},s,s_0)$ only.

*Proof.* We first show that rejection shifts the center of the mask to $-v$. By Poisson summation, $`\varrho_{s_0}(\mathbb{Z}^N+t)\in s_0^N[1-\epsilon_0,1+\epsilon_0]`$ for every $t$, with the maximum at $t=0$. Let $`g(y)=\varrho_{s_0}(y+v)/\varrho_{s_0}(\mathbb{Z}^N+v)`$ and $`\iota=\varrho_{s_0}(\mathbb{Z}^N+v)/\varrho_{s_0}(\mathbb{Z}^N)\in[1-2\epsilon_0,1]`$. The kept mass at $y$ is at most $\iota g(y)/M$, with equality unless $`\varrho_{s_0}(y+v)>M\varrho_{s_0}(y)`$.

With $y'=y+v$, this exception reads $(\Vert v\Vert^2-2\langle y',v\rangle)/(2\sigma_0^2)>\ln M$, which forces $`-\langle y',v\rangle>13.33\,\sigma_0v_0`$. Completing the square gives $`\mathbb{E}_ge^{-\lambda\langle y',v\rangle}\le\frac{1+\epsilon_0}{1-\epsilon_0}e^{\lambda^2\sigma_0^2v_0^2/2}`$, so the exception has $g$-mass at most $`\frac{33}{31}e^{-13.33^2/2}<2^{-128}`$. This gives the rate. The kept distribution is at least $g$ off the exception, so it is within $2^{-128}$ of $g$.

Now let $y$ follow $g$, and we show that $z$ forgets $u$. Write $w=u^{\perp}+x$, where $x$ lies in the coset $\Lambda+u-u^{\perp}\subseteq\mathcal{H}$ and has probability proportional to $\varrho_s(x)$. For $z\in\mathbb{Z}^N$ the vector $y=z-Cw$ is integral and $y+v=z-Cx$. So $\Pr[z]$ is proportional to $`\sum_x\varrho_s(x)\varrho_{s_0}(z-Cx)`$.

Put $Q(x)=\Vert x\Vert^2/s^2+\Vert Cx\Vert^2/s_0^2$ on $\mathcal{H}$. Completing the square writes the exponent of each term as $-\pi(Q(x-x_z)+q(z))$, where $x_z\in\mathcal{H}$ and $q(z)$ do not depend on $u$. With $`\eta=\eta_{\epsilon}(\Lambda)`$ we have $Q(x)\le\Vert x\Vert^2/\eta^2$, so the dual form is at least $\eta^2\Vert\cdot\Vert^2$. Poisson summation then puts the sum of $e^{-\pi Q}$ over any coset within a factor $1\pm\epsilon$ of a constant. So $\Pr[z]$ is at most $(1+\epsilon)/(1-\epsilon)$ times the distribution proportional to $e^{-\pi q(z)}$, and the distance is at most $2\epsilon/(1-\epsilon)\le 4\epsilon$. ∎

For field elements, $\Lambda$ is the lattice of digit vectors that read as 0 modulo $p$. It has full rank, so $v=0$ and nothing needs rejecting. For a short $`x=\sum_{t<3}b^ts_t`$, split over the integers, $\Vert u^{\perp}\Vert\le\Vert x\Vert/b^2$. Rejection has only this small remainder to hide, and a mask with $\alpha=25$ gives $M=1.71$.

The bound $S_c$ must either hold for every $c$, or be enforced by a filter that looks at $c$ alone. The rate may depend on $v$, and so may the distribution of $c$ in a kept try. With one $v_0$ for all $c$, its density is at least $1-2\epsilon_0-2^{-128}$ times that of a drawn $c$ that passes the filter. So the pair $(c,z)$ is within $4\epsilon+2\epsilon_0+2^{-127}$ of a distribution that does not depend on $u$. At $N=2^{17}$, any $s_0\ge 6$ allows $\epsilon_0=2^{-145}$.

The lemma takes the samplers and the coin to be exact. If each try draws afresh and is within $\epsilon'$ of exact, couple the tries one by one. The kept pair then moves by at most $\epsilon'$ times the expected number of tries that pass the filter, which is below $1.07M$.

None of this covers the joint distribution with the commitments and the $V_j$, or a hashed $c$. So the lemma is one ingredient of a hiding release.

### The releaser's randomness

A mask cancels in the difference of two folds, which is how Lemma 5 extracts the columns. So a releaser must never answer two challenges under one set of masks, and must not release an aborted attempt. Both steps should use true randomness, or else derive it with a PRF from everything that could change a challenge. That means the request, all inputs, the parameters, a digest of the program and its layout, all earlier commitments and a retry counter. The PRF's key must be the releaser's secret and independent of the inputs, or anyone who guesses the inputs recomputes the masks. Hiding is then computational, and the PRF's advantage joins its error.

## H. Parameters and costs

These figures take $a=2$ children, $n=2^{11}$ rows and $d=64$, so that $N=2^{17}$. [A second script](../../code/recursion/polynomial-oracle-folding/sizes.py) computes [the bounds, block sizes and sizes](../../code/recursion/polynomial-oracle-folding/sizes.out), along with the constants of Sections E to G.

### The test and the error

The shortness test draws 25,728 challenge bits. At $L=22$ its output takes 26,356 range-checked cells, and Lemma 7 allows $b_z\le 2^{21.36}$. A release with carries between bytes needs $b_z=2^{24.65}$ (Section G) and so $L=24$, for which the squared norm is at most $`2^{249}<p`$. Spare digits are not harmless, because they widen the window that a malicious prover may use. At $L=26$ the condition against wrapping fails.

At the parameters given after Theorem 6, its three middle terms are $3\cdot 2^{-134}\approx 2^{-132.4}$, $k\mu\le 2^{-135.5}$ and a field term below $2^{-239}$. An error of $2^{-256}$, as in [our profile P2](../../conventions.md#security-bounds), is out of reach with challenges in $\mathbb{F}$, since $m/p$ alone is $2^{-241}$.

These terms are for one attempt. Redraws of the folding challenge multiply the second term by their number (see the remarks after Theorem 3 of [release, then absorb](release-then-absorb.md)), and the runs by up to that number. At the success rate of 0.47 given after Lemma 7, it takes 140 draws to fail with probability below $2^{-128}$, and for $k\le 45$ the three terms then total less than $2^{-128.8}$. Attempts that redraw every challenge also multiply $\varepsilon$ and the other two terms, and 140 of them raise that total to about $2^{-125.2}$.

### Lattice sizes

Our challenges give $`\beta=652\,b_z`$. We take $b_z=2^{21.15}$, which is 1.4 times the typical norm of a fold of 30 full columns of uniform bytes, and so $\beta=2^{30.5}$. Since $b_z$ is the same throughout the system, room for such a release would raise every step to $\beta=2^{34}$.

We estimate the BKZ block size $\mathfrak{b}$ by the usual core-SVP formula, extrapolated to this modulus:

```math
(\log_2\beta)^2=4\kappa d\,\log_2p\,\log_2\delta(\mathfrak{b}),\qquad\delta(\mathfrak{b})=\left(\frac{(\pi\mathfrak{b})^{1/\mathfrak{b}}\,\mathfrak{b}}{2\pi e}\right)^{1/(2\mathfrak{b}-2)}.
```

For $B$, the number of rows replaces $\kappa d$, and $\beta$ is the largest norm of a vector with entries in $[-3,3]$. One can also reduce from an instance with six times the rank and a modulus near $2^{42}$, by [the modulus-switch lemma](release-then-absorb.md#lemma-modulus-switch-trading-modulus-for-rank) of release, then absorb, and apply the formula there. The last column is what that lossy reduction guarantees. It also divides the success probability by 3, and raises the expected time by a factor of up to $3/2$.

| Instance | Norm | Estimated block size | Through modulus switching |
|-|-|-|-|
| $A$ at rank 4 | $2^{30.5}$ | 772 | 457 |
| $A$ at rank 5 | $2^{34}$ | 778 | 479 |
| $B$ for transcripts: 24 rows, one commitment of rank 4 or 5 | $2^{9.1}$, $2^{9.2}$ | 833, 794 | 255, 246 |
| $B$ for names: 32 rows, two commitments of rank 4 or 5 | $2^{9.6}$, $2^{9.7}$ | 1,058, 1,012 | 339, 328 |

The SIS instances of ML-DSA-65 and ML-DSA-87 have block sizes 638 and 909. Ranks 4 and 5 are the least whose estimates reach 638, since one rank less gives 520 and 574. The reduction loses about 6.4 bits of norm for $A$ and nearly 5 for $B$. That matters more for $B$, whose norm has only 9 or 10 bits to begin with. For $A$ at rank 4 there is a tighter switch, [Lemma M+](lattice-proof-node.md#the-commitment-key-at-an-ordinary-modulus) of the lattice merge proof. It goes to rank 20 and a 50-bit modulus, and loses only 3.4 bits of norm. It guarantees 565 at $\beta=2^{30.5}$, and divides the success probability by about 16.

### Bytes

Whoever checks a step, or closes the loop over it, needs $z$, at 16 bits per cell, and all the pairs $(U_j,V_j)$. That makes $16N+255k(\kappa+1)d$ bits: 262 kB, plus 10.2 kB for each column at rank 4, or 12.2 kB at rank 5. The sumcheck adds 1.8 kB.

A merge of two sets into a third has four digit columns, one range-checked column and six columns of sets. These 11 columns give 376 kB at rank 4, or 399 kB at rank 5. The second figure keeps $z$ at 16 bits per cell. A released $z$ does not fit two bytes, since its mask alone has deviation 58,400 (Section G). Its parent needs a third digit column or a larger base, and Lemma 7 covers neither. Each set that a proof carries adds another 262 kB. A closed loop has more columns, since a parent must hold its children's stage columns and verifiers. The closed merge has 29, of which seven go to three sets and a hashed name.

At rank 4, $B$ spends 25 MB of memory on transcripts and 67 MB on names.

### Time

[One of our programs](../../code/recursion/polynomial-oracle-folding/), [`kernels.cpp`](../../code/recursion/polynomial-oracle-folding/kernels.cpp), times the passes that the compiler adds to this merge at rank 4, on one core of a Xeon Platinum 8488C. It uses the kernels of [the lattice-node design's prototype](../../code/systems/lattice-node-design/) for commitments, evaluations, norms and the fold, and straightforward code for the test and the range defect.

| Pass | [Milliseconds](../../code/recursion/polynomial-oracle-folding/kernels_times.out) |
|-|-|
| Commit to four columns, and later to one | 1.9 and 1.4 |
| Shortness test | 11–12 |
| Range defect | 5.9 |
| Norm defects, and the linear forms in the children's rows | 1.0 |
| Values $V_j$ and fold | 0.8 |
| Sum | 22–23 |

The claims of $\Pi_0$, and the product of the sets, come on top. A pass of commitments over 16 columns takes 6.6 ms, which is about 0.35 ms for each column after the first. One pass over the 24 rows of $B$ for transcripts takes about 1 ms. One over the 32 rows for names takes roughly 6 ms at rank 4 and 8–9 ms at rank 5.

### Comparison

The two commitments to the new set hold the step's own witness, and a folding scheme would count them among its inputs. The fold itself sends 49 kB in this merge: one commitment per child, one for the output of the shortness test, the 11 evaluations $V_j$ and the sumcheck. Two published folds over small moduli send less by that count, though at different parameters. [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359) report about 30 kB per step for Cyclo, and [Osadnik](https://eprint.iacr.org/2026/1809) reports 5.5 kB for PikkuFold.

## I. A closed variant, and open questions

[The closed merge over Module-SIS](module-sis-closed-merge.md) specifies a variant of the closed loop, with 29 columns, a single step circuit and a sponge of rate 7, which needs 50 permutations per child. A count puts a proof at 572 kB, plus one set. [The lattice-node design](../systems/lattice-node-design.md) builds a variant of that merge, which runs in roughly 50 ms. Section F of the closed merge compares it with hash-based recursion.

Those proofs reveal their witness, and [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) masks them. Its Section F adds a second level of folding, which shortens a proof, and sketches how the two levels compose. Part 2 of [the lattice merge proof](lattice-proof-node.md) treats names read as wires.

For the compiler on this page, three further questions remain.

- Does this step have a hiding release? We have proved none, at either rank. A statistically hiding one at rank 4, together with a form of Theorem 6 for steps that read names as wires, would give the whole system the smaller commitments of Section H.
- Can a shortness test with small slack at any modulus, such as that in Section A of [the merge with four challenges](four-coin-merge-node.md), replace Lemma 4?
- Can a compiler avoid the fresh name that Section B spends on each carried combination?
