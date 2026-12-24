# Proof-carrying data at any depth in a low-degree oracle model

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets strangers merge proofs of payments, and then merge the results, to any depth. This is *proof-carrying data* (PCD): each proof vouches for a message and for the proofs that it was made from. Tachyon's proofs are built on elliptic curves. Hash-based proofs can be merged too, but [their security analysis does not come along](../../07-recursion.md). A merge runs its children's verifiers in a circuit, those verifiers hash, and a circuit cannot compute a random oracle. Is there an ideal model in which the whole recursion can be proved secure?

[Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) found one: let the hash be a random low-degree polynomial, evaluated on strings of bits. Many claims about a polynomial can be reduced to one, so a circuit can take its hash values on trust and pass a single claim to its parent. Assuming also a collision-resistant hash, they build PCD of constant depth, with an extractor that rewinds the prover.

Here we show that in their model, Merkle trees and Fiat–Shamir give zero-knowledge PCD at any depth, from any interactive oracle proof that meets four hypotheses, and we construct such a proof over fields of superpolynomial size, for an oracle with enough variables (Theorem 8). No computational assumption is needed. The extractor is *straight-line*: it reads the oracle queries and never rewinds. Its error against classical queries has no factor for the depth or for the number of merges. A prototype merges two proofs in about 3 seconds without any hash circuit. The main price is the model itself, which has no known instantiation in software. [A second page](../quantum-proofs/quantum-query-pcd.md) treats quantum queries. The two number their results in one sequence, of which 10 to 17 and 20 to 26 are there.

## 1. Two ideas, and what they give

With a plain random oracle there are barriers. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out succinct arguments for general computations that query the oracle, and [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) rule out incrementally verifiable computation from the oracle alone, under mild conditions such as zero knowledge. So the oracle needs some structure.

### Many claims become one

Let $f$ be a polynomial of total degree at most $D$, in $m$ variables over a large field $\mathbb{K}$. The hash is its restriction to the *cube* $`\{0,1\}^m`$, but anyone may query $f$ anywhere in $\mathbb{K}^m$.

Suppose that a prover claims two hash values, $f(z_0)=y_0$ and $f(z_1)=y_1$. Draw the line $\gamma(X)=(1-X)z_0+Xz_1$ through the two inputs. Along it, $f$ is a polynomial of degree at most $D$ in one variable. The prover commits to a polynomial $p$ of that degree, supposedly $f\circ\gamma$, with $p(0)=y_0$ and $p(1)=y_1$. If either value is false, then $p$ is not $f\circ\gamma$, and the two agree at no more than $D$ points. So the verifier picks a random $\beta$ and keeps just one claim, $f(\gamma(\beta))=p(\beta)$. If an old claim was false, so is the new one, except with probability $D/|\mathbb{K}|$. The verifier has only interpolated, and has not evaluated $f$ anywhere.

With more points the line becomes a *curve*, a polynomial map from $\mathbb{K}$ to $\mathbb{K}^m$. The new claim has the same form as the old ones, so it can go on the next curve. A merge draws one curve through all the points that its children's verifiers query, their own leftover claims included, and hands on a single claim $f(Z)=v$. Whoever verifies the last proof checks it with one query. This reduction goes back to [Kalai and Raz](https://doi.org/10.1007/978-3-540-70583-3_44), and Chen, Chiesa and Spooner brought it to PCD.

### Errors add over points

With a plain random oracle, an extractor reads a Merkle tree off the list of the prover's queries. Here a prover can learn a hash without asking for it. Let $f$ have degree 3 in each variable, and fix a string $w$ of $m-1$ bits. Four queries to points $(X,w)$ off the cube determine $f$ on that whole line, and so reveal the hashes of $(0,w)$ and $(1,w)$.

But this cannot be done wholesale. If the degree is high enough, any $T$ queries single out at most $T$ cube points, which we call *located*, and everywhere else the hash is still uniform (Lemma 1). In the example, both points are located by the second query, while their values are still unknown. In general a point is located by where the queries fall, before the answer that reveals its value.

So we can treat the adversary much as if it had made $T$ ordinary hash queries, each at a definite time. Each has a small probability of going wrong, for instance by a collision or a lucky challenge. If none does, the extractor can read the witness of an accepted proof and find the children's proofs inside it. Children are located before their parents, so the recursion ends. We pay once for each point, however many proofs are built on it.

### Results

Section 2 states the four hypotheses. Section 3 proves three theorems against adversaries with unlimited computation and a bounded number of classical queries, and gives a proof system that meets the hypotheses over fields of superpolynomial size (Theorem 8).

- Every accepted proof unfolds into a directed acyclic graph (DAG) of valid steps. This holds even if the adversary has seen simulated proofs of false statements, at which the unfolding then stops (Theorem 4).
- Proofs can be simulated without their witnesses (Theorem 5).
- So the proofs can be taken out of a security game, such as a ledger's, if the game hashes only in a domain of its own and does nothing with a proof but make, release or verify it. What is left is a game about a plain random oracle, in which the adversary hands over its witnesses (Theorem 6).

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) (Remark 2.2) ask for a succinct argument with a straight-line extractor in this model, for circuits that call the oracle. Barbara, Chiesa and Guan (Section 2.8) ask whether such arguments can be ruled out if soundness is to be statistical. Theorem 8(b) gives one with both properties, over fields of superpolynomial size. [Chen et al.](https://eprint.iacr.org/2023/587) (Section 1.1) ask about quantum access to their related model, the arithmetized random oracle. This page's [quantum companion](../quantum-proofs/quantum-query-pcd.md) takes up that question for the low-degree oracle instead. It gives weaker analogues of the three theorems, for applications that hash only in their own domain (Section 4).

For a sense of scale, take the prototype's parameters, which are [profile P1](../../conventions.md#security-bounds): 256-bit digests, and a soundness error of $2^{-128}$ in each round. With an ideal $f$ and $2^{40}$ simulated proofs, extraction fails with probability at most about

```math
\frac{T}{2^{128}}+\frac{T^2}{2^{257}}+\frac{T}{2^{193}}.
```

The terms pay for lucky challenges, for collisions and for the simulated proofs. The first two are what one would expect of a single proof with no recursion. [We compute](../../code/recursion/low-degree-oracle-pcd/costs/classical_bits.py) that the sum reaches 1/2 at $T=2^{126.7}$ and 1 at $T=2^{127.5}$. On this page, *bits* are counted where a bound reaches 1 unless another error is named, so this is 127.5 bits. Against superposition queries the figure is about 62.

Code for $f$ would give more per evaluation than the oracle gives per query, since one evaluation at a point of $\mathbb{K}^m$ off the cube can be worth 128 queries (Section 2). Counted in such evaluations, the two figures are 120 and 58. All such figures assume that the prototype meets the four hypotheses. Theorems 27 and 28, in Appendix B, prove three of them for its protocol, run with true randomness. For a merge of two proofs, a compiled program, which we trust, checks the conditions that those theorems put on the circuit, and the part of the remaining hypothesis that wires in the children's verifiers. We assume the rest of it, and that the code runs the protocol.

### The price

The prototype of Section 5 takes 2.9 seconds for a merge. That is about four times as long as the 81 kB variant of [the recursive design](../systems/recursive-design.md), which computes its hashes in the circuit. A mergeable proof has 170 kB. A final proof, which cannot be merged again, has 110 kB and covers at most 256 payments.

Chen, Chiesa and Spooner (Section 2.1) point out that a hardware token can implement $f$. They also suggest trying the polynomial that the gates of a real hash compute, but find its degree prohibitive, at about $2^{25}$ or more for widely used hashes. The prototype follows their suggestion with TurboSHAKE128, which gives degree $2^{11}$. Treating this polynomial as a random one is a heuristic, and we have no evidence for it. The lack of a software instantiation is what led [Chen et al.](https://eprint.iacr.org/2023/587) to their own model.

Circuits that compute the hash for themselves also lie outside the low-degree model. Section 6 takes up an attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) that uses such a circuit.

## 2. Model and compiler

### The oracle

Let $V$ be the space of polynomials in $m$ variables over a finite field $\mathbb{K}$, either of degree at most $d$ in each variable (the *individual model*) or of total degree at most $D$ (the *total model*). Write $\Delta$ for the bound on the total degree, $dm$ or $D$. The oracle $f$ is a uniform $a$-tuple from $V$, so a query $z\in\mathbb{K}^m$ has its answer in $Y=\mathbb{K}^a$. The cube is $`C=\{0,1\}^m`$, and the hash is $`H=f|_C`$. Any advice that an adversary holds is independent of $f$.

The individual model with $a=1$ is Definition 4.16 of Chen, Chiesa and Spooner. The prototype uses the total model. For $D\ge m$ this falls under their more general Definition 4.2, being a linear code over $\mathrm{GF}(|Y|)$ whose restriction to $C$ is onto.

When $\mathbb{K}=\mathrm{GF}(2^{\nu})$, writing the coefficients in a basis splits $f$ into $a\nu$ uniform polynomials $g_i$ over $`\mathbb{F}_2`$, its *bit planes*. They correspond to the output bits of a real hash, whose code would give all the planes at a point at once. Since $g_i(z^2)=g_i(z)^2$, the planes at $z$ and the values of $f$ at the conjugates $z,z^2,z^4,\ldots$ determine each other. So all the planes at a point over $\mathrm{GF}(2^{\nu'})$ cost $\nu'$ queries. That is 128 for the prototype's field, and more for larger ones. (For a point outside $\mathbb{K}^m$ the conjugates are asked together, so the polynomials $q$ below can still be taken over $\mathbb{K}$.) In Lean, `pack_bij` and `pack_mem_iff` give the splitting, and `pack_query` and `pack_weight` show that the planes at such a point reveal $f$ on at most $\nu'$ dimensions.

### What queries reveal

Evaluation at $z$ is a linear functional $e_z$ on $V$. For a set $Q$ of points, let $`\langle Q\rangle\subseteq V^{*}`$ be the span of their functionals. Given $`f|_Q`$, points that are independent modulo $\langle Q\rangle$ have jointly uniform values. The cube points $w$ with $e_w\in\langle Q\rangle$ are *determined*, and form the set $\mathrm{Det}(Q)$.

To locate points we do the same in a space of lower degree, where dependence sets in sooner. Consider the polynomials $q$ that vanish on $Q\setminus C$ and are multilinear (in the individual model) or of degree at most $\delta$ (in the total model). The *locator* $R(Q)$ consists of their common zeros in $C$, together with $Q\cap C$. On the line of points $(X,w)$ in Section 1, a multilinear $q$ has degree at most 1, so if it vanishes twice it vanishes on the whole line. That is why two queries locate $(0,w)$ and $(1,w)$. A second locator $R'$ is defined in the same way, with $\delta'$ for $\delta$. It serves sets $J$ of points that only the analysis looks at.

We assume throughout that the degree has *slack*: either $d\ge 3$, or $D\ge m+\delta+\delta'$ with $R$ and $R'$ used on fewer than $2^{\delta+1}-1$ and $2^{\delta'+1}-1$ points. The prototype has $m=1{,}312$, $\delta=127$ and $\delta'=23$, so it needs degree 1,462, and it has 2,048.

**Lemma 1 (locator).** (a) $R$ is monotone, and $|R(Q)|\le|Q|$. (b) The values at the cube points outside $R(Q)\cup R'(J)$ are jointly uniform given $f$ on $Q$, on $J$ and at all other cube points. (c) $R(Q)$, and $\mathrm{Det}(Q)\subseteq R(Q)$ with its values, can be computed from $`f|_Q`$ in deterministic polynomial time.

*Proof.* (a) More points leave fewer polynomials $q$, and so more common zeros. On the space from which the $q$ are drawn, evaluation at a common zero lies in the span of the evaluations at $Q\setminus C$. So it is enough that cube points be independent on this space. For multilinear polynomials they all are. For degree $\delta$, any fewer than $2^{\delta+1}$ are: given a relation among them, a factor $X_i$ or $1-X_i$ cuts its support to at most half without emptying it, and $\delta$ such factors isolate one point.

(b) Let $w$ be outside both sets. Take $q$ vanishing on $Q\setminus C$ and $q'$ vanishing on $J\setminus C$, both equal to 1 at $w$, and let $`\mathrm{eq}_w`$ be the multilinear indicator of $w$. By slack, $`q_w=qq'\mathrm{eq}_w`$ lies in $V$. It is 1 at $w$, and 0 on $Q$, on $J$ and on the rest of the cube. So adding its multiples to $f$ moves $H(w)$ freely, and none of the other values.

(c) List the common zeros one coordinate at a time. A prefix of a zero is a zero for the projected points, so by (a) at most $|Q|$ prefixes survive at each length. To test dependence among some points, we need the span of the vectors of values that the monomials take on them. The monomials of degree $j$ in $X_1,\ldots,X_i$ are $X_i^e$ times those of degree $j-e$ in one variable fewer, with $e\le d$ in the individual model. So it suffices to keep a basis for each pair $(j,i)$. ∎

Lean proves (a) as `locR_mono` and `locR_card`. For (b), `locIndiv` and `locTotal` show in the two models that each such point is independent of all the others, and `Locator.uniform` draws the conclusion about values. Part (c) is not in Lean.

For $d=1$ or 2, slack can be had from three copies of the variables. Put $H(w)=f(w,w,w)$, and take this Boolean diagonal as the cube. Each factor of $q_w$ then lives in its own copy, and $R$ and $R'$ read the projections of points to theirs (`locTriple` in Lean).

### Programming the oracle

An answer $y\in Y$ splits into a digest $`\mathrm{dg}(y)\in\{0,1\}^{\sigma}`$ and a challenge part. We write $h=\mathrm{dg}\circ H$, and let $\eta$ bound the probability of any digest given the challenge part. If the two are disjoint bits, $\eta=2^{-\sigma}$.

A sampler $\mathcal{G}$ draws $f$ lazily, and completes it uniformly at the end. It can also *program* $H(w):=y$, unless $w$ is already determined, in which case it *refuses* and aborts. Programming a polynomial moves its values elsewhere too, so one might fear that the order of queries matters. It matters only through refusals.

**Lemma 2 (rank rule).** Let $\omega$ be all the randomness outside $\mathcal{G}$, and let the run $(\omega,f)$ be the one in which queries are answered from $f$. If its $n_p$ programmings agree with $f$ and none is refused, then the run has probability $`\Pr[\omega]\,|Y|^{n_p-\dim V}`$. So inserting, moving or deleting queries, while no party uses their answers, keeps the probability of each run that has no refusal in either world.

*Proof.* A query whose value is not yet determined matches $f$ with probability $1/|Y|$. The completion matches with probability $|Y|^{\mathrm{rank}-\dim V}$, and the rank is the number of such queries plus $n_p$. ∎

In Lean the two sentences are `rank_rule0` and `move`.

### Circuits and their proofs

A circuit $\mathcal{C}$ makes $M$ calls to the oracle, and takes their answers from its witness. A *trace* $\theta$ is a witness with a *row* $(z,\Upsilon)$ for each call, which claims that $f(z)\in\Upsilon$. Here $\Upsilon\subseteq Y$ has density at most $\eta$; it might be all the answers with a given digest. *Gate rows* have $z\in C$, and stand for hashes. *Accumulator rows* have any $z$ and a single value, and carry the children's leftover claims. A trace is *good* for a statement $x$ if $\mathcal{C}$ accepts, using only the bits of the answers that the rows fix, and every row is true.

The prover shows that it has a good trace by an *interactive oracle proof* (IOP), whose verifier reads a few symbols of long strings. The *index* $\Pi_0$ is an injective encoding of the circuit. In round $r\le\ell$ the prover sends a string $\Pi_r$ and a clear message $\mu_r$, and receives a challenge $\rho_r$. We write $\tau_r$ for everything before $\rho_r$. The verifier reads places fixed by $x$, $\mu$ and $\rho$, decides without $f$, and then tests $f(Z)=v$ for one pair $(Z,v)$ in $\mu$. The IOP must be complete for every $f$.

We compile it under $H$ with Merkle trees and Fiat–Shamir, by the BCS transformation of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). This gives an indexer $\mathcal{I}$, a prover $\mathcal{P}$ and a verifier $\mathcal{V}$, which make $`q_{\mathcal{I}}`$, $`q_{\mathcal{P}}`$ and $`q_{\mathcal{V}}`$ queries. The verifier never stops early. The constants in our bounds depend on how the hash inputs are laid out, which is as follows.

**Types and slots.** A cube point consists of a *type*, some *slots* of $\sigma$ bits, and data. A slot names another point by its digest, as a Merkle node names its children. Types are ordered. A type fixes the shape of the proof, a position in a tree, and the types that its slots name, which are distinct and lower than itself. Some types are left to the application. Their points form the set App, which the compiler avoids; the others are *proof points*. To *read under* a slot is to find the point of the right type with that digest, and then to read under that point's slots, taking 0 wherever no preimage is found.

**Cells.** Let idx be the root of $\Pi_0$, and let $`\mathrm{st}_0`$ be the digest of idx and $x$. A challenge may be longer than one answer, so round $r$ uses $b$ points $`(r,i,\mathrm{st}_{r-1},\text{roots of }\Pi_r,\mu_r,\text{nonce})`$, which together are the *cell* $\xi_r$. Their challenge parts form $\rho_r$. The point with $i=1$ is the cell's *head*, and its digest is $`\mathrm{st}_r`$. Every other cube point is its own cell and head, and slots name only heads. The nonce of $\xi_1$ has $\sigma$ fresh bits.

**Long messages.** A long $x$, and all that precedes the nonce, is hashed as a tree or chain under $\xi_1$, and is never programmed. A later long message, such as $Z$, is a tree that is opened whole, or is spread over rounds with empty challenges.

**Grinding.** A round may demand a proof of work. The prover appends the least counter that zeroes some challenge bits and passes any public test that it applies to the challenges so far alone. Challenges without the zeros are refused, and so cannot help a cheater. Over $N'$ grinds of one round, the number of tries exceeds $N'+19\sqrt{N'}+178$ times the largest mean with probability below $2^{-256}$, by a tail bound for the gamma distribution. We cap counts of honest queries there, and this probability, once per round, adds to every error that uses them.

In the prototype a point is 32 type bits and ten 128-bit words, of which a slot takes two. An answer is two words of digest and six of challenge.

![On the left, the points that a child's verifier queries: a chain of round cells with Merkle trees under them. On the right, the parent's curve through those points, the child's leftover claim and a mask, with one new claim on it.](figures/low-degree-oracle-pcd-1.svg)

The queries of a child's verifier are rows of its parent, and one curve reduces them to a single claim (Proposition 3).

### Four hypotheses

The first is round-by-round knowledge soundness, after [Canetti et al.](https://eprint.iacr.org/2018/1004) and [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834): a prover without a good trace needs a lucky, or *bad*, challenge in some round. Which challenges are bad now depends on $f$. For the line $\gamma$ of Section 1 they are the roots of $p-f\circ\gamma$, and to find them we must look at $f$ along $\gamma$.

**(H1)** There are sets $J(\tau_r)$ of at most $u$ points, the *probes*, and sets $`\mathrm{Bad}(\tau_r;f|_J)`$ of challenges, of density at most $\varepsilon$ for every $f$, where the density of a set is its probability under the challenge parts of uniform answers. A deterministic polynomial-time algorithm $`\mathrm{Ext}(\tau_{\ell})`$, which does not use the oracle, returns a good trace whenever $\Pi_0$ is the index of a circuit, the verifier accepts and no challenge is bad.

There is a circle to avoid here. The challenge is itself a value of $f$, so a prover could try to aim its curve at the very point that will supply the challenge. The bad set might then move with the challenge. The second hypothesis makes that as hard as guessing a digest.

**(H2)** The probes are fixed one query earlier. A fixed slot of $\xi_r$ names a cell that $\mathcal{V}$ queries, whose address, challenge (if it is a round cell) and subtree fix a set $J'\supseteq J(\tau_r)$ of at most $u'$ points.

The third says that the circuit is the recursive one. A predicate $\Phi^f$ decides whether a message $o$ follows from some input messages. A DAG of messages is *compliant* if $\Phi$ holds at every node that has children. A node without children is a *source*, and is in the *base case* if $\Phi$ accepts it with all inputs $\bot$.

**(H3)** The statement is $x=(\mathrm{idx},o)$ with $o\ne\bot$. The circuit checks $\Phi$. For each input *flagged* as a child, it checks that $\mathcal{V}$ accepts under idx, the queries of $\mathcal{V}$ being rows that fix the digests and, at round cells, $\rho_r$. The other inputs are $\bot$.

The fourth is honest-verifier zero knowledge. Take a set of tree points over $`\Pi_{\ge 1}`$ that holds the opened paths and is closed upwards. The *view* is $\mu$ and all the symbols in these points, and Hid is the set of the other tree points. Let $\omega_1$ be a part of the prover's randomness.

**(H4)** For all $f$ and good $\theta$, the following hold, with distances averaged over $\rho$ and $\omega_1$. The IOP prover's query points and $Z$ depend only on $(\theta,\rho,\omega_1)$. Given these and $f$, the view is $\zeta_0$-close to an accepting one drawn by a polynomial-time algorithm $`\mathcal{S}_0(\mathcal{C},x,\rho,Z,f(Z))`$. Given $\rho$, the point $Z$ is $\zeta_1$-close to uniform. Each point of Hid that has no slot has min-entropy $s$ given $\theta,\rho,\omega_1,f$ and the view, from a salt or from masks.

Put $\zeta=\zeta_0+\zeta_1$ and $`\eta^{*}=\max(\eta,2^{-s})`$. All these bounds are maxima over the circuits of a given size.

The simulator $\mathcal{S}(\mathcal{C},x)$ chooses its challenges first. It runs $\mathcal{I}$, draws $\rho$ as the challenges of successful grinding tries, queries a uniform $Z$ and runs $`\mathcal{S}_0`$. It draws the co-path digests as digests of uniform values, and queries $`\mathrm{st}_0`$ and the trees over the view. Then it draws the nonce and programs the round cells consecutively, one cell per step, failed tries included. It draws each value given its challenge part. In all it queries or programs $`q_{\mathcal{S}}`$ points.

### Meeting the hypotheses

The curve reduces (H1), (H2) and (H4) to questions about an ordinary IOP that never sees $f$. It needs two additions. A challenge $\alpha$ combines the $a$ components $f_j$ of $f$ into one, and a uniform extra point $Z_0$ masks the curve, so that $Z$ says nothing about the rows. Both $\alpha$ and $\beta$ are drawn from a set $\mathbb{S}$ that avoids the interpolation points.

1. $\Pi_1$ is a masked encoding of $Z_0$ and of $\theta$, with a full value in each row. Let $\gamma$ be the curve of degree $M$ through $Z_0$ and the points of the rows. The verifier sends $\alpha$.
2. $\Pi_2$ encodes $p=\sum_j\alpha^jf_j\circ\gamma$ in the same way. The verifier sends $\beta$.
3. The prover sends $Z=\gamma(\beta)$ and $v=f(Z)$. Each of $\Pi_1$ and $\Pi_2$ fixes a list of *candidates*, such as the codewords near it. An oracle-free IOP then shows that some pair of candidates *fits*: $\mathcal{C}$ accepts, $\gamma(\beta)=Z$, $\deg p\le M\Delta$, and $p$ matches the $\alpha$-sums of the rows' values and, at $\beta$, that of $v$.

**Proposition 3 (one curve).** Suppose that the lists can be computed efficiently and have at most $L$ and $L'$ members. Suppose that the oracle-free IOP has round error $\varepsilon_0$: it has bad sets of that density, fixed without $f$, and some pair fits whenever it accepts with no bad challenge. Suppose that its view, with the opened symbols of $\Pi_1$ and $\Pi_2$, can be simulated in polynomial time up to $\zeta_0$, and that all leaves hold $s$-bit salts. If $\alpha$ and $\beta$ are uniform in $\mathbb{S}$, this protocol meets (H1), (H2) and (H4) with

```math
\varepsilon=\max\left(\varepsilon_0,\frac{La}{|\mathbb{S}|},\frac{LL'M\Delta}{|\mathbb{S}|}\right),\qquad u=u'=L(M\Delta+1),\qquad\zeta_1=0.
```

*Proof.* Ext takes the first pair that fits. Unless $\beta$ is a root of a nonzero difference $p-\sum\alpha^jf_j\circ\gamma$ for one of the $LL'$ pairs, $p$ is the true polynomial. The rows are then true too, unless $\alpha$ cancels the errors in the first false row of one of the $L$ traces. The probes are $M\Delta+1$ points on the curve of each listed trace. They are read under the root of $\Pi_1$ for $\alpha$, and under $`\mathrm{st}_1`$ for $\beta$. For (H4), the prover asks only points of $\gamma$, and $\omega_1=Z_0$ enters $Z$ with a nonzero coefficient. ∎

In Lean, `oneCurveIop` builds (H1) and (H2) from an oracle-free IOP, which is a hypothesis and has no bad challenge in steps 1 and 2. The theorem `gate_iop_numbers` gives these constants, with $a-1$ for $a$, and `mask_bij` is the fact behind $\zeta_1=0$. The rest of (H4) is proved only for steps 1 and 2 followed by $Z$ and $v$, with no symbol opened (`Curve.h4`).

For (H3), the verifier must also be small enough to fit in the circuit that it verifies. It is simplest to get smallness and zero knowledge from two different *formats*, meaning IOPs on disjoint types over one index tree. An inner format has proofs of square-root size. An outer format, which is not succinct, proves in zero knowledge that an inner proof verifies, and only outer proofs are released. Theorem 8 carries this out.

Three variants change nothing in what follows.

- *Several formats.* A type off the index tree names its format, so each event below is as before. Then $\mathcal{C}$ names all the circuits, and nodes that only copy $o$ are contracted.
- *An index fixed in advance.* There is one circuit per format, known to all, and idx is plain data, under which no path is opened.
- *A public map carried like $f$.* The map is fixed by $\mathcal{C}$. Its rows must be true in a good trace, lie in every span, and need no probe. Its point and value join the view in (H4), or the point counts as a part of $Z$ that needs no query.

## 3. Classical queries

### Extraction

**Theorem 4 (weak simulation-extraction).** Assume slack and (H1)–(H3); $\mathcal{S}$ may use any $`\mathcal{S}_0`$. An unbounded adversary $\mathcal{A}$ queries $\mathcal{G}$, runs $\mathcal{S}$ on $N$ arbitrary and possibly false pairs $(\mathcal{C},x)$, and at any time claims a triple $(\mathcal{C},x,\pi)$, running $\mathcal{I}$ and $\mathcal{V}$ on it. Let $T$ count all the points queried or programmed. There is a polynomial-time extractor $\mathcal{E}$ that reads only these points, marked as one or the other, and their values. Except with probability

```math
\kappa(T)=T\varepsilon+T\left(\frac{T+1}{2}+u'+N(u+2)\right)\eta,
```

it unfolds every accepted claim whose $x$ holds the honest index, as soon as the claim is made, to a DAG of at most $T$ nodes. Each node either has a good trace whose flagged children are nodes, or is *simulated*: its $\xi_1$ was programmed, in a run of $\mathcal{S}$ on the same $(\mathcal{C},x)$. Outside the same event, the heads that are queried, programmed or rows of a node have no two equal digests within a type.

In the total model, $D\ge m+\lceil\log_2(T+1)\rceil+\lceil\log_2(u'+2)\rceil$ is enough slack. With a copy of a node for each input that uses it, the DAG is compliant, and its sources are in the base case of $\Phi$ or simulated.

Suppose that $N=0$, that $\pi$ also carries $`\mathrm{st}_{\ell}`$ and $\rho$, which $\mathcal{V}$ tests against the answers to its own queries, and that one flag covers all inputs. Then $\mathcal{E}$ needs only the prover's queries, at an added error of $T\eta$. This is straight-line knowledge soundness as Chiesa, Guan, Samocha and Yogev define it (Definition 3.6) and, for PCD, straight-line extraction of a rooted transcript.

*Proof.* The extractor reads $`\tau_{\ell}`$ under the last cell $`\xi_{\ell}`$, among the determined points. It takes the challenges from the queries of $\mathcal{V}$ or, for a child, from the parent's rows. It runs Ext and recurses on the children, memoizing on $`\xi_{\ell}`$. We bound six events, and show that this works if none occurs.

*Dating the cells.* A *step* is a query or the programming of a cell. Let $Q_j$ be the points of the first $j$ steps, a set that is fixed before answer $j$ is seen. A cell is *located* when it first meets $R(Q_j)$, so at most $T$ cells ever are. For the analysis, a second sampler $`\mathcal{G}^{*}`$ also queries each whole cell at that moment, and its points are $`Q_j^{*}`$.

Consider an unprogrammed round cell $\xi$, located at step $j$, under which the earlier heads, $x$, $\mu$ and an index can be read without gaps in $`\mathrm{Det}(Q_{j-1})`$. Let $\tau(\xi)$ be the transcript read there, with challenges from the located cells. If $\xi$ is of the last round, its *outside row* is the first row of $\mathrm{Ext}(\tau(\xi))$ outside $`\langle Q_{j-1}^{*}\rangle`$, if there is one. Such a row claims a value that nobody yet knows. Let $J^{+}(\xi)$ hold its point and the probes $J(\tau(\xi))$.

*Programming stays out of the way.* Let E0 be the event that a cell programmed by $\mathcal{S}$ meets $R(Q)$ or some $R'(J^{+}(\xi))$, as these sets stand just before the nonce is drawn. They hold at most $T(u+2)$ points. Each point has one type, and must guess that round's nonce or state, which is not yet drawn and is common to all grinding tries. So E0 has probability at most $NT(u+2)\eta$ in $`\mathcal{G}^{*}`$, and also in $\mathcal{G}$, which agrees with it outside E0.

Outside E0, by Lemma 1(b), no located cell is programmed later, and nothing is refused even if we insert queries to the located cells and to one $J^{+}(\xi)$. By Lemma 2 we may therefore treat these answers, in either sampler, as those of a uniform $f$ given what has been seen. We sum over the $k$-th located cell or pair, inserting queries for it alone. A programmed digest is fresh at its step.

*The other events.* Each is given with its probability for one pair or one cell.

- E1: two located heads of one type have equal digests. This has probability $\eta$, at the later one.
- E2: a slot guesses a digest. It holds $h(w)$ for a head $w$ of its type that is undetermined before the step that locates the later of the two cells. This has probability $\eta$, in $\mathcal{G}$.
- E3: $\xi$ misses $R'(J(\tau(\xi)))$ and its challenge is bad. This has probability $\varepsilon$, by Lemma 1(b) and (H1).
- E4: the outside row is true. This has probability $\eta$.
- E5: probes land on the cell that judges them. A head $w$ is located, and $h(w)$ is the slot of (H2) in a cell that meets $R'(J')$, where $J'$ is read under $w$ as $\tau$ is. This has probability $u'\eta$.

Two cells either have equal types (E1), or the higher has at most one slot for the lower (E2), so these two events cost $\binom{T}{2}\eta$ together. The other three cost $T(\varepsilon+\eta+u'\eta)$, and with E0 the sum is $\kappa(T)$.

*Unfolding.* Assume that no event occurs. If a located $w$ fills a slot of $\xi'$, then $w$ was determined before $\xi'$ was located (E2). So reading is unique (E1) and never changes.

Call $(x,\pi)$ *$`j`$-settled* if $\mathcal{V}^f$ accepts it with all its queries in $`\langle Q_j^{*}\rangle`$, as holds for an accepted claim. Its cells are then located, by Lemma 1(b), and so are those of $\mathcal{I}$. If $\xi_1$ is programmed, the simulated statement is the one under it. If not, then no $\xi_r$ is programmed, since its predecessor would be (E1). The $\tau(\xi_r)$ are then prefixes of one transcript, which $\mathcal{E}$ reads and which agrees with $\pi$ where it is opened. No challenge is bad (E3, E5), so Ext gives a good trace. Let $`\xi_{\ell}`$ be located at step $j'+1$. The trace has no outside row (E4), so its rows lie in $`\langle Q_{j'}^{*}\rangle`$ and the children are $j'$-settled. The step number thus falls along every edge.

All rows of nodes on the cube are located too, so the last clause holds outside E1. For extraction from the prover's queries alone, add one event: for some claim, the head of the cell $`\xi_{\ell}`$ that $\mathcal{V}$ queries is undetermined when the prover stops, and its digest is the $`\mathrm{st}_{\ell}`$ that $\pi$ carries. This has probability $\eta$ for each claim. Otherwise that head is determined, and by E2 so is everything under it. ∎

The proof never uses the distribution of $`\mathcal{S}_0`$, which is why the simulated statements may be false. The theorem is *weak* in that it binds statements and not the bytes of proofs. Its constant $\frac{1}{2}$ is tight for $N\ge 1$ if part of $x$ is only hashed: find two statements that collide, have one simulated, and claim the other.

The extractor's time is polynomial but not small. Let $T'$ count the points off the cube. By Lemma 1(b), only the at most $T'$ common zeros in the locator enter a relation among the queries, and the method of Lemma 1(c) lists the determined points in $T^{\prime 3}\cdot\mathrm{poly}(m,\Delta)$ field operations. One merge of the prototype has $T'=2^{22.45}$, which [makes](../../code/recursion/low-degree-oracle-pcd/costs/scales.out) $T^{\prime 3}$ alone $2^{67}$. The list is needed only where the cube points that were asked leave a gap in the reading, and the prototype's extractor (Appendix B) does without it.

Lean proves the bound $\kappa(T)$ for the unfolding, the size of the DAG and the last clause as `Game.cell_pcd_extraction_full`, for any locator with the properties of Lemma 1(a, b). It allows several formats, rounds without a challenge, grinding and an index fixed in advance. The probability is over the sampler $\mathcal{G}$, which at $N=0$ is a uniform $f$, and the adversary itself supplies the slots, messages and challenges of the cells that $\mathcal{S}$ programs. So the clause on simulated nodes says that the claim's statement and index are those hashed under $\xi_1$. The theorem `PCDBlocks.strict` adds extraction from the prover's queries, for one claim.

(H1)–(H3) are hypotheses there, and the verifier must open $x$, $Z$ and $v$. The hypotheses hold together for the protocol of Proposition 3 at the prototype's oracle, with one level of children and a verifier that reads every committed word. There the bound is $2^{-25}$ at $T=2^{80}$ and $N=2^{40}$ (`CurveInstance.extraction`). For any IOP with the $\varepsilon$, $\eta$, $u$ and $u'$ of the prototype's mergeable or final proofs, over two or four children, and for $N\le 2^{40}$, it is at most $\frac{1}{2}$ up to $T=2^{126.7}$ (`CurveInstance.page_level`). One format whose probes are fixed only by their own round loses the game with probability 1, and so does one with a constant nonce (`aim_wins`, `fix_wins`). Compliance with $\Phi$ and running time are not modeled, so for the parts of a trace that do not depend on $f$ the Lean statement is soundness and not knowledge.

### Zero knowledge

**Theorem 5 (zero knowledge).** Assume slack and (H4). Let $\mathcal{A}$ make $t$ queries and $N$ requests $(\mathcal{C},x,\theta)$, where $\theta$ may hold any proofs. Each request first tests by queries that $\theta$ is good for $x$, and is ignored if it is not. It then runs $\mathcal{P}$ in one world and $\mathcal{S}$ in the other. Let $`T^{*}`$ bound the queries and programmings in any hybrid, including those of the tests and of provers whose proofs are not released. The distance between the two worlds is at most $`N(\zeta+T^{*}(\eta+\eta^{*}))`$.

*Proof.* Switch the requests from first to last, so that no programming follows the one being switched. In a middle world, this request draws $\rho$, runs the IOP prover, draws uniform values for Hid, queries the other tree points and programs the round cells. The rest of the game runs, and Hid is programmed last of all. By Lemma 2 a run without a refusal has the real probability of $(\omega,f)$. It also is the real run, since every value drawn equals that of $f$.

Refusals are rare. The round cells meet $R(Q)$ with probability at most $`T^{*}\eta`$. A point of the final $R(Q)$ has the type of at most one hidden point, which holds a fresh digest, or has entropy $s$, given all that fixes $Q$. This adds $`T^{*}\eta^{*}`$.

Now drop the programming of Hid, swap the view for $`\mathcal{S}_0`$, delete the prover's queries other than $Z$ (which only removes refusals), and make $Z$ uniform. This costs $\zeta$, and what remains is $\mathcal{S}$. Both games contain the runs without a refusal, so refusal is paid for once. ∎

Lean proves this bound as `zk_statement`, whose simulator is given the statement of each request and never its trace. It covers a single format with places fixed by $\rho$, and charges a prover that grinds its cap on every proof. Of the oracle it uses only that the cube points are independent. (H4) is a hypothesis, and the time of $`\mathcal{S}_0`$ is not modeled, so the Lean statement says nothing where $x$ determines $\theta$. The masked curve meets the hypothesis at the prototype's oracle, where the bound is $`T^{*}/2^{215}`$ for $N\le 2^{40}$ (`Curve.page_level`). A prover that shows its secret, or leaves a hidden leaf unsalted, is told apart (`leak_far`, `bare_far`).

### Taking the proofs out of a game

The designer of a ledger would like to forget the proof system, and reason as though honest proofs revealed nothing and the adversary's came with their witnesses. Theorems 4 and 5 together allow this, for games that use the oracle only on App.

In the real game $\mathsf{G}$, a challenger Ch queries $H$ on App and makes honest nodes. At such a node $\Phi^H$ holds, the children are honest or accepted, and the randomness is fresh and then erased. The calls of $\Phi$ are in App for every witness. Ch may *release* any node's proof once, at any time, and releases $N$ in all. It verifies $`N_{\mathcal{V}}`$ inputs from $\mathcal{A}$, and reads no other proof bytes.

The *bare game* $`\mathsf{G}_0`$ has a random function $H$ on App, and no $f$. A release registers and shows $o$, and the adversary names new bytes of the right length to stand for the proof. Verification repeats its old verdict on any pair $(o,\text{bytes})$ that it has seen, and accepts released pairs. Otherwise it demands a compliant DAG whose sources are in the base case or registered, and tests the DAG's rows on $H$, up to the first false one.

**Theorem 6 (bare game).** Assume slack and (H1)–(H4). For every $t$-query $\mathcal{A}$ there is a $\mathcal{B}$ that makes $`t_H\le t+N+N_{\mathcal{V}}`$ queries to $H$, with

```math
|\Pr[\mathsf{G}(\mathcal{A})]-\Pr[\mathsf{G}_0(\mathcal{B})]|\le N(\zeta+T^{*}(\eta+\eta^{*}))+\kappa(T),
```

where $`T\le t+Nq_{\mathcal{S}}+N_{\mathcal{V}}q_{\mathcal{V}}+q_{\mathcal{I}}`$.

*Proof.* Compute each honest proof only when it is first needed, and simulate the releases in order, by the step of Theorem 5. A simulated node needs no child, so the queries of its unreleased descendants move to their next use (Lemma 2). A child released after its parent is switched in its turn.

Next insert queries to all of App at time 0. Lemma 1(b) already conditions on them, so Theorem 4 holds with Det taken modulo App, and outside its events nothing is refused. By Lemma 1(b) again, a linear relation among $Q_j$, App and one more cube point has coefficient 0 at each $w\in\mathrm{App}\setminus R(Q_j)$. So $\mathcal{B}$ can run $\mathcal{G}$, $\mathcal{S}$ and $\mathcal{E}$ from $H$ on $R(Q_j)$ alone, which costs one point for each query of $\mathcal{A}$ and each $Z$. It hands in the DAG when $\mathcal{V}$ accepts. Outside E0 the simulated bytes are new, since $\mathcal{V}$ queries $\xi_1$ even when it rejects. ∎

Of this proof, Lean has the scheme modulo App (`PCDBlocks.modApp`), the step on linear relations (`Locator.relation`) and the emulation from $H$ on $R(Q_j)$ (`LRun.emulate`), but not the theorem.

If the bare game rests on a computational assumption, the time of $\mathcal{B}$ matters too. Its main work is to keep its answers off the cube consistent with one polynomial, and that takes at most about cubic time.

**Lemma 7 (time of $\mathcal{B}$).** Assume slack, with $d\ge 3$ or in the total model. Let $`T'\le t+N+N_{\mathcal{V}}`$ bound the points asked off the cube, and let $\mathbb{L}$ be a finite field containing $\mathbb{K}$. Theorem 6 holds with $T'(\Delta+2m^2+m)/|\mathbb{L}|$ added to the gap, for a $\mathcal{B}$ that spends $O(T^{\prime 3}+(m\Delta+a)T^{\prime 2})$ operations in $\mathbb{L}$ and one table access per cube point. This is beside the runs of $\mathcal{A},\mathcal{I},\mathcal{S},\mathcal{V}$ and at most $T$ readings and runs of Ext. DAGs are handed in by reference to stored nodes.

*Proof.* The letters $b,c,g,p,r,S,\beta,\kappa_i,\lambda_i,\phi$ are local. Let $V_0\subseteq V$ be the polynomials that vanish on $C$. $\mathcal{B}$ keeps a *log* of cube points with their values. A cube point that is asked enters it with a uniform value, or on App with a query to $H$, and programming a logged point is refused. $\mathcal{B}$ also keeps some *free* points $z_1,\ldots,z_r$ off the cube, with their answers $y_i$. If $e_z$ is independent of the $`e_{z_i}`$ on $V_0$, then $z$ becomes free and gets a uniform answer. Otherwise one functional $`\beta=e_z-\sum c_ie_{z_i}`$ kills $V_0$, so $`\beta=\sum_{w\in C}\beta_we_w`$ with $`\beta_w=\beta(\mathrm{eq}_w)`$. Then $\mathcal{B}$ logs the support of $\beta$ and answers $\sum c_iy_i+\sum\beta_wH(w)$.

*The distribution is right.* If $q$, as in the definition of $R$, vanishes on $Q\setminus C$ and $q(w)=1$, then $`\beta_w=\beta(q\,\mathrm{eq}_w)=0`$. So all supports lie among the at most $T'$ common zeros of Lemma 1(a), the log lies in $R(Q_j)$, and $t_H$ keeps its bound. The $\beta$ so far span the relations on $V_0$ among the points off the cube, so a cube point outside App is logged if the log, App and these points determine it. Hence this is $\mathcal{G}$ with App asked at time 0 and each support asked just before its $z$.

Outside E0 nothing is refused. Outside E1 and E2, reading under a located cell gives the same in the log as in Det, since a located head that fills its slot is determined. So outside the events of Theorem 4, each run is that of the proof above, with the same probability (Lemma 2). Readings never change there, so one memo on $`\xi_{\ell}`$ serves all claims. $\mathcal{B}$ halts at a cycle or past $T$ nodes.

*Testing dependence.* The space $V_0$ is huge, so we test on $T'$ random members $`g_1,\ldots,g_{T'}`$ that are quick to evaluate, with independent uniform parameters in $\mathbb{L}$. In the individual model $g=\prod_i(\lambda_i+\kappa_i)-\prod_i\lambda_i$, where $\lambda_i(X_i)$ is affine and $\kappa_i(X_i)$ is a multiple of $X_i^2-X_i$ of degree at most $d$. In the total model $`g=\sum_ib_i(X_i^2-X_i)\cdot\sum_{|e|\le D-2}\prod_i(b'_iX_i)^{e_i}`$. A value $g(z)$ takes $O(m\Delta)$ operations.

As a polynomial in the parameters, $g$ has degree at most $\Delta$, and its coefficients span $V_0$, because division by the $X_i^2-X_i$ raises no degree. So for functionals $\phi_1,\ldots,\phi_r$ that are independent on $V_0$, $`\det(\phi_i(g_k))_{i,k\le r}`$ is a nonzero polynomial of degree at most $T'\Delta$. In an exact run the free points do not depend on the $g_k$. Except with probability $T'\Delta/|\mathbb{L}|$, their columns $`(g_k(z))_k`$ are therefore independent. Online elimination, at $O(T^{\prime 2})$ per point, then returns every true verdict and the unique $c_i$.

*Finding supports.* Let $S$ be the union of the earlier supports, so that $|S|\le T'$. A stored table of $`\mathrm{eq}_w(z)`$ for $w\in S$ gives all the $\beta_w$ on $S$ in $O(T^{\prime 2})$ operations. Put $`\beta'=\beta-\sum_{w\in S}\beta_we_w`$, and draw one uniform $b''\in\mathbb{L}^m$ at the start. For a prefix $`p\in\{0,1\}^i`$, the value of $\beta'$ on $`\mathrm{eq}_p(X_1,\ldots,X_i)\prod_{k>i}(1-X_k+b''_kX_k)`$ is $`\sum_w\beta'_w\prod_{k>i}(b''_k)^{w_k}`$, summed over the $w$ that extend $p$. This is a polynomial of degree at most $m$ in $b''$, nonzero exactly when some point of the support of $\beta'$ extends $p$.

So we descend from the empty prefix, and a full prefix returns $\beta_w$. With the products over $k>i$ stored for each point and $`\mathrm{eq}_p`$ carried along, a test takes $O(T')$ operations. An exact run has one test per step and at most $2m$ for each new point, $(2m+1)T'$ in all. They are on functionals that do not depend on $b''$, so each errs with probability at most $m/|\mathbb{L}|$. $\mathcal{B}$ halts past $(2m+1)T'$ tests or at a $c_i\notin\mathbb{K}$, which no exact run meets. ∎

For the prototype, with $\mathbb{L}=\mathrm{GF}(2^{256})$ and $T'\le 2^{42}$, the added term is below $2^{-192}$.

### A construction over large fields

The four hypotheses can be met together whenever the field is large. For $d\ge 3$ the conditions on $\mathbb{K}$ and $m$ are those of Theorem 8.1 of Chen, Chiesa and Spooner. Here and in Appendix A, sizes are functions of a security parameter $\lambda$.

**Theorem 8 (existence).** Take the individual model with $a=1$. Let $|\mathbb{K}|$ be superpolynomial, let $m$ and $d$ be polynomial, and let $m\ge 2\log_2|\mathbb{K}|$, counting the variables of one copy if $d\le 2$. Put $\sigma=\lfloor\frac{1}{3}\log_2|\mathbb{K}|\rfloor$. The following hold for all large $\lambda$, with $\eta\le 2^{1-\sigma}$.

- (a) Let $\Phi$ have polynomial size and arity, and call $f$ anywhere. There are two formats that verify each other and meet (H1)–(H3), with $\varepsilon$ negligible and $u=u'$ polynomial. The released format meets (H4) with $\zeta=0$ and $s=\sigma$. Its proofs, and the time to verify them, are bounded by $\mathrm{poly}(\lambda)\cdot(\sqrt{|\Phi|}+|o|)$.
- (b) There is a perfectly complete argument, with an indexer, for circuits $\mathcal{D}$ that call $f$ anywhere, with fewer than $2^{\sigma}$ gates and input entries. Proofs have size $\mathrm{poly}(\lambda)$, and verifying takes time $\mathrm{poly}(\lambda)\cdot(1+|x|)$, for fixed polynomials. Against a prover that makes $t$ queries, an extractor that sees only those queries and their answers fails with probability at most $\kappa(T)+T\eta$ at $N=0$, and runs in time polynomial in $T=t+\mathrm{poly}(\lambda)\cdot(|\mathcal{D}|+|x|)$. Proofs can be simulated from $(\mathcal{D},x)$, within distance $`2NT^{*}\eta`$ for $N$ proofs.

Appendix A has the proof. With Theorems 4 and 5, part (a) is zero-knowledge PCD at any depth, with errors that are negligible for polynomially many queries. The definition of Chen, Chiesa and Spooner (Section 3.3) allows proofs of size $\mathrm{poly}(\lambda,|\Phi|)$.

Part (b) is a SNARK in their sense (Section 3.2), without the collision-resistant hash, for provers that run in strict polynomial time. Their definitions also admit provers of expected polynomial time. Cutting such a prover off at $c$ times its mean time adds $1/c$ to the error. Without the cut, we do not show that our extractor's mean time is polynomial, since it grows faster than linearly in the queries. Their simulator gets the adversary's queries so far, and answers the later ones. Ours does so by running $\mathcal{G}$ from those queries, in polynomial time by the test in Lemma 1(c). It cannot make the queries with which Theorem 5 tests the witness. But their adversary is honest, so the test always passes, and Lemma 2 deletes those queries.

Theorem 8 is asymptotic, and the bits of security on this page do not refer to it. At $|\mathbb{K}|=2^{128}$ it [has](../../code/recursion/low-degree-oracle-pcd/costs/scales.out) $\sigma=42$ and $\eta\le 2^{-41}$, and the appendix's bound on $\varepsilon$ is no better than $2^{-11.6}$. That bound reaches $2^{-128}$ only from $\sigma=431$ on, which takes a field of 1,293 bits.

### A sketch for a ledger

Let $o$ name a list of self-contained facts about payments. Besides merging proofs, Tachyon lets strangers *cut* payments out of one, *lift* it to a newer ledger state, and *rerandomize* it into an unlinkable copy. All four become cases of $\Phi$, which anyone can apply in any order and at any depth, with nothing kept on chain per merge. In $`\mathsf{G}_0`$ an accepted $o$ unfolds to payments that come with witnesses, or to messages that honest parties released. We sketch three consequences.

- *Supply integrity* (no value is created). Suppose that creating value with valid witnesses takes a collision or a preimage of 0. Put all parties in $\mathcal{A}$. The gates in App are located, so their pairs join the count of E1, and the error is $`\kappa(T^{*})+T^{*}\eta`$ at $N=0$. This also pays for the honest provers' queries, which costs about $2^{-64}$ for $2^{40}$ of the prototype's proofs.
- *Spend authority* (only approved spends pass). Suppose that a spend is approved by knowledge of a preimage, with the message in $o$, and that there are $N_k$ keys of $\sigma$ bits. A query or a first false row is one guess. So the error is $`2(t_H+N_{\mathcal{V}})N_k\eta`$, plus collisions and the gap of Theorem 6.
- *Privacy.* Up to that gap, a proof shows only $o$ and any clear word that names its format, even to those who hold its children. The tree of merges and cuts is hidden if the distribution of $o$ depends on the list alone. Lemma 19, in Section 5, names lists in such a way, using a hash chain and a salted challenge.

For an ideal $f$ with the prototype's parameters and $N=2^{40}$, these bounds and Lemma 19 [give](../../code/recursion/low-degree-oracle-pcd/costs/classical_bits.out) 127.3 bits for supply integrity, 127.1 for spend authority, and 126.7 for privacy at gap $\frac{1}{2}$. Theorem 5 alone gives distance $`T^{*}/2^{215}`$. The figures suppose a ledger built only from oracle calls, which delivers notes (coins) over ideal private channels. They also suppose a *full validator*, whose rules for blocks exclude double spends and overpayment, since the proof alone does not.

If $\Phi$ checks a standard signature instead, the cubic time of $\mathcal{B}$ counts against the signature's security. A budget of $2^{128}$ covers only $2^{39}$ to $2^{42}$ points off the cube, as the constant in front of $T^{\prime 3}$ goes from $2^{11}$ to $2^{2}$. That is roughly what $2^{40}$ proofs and verifications use, or $2^{17}$ to $2^{20}$ merges by the adversary. A real ledger would also deliver notes with a KEM. We leave open whether one that is opaque to $\Phi$ and has its own keys can avoid the cubic cost, by being removed from the game first, outside the model.

**Remark 9 (the prover's randomness; a sketch).** Hiding ends if the prover's randomness is known or reused. One mask $Z_0$ under two values of $\beta$ can be canceled, which reveals a linear combination of the rows' points. Seeded randomness can be hashed on App from fresh uniform $s'$-bit words that are never exposed, at a cost of $`NT^{*}/2^{s'}`$ for guessing them. With the prototype's 512 bits no figure moves. It can instead be hashed from the whole input and an unrevealed $\sigma$-bit key that no gate reads, by a prover that is deterministic down to its last nonce. That costs $`T^{*}(N_k+T^{*})\eta`$, for guessing a key or colliding two inputs, and a repeated input then repeats the proof. Against superposition queries, Lemma 24 of [the quantum companion](../quantum-proofs/quantum-query-pcd.md) covers the first method, and the second is open problem (d) in its Section 6.

## 4. Superposition queries

A quantum adversary may query $f$ in superposition. Then there is no list of queries for the extractor to read, and no moment at which a point is located, so the proofs of Section 3 do not apply. [The quantum companion](../quantum-proofs/quantum-query-pcd.md) supplies new ones. Here we give its idea and its figures. The exact statements are on that page, which holds results 10 to 17 and 20 to 26, and calls our rows *oracle constraints*.

The usual tool is the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps a random function in superposition and records what the adversary has learned in a small *database*. It relies on the function's values being independent, and those of a polynomial are not. A quantum form of the locator (Lemma 10) gets around this. It gives each cube point a coordinate in the Fourier basis, and marks a few of these points as *tied* to the earlier queries off the cube. A new query off the cube may move their coordinates, but moves at most $\iota$ of the others. In the individual model with $d\ge 4$, we have $\iota=1$. In the total model $\iota=2$, provided that $D\ge m+2\delta+\delta'$ and that the queries and probes number well below $2^{\delta}$.

So the database stays small. The extractor simulates the oracle outside App and reads the database, as [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) do for a plain random oracle. Collisions, the event E5 and cycles among the nodes become properties of the database. Whether a given transcript draws a bad challenge depends only on $f$, so a test for this commutes with every query. That lets us bound how much each query helps the adversary, without asking when it learned anything.

With these degrees, and with requests to honest parties kept classical, the companion obtains the following.

- **Emulation (Corollary 11).** An emulator that keeps state simulates $f$ exactly from $H$, with one query for each cube point and $2\iota$ for each other point. It runs in polynomial time for $d\ge 4$, and in the total model if $\delta$ is doubled (Lemmas 25 and 26).
- **Extraction (Theorems 13 and 14).** Assume (H1)–(H3), and that the calls of $\Phi$ are in App for every witness. Then accepted claims under the honest index unfold to a DAG whose nodes are simulated or satisfy $\Phi$. For a large number $t$ of single queries and no simulated proofs, the error is of order $t^2\varepsilon+t^3\eta$, the familiar terms for quantum search and quantum collision finding. Theorem 14 needs a higher degree, and in return charges less for classical queries, such as those of honest provers.
- **Zero knowledge (Theorem 16).** Under (H4), Theorem 5 holds with a bound in $`\sqrt{\eta^{*}}`$ rather than $`\eta^{*}`$. The bound also grows with the sum of $\ell$ and the height of the tallest tree that meets Hid.
- **The bare game (Corollary 17).** A form of Theorem 6 holds if Ch uses only whether a DAG is valid, refuses a claim without one, and ends the game at a false one. The adversary $\mathcal{B}$ is now quantum, and $N$ counts all the nodes that may be released.

The prototype's degree of 2,048 is enough for all this. Theorem 14 needs 1,594 at $\delta=87$, and its running time needs 1,768. [We compute](../../code/quantum-proofs/quantum-query-pcd/bounds.py) the following bits of extraction from that theorem, with no honest proofs. The second row is for a profile at which we have no prototype. It keeps the prototype's $m$, $u$ and counts of queries, which wider slots and a smaller error would raise. The last column takes $\mathbb{K}=\mathrm{GF}(2^{128})$. Over that field the rounds of our curves have errors $2^{-110}$ and $2^{-112}$ before grinding (Theorem 27), so $2^{-256}$ [would take](../../code/recursion/low-degree-oracle-pcd/costs/scales.out) more than 140 bits of grinding. At P2 the curves therefore need a 256-bit field, over which the last entry is 117.2.

| Profile | Queries on the cube | Queries anywhere in $\mathbb{K}^m$ | All bit planes as one query |
| --- | --- | --- | --- |
| P1: $\varepsilon=2^{-128}$, $\sigma=256$ | 63.0 | 61.9 | 58.4 |
| P2: $\varepsilon=2^{-256}$, $\sigma=384$ | 125.8 | 124.8 | 118.2 |

The first row stays the same beside $2^{46}$ of the prototype's proofs, where zero knowledge has 103 bits against queries on the cube. But honest proofs raise the level from which the bounds start. Let each of the $2^{46}$ be verified once, and let honest parties make their queries in parallel where they can. After a single query on the cube, the bound for extraction already stands at $2^{-40}$, with the provers counted as part of the adversary. The bound for zero knowledge stands at $2^{-38}$, and that for the bare game at $2^{-25}$.

**Remark 18 (a finer count; a sketch).** Much of this loss can be avoided if the simulated oracle also reads a log of the classical queries. For $t$ superposition queries on the cube among $n$ queries in all, a term $n^3\eta$ then becomes $(t+1)n^2\eta$. The three starting values fall to $2^{-58}$, $2^{-96}$ and $2^{-57}$, by Theorems 20 and 21 and Corollary 22, whose proofs the companion sketches.

## 5. A prototype and its price

What does recursion cost if the circuit computes no hash? [Our prototype](../../code/recursion/low-degree-oracle-pcd) has one recursive step, which verifies two proofs of that same step. A payment, a merge, a cut, a lift and a rerandomization all use it, and hidden flags choose among them.

For $f$ we take TurboSHAKE128, the twelve-round Keccak of [Bertoni et al.](https://eprint.iacr.org/2023/342), on a single block. Read each XOR as an addition and each AND as a multiplication, and its gates compute a polynomial that can be evaluated over $\mathbb{K}=\mathrm{GF}(2^{128})$. Each round has one nonlinear layer, of degree 2. We stop just before the last of these, which anyone can undo on the hash's output, so $D=2^{11}$. There are $m=1{,}312$ input bits, and 1,024 output bits are packed into $a=8$ field elements. (As a function on bits, where $x^2=x$, Keccak has a lower degree, which [Boura, Canteaut and De Cannière](https://eprint.iacr.org/2010/589) bound.)

### Two stages of curves

The circuit has 2,800 gate rows, of which each child's verifier takes 1,325, and two accumulator rows. With the single curve of Proposition 3, the prover would commit to a polynomial of degree $`2{,}802\,D`$, or about 5.7 million. The prototype instead reduces the claims in two stages. It splits the gate rows into 25 groups of 112, and draws a curve over the small field $\mathrm{GF}(2^8)$ through each group. One committed polynomial, a random combination of $f$ along all 25 curves, reduces each group to a single point. A second follows the curve through those 25 points, both children's accumulators and a mask. Together the two have about 280,000 coefficients.

A child's verifier must also evaluate a polynomial that encodes the circuit's wiring. We treat this as a public map of degree at most 48 (51 in the wider step below), and carry it like $f$. Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), likewise carries a claim on the circuit's polynomial from proof to proof and checks it once at the end, with a technique from [Sonic](https://eprint.iacr.org/2019/099). Everything is committed in Reed–Solomon codes, which we analyze within the Johnson bound, where the list of codewords near any string is provably short. Appendix B gives the whole protocol.

**Assumption (the prototype's fit).** With true randomness, the prototype meets (H1)–(H4) with $\varepsilon=2^{-128}$, $b=1$, $`u<2^{23}`$ and $\zeta=0$.

Theorems 27 and 28 prove (H1), (H2) and (H4) for the protocol, given an index with five stated properties. What remains assumed is that the code runs this protocol, that its index has those properties, and that its circuit meets (H3). For two children, a program checks the five properties, and the part of (H3) that wires in the children's verifiers (Appendix B).

Our figures use [these counts](../../code/recursion/low-degree-oracle-pcd/costs/queries.out), from [a script](../../code/recursion/low-degree-oracle-pcd/costs/queries.py) that adds the hash calls of a run, the mean grinding and the points along the curves. There are $\ell=139$ rounds, of which 26 have challenges, and $u=u'=2^{22.8}$ and $s=1{,}024$. The tallest tree that meets Hid has height 10. These counts are for a mergeable proof. A final proof has 110 rounds and height 20, so the sum of the two, which Theorem 16 uses, is smaller. On average a mergeable proof takes $2^{23.5}$ queries, of which $2^{22.45}$ are along the curves and $2^{20.9}$ are for grinding. Simulating it takes $2^{21.1}$, and a final proof takes $2^{24.9}$. The code does not cap its tries, but from $2^{30}$ proofs on, the cap of Section 2 is within 0.1% of the mean.

### Naming a list

A proof vouches for a list of *items*, digests that each stand for a fact about a payment, and its short message $o$ has to name that list. To hide how the list was put together, honest parties sort it and remove repeats. Its *name* is then the end of its hash chain. The circuit need neither sort nor hash its output list. It takes the name on trust, and adds a fingerprint that ignores order.

Say that the input lists are $`(\mathsf{s}_2,\mathsf{s}_3)`$ and $`(\mathsf{s}_1)`$, and that the step cuts $`\mathsf{s}_3`$. The prover announces the name of $`(\mathsf{s}_1,\mathsf{s}_2)`$. The circuit hashes this name with the input names and its choices to get a point $\mathsf{c}$, and puts $`(\mathsf{c}+\mathsf{s}_2)(\mathsf{c}+\mathsf{s}_1)`$ in the message. Whoever uses the proof next, a parent or a validator, must supply a list with that name and that product. Both the name and the choices were fixed before $\mathsf{c}$, so a list of other items passes only by luck.

**Lemma 19 (naming lists).** Read items and digests in $\mathrm{GF}(2^{\sigma})$, and put $`F_l(X)=\prod_{\mathsf{s}\in l}(X+\mathsf{s})`$. Apart from a digest of the ledger's state, a message is a triple $(\mathsf{n},\mathsf{c},\mathsf{p})$. A list $l$ of at most $\bar{l}$ items is *valid* for it if $\mathsf{n}$ is the end of its hash chain from 0 and $\mathsf{p}=F_l(\mathsf{c})$. Let a node open valid lists for its two inputs, and select by bits a multiset $l'$ of at most $\bar{l}$ of their items and its own. Let it set $`\mathsf{p}=F_{l'}(\mathsf{c})`$, where $\mathsf{c}$ is the hash of $\mathsf{n}$ and of a digest of the input names, its own items, the bits and, last, a salt.

Suppose that $t'$ points of App are queried or located. Then every list found valid for a node equals its $l'$ as a multiset, except with probability $t'(t'+\bar{l}+1)\eta$. In $`\mathsf{G}_0`$, a fresh salt of at least $\sigma$ bits makes $\mathsf{c}$ uniform, up to distance $2Nt'\eta$.

*Proof.* Order the points by when they are queried or located, breaking ties at will, so that each value is uniform given the earlier ones. Each earlier point offers a new digest at most two targets, among its own digest and its slots of the new point's type. Two more targets are 0 and the new point's own slot. If no target is hit, both $l$ and $l'$ can be read under the query that draws $\mathsf{c}$, from earlier points. If they differ, $\mathsf{c}$ must be one of the at most $\bar{l}$ roots of $`F_l-F_{l'}`$. Summing over the $t'$ points gives the first bound. For the second, to test $\mathsf{c}$ one must guess the salt or the digest over it. ∎

Lean proves the first bound for a plain random function and queried points, as `name_binding`.

In the bound on supply integrity, the first error takes the place of the term $`\binom{T^{*}}{2}\eta`$, since no pair of points is charged more than $2\eta$. Section 4 of [the quantum companion](../quantum-proofs/quantum-query-pcd.md) extends both that bound and the binding of lists to superposition queries, provided that the lemma's hash inputs are the only points of App with slots, and that each has at most two.

A step of the prototype may also *use up* items, as a payment of an old note uses up an item saying that it was not spent in earlier periods. It then multiplies $\mathsf{p}$ by the factors of those items before comparing it with $`F_{l'}(\mathsf{c})`$.

### Times and sizes

[A benchmark](../../code/recursion/low-degree-oracle-pcd/node/bench.cpp) runs each step on one core of an Intel Xeon 8375C at 2.9 GHz, with the AVX-512 and GFNI instructions, and [records](../../code/recursion/low-degree-oracle-pcd/node/bench_times.out) the times below. Figures are medians of five runs and count the time the prover spends checking its own proof.

| Step | Seconds |
| --- | --- |
| Merge | 2.9 |
| Merge, with each child's share of the first polynomial cached beforehand (0.8 s and 80 MB each) | 1.2 |
| Cut | 2.0 |
| Payment of recent notes, with a hash-based signature | 2.1 |
| The same with two signers out of three, in two steps | 4.9 |
| Final proof | 3.6 |

The two polynomials take 86% of a merge. The prover has saved itself a few thousand hash circuits, but must evaluate $f$ at millions of points along the curves. With AVX2 and carry-less multiplication alone, a merge takes 19 seconds. Verifying a proof takes 3.6 ms.

A step's inputs can hold 512 items, and a payment makes two, one for its values and one for its signature. So a final proof of 110 kB covers at most 256 payments.

A wider step verifies four proofs of itself in 5.7 seconds, or 5.9 with full lists, and so does the work of three merges. It joins a payment's two items into one and holds 1,024 items, so its final proof of 111 kB covers 1,024 payments. Given only two proofs, it puts each on two sides, and takes 3.2 seconds, or 3.9 with full lists. Proposition 29 extends Theorems 27 and 28 to it.

The next table sets both beside the 81 kB variant of [the recursive design](../systems/recursive-design.md), which computes its hashes in the circuit and assumes extraction. [Its times](../../code/systems/build-timings/seeded.out) are for one core of a Xeon 8488C. A full block has 910 payments.

| | Two children | Four children | Recursive design, 81 kB variant |
| --- | --- | --- | --- |
| Merging two proofs | 2.9 s | 3.2–3.9 s | 0.7 s |
| Merging a full block | about 2,600 s | about 1,700 s | 22 s |
| Mergeable proof | 170 kB | 171 kB | 81 kB |
| Final proofs for a full block | four of 110 kB | one of 111 kB | one of 60 kB |

We [work out](../../code/recursion/low-degree-oracle-pcd/costs/prices.py) [our times for a block](../../code/recursion/low-degree-oracle-pcd/costs/prices.out) from those of single steps. Much of the recursive design's advantage at block scale comes from [steps with many children](../systems/recursive-design-specification.md). [Without such steps](tower-recursive-module.md), hash circuits take 966 steps for the block, or about 300 seconds.

Wallets pay too. The times above are for notes of the current *epoch*, a period of 3.6 days. An older note needs a proof that it was not spent in any epoch since. A payment of two notes that are up to ten epochs old takes three steps, or 6.2 seconds. Each further ten epochs of a note take a step of 2.1 seconds, which makes 22 seconds for each note and year of age. A wallet that is restored from its seed must do that work again.

The signing device must hash with $f$ as well. One signature takes about [177,000 queries](../../code/recursion/low-degree-oracle-pcd/costs/queries.out), and the device would compute it twice as a precaution against faults. On an emulated Cortex-M4, twelve-round Keccak [hashes 64 bytes](../../code/shared/device-kit/calls.out) in 5,140 cycles. At that rate and 64 MHz, we estimate 28 seconds. [A similar signer on BLAKE3](../signing/stateless-hash-signer.md), also computing twice, [takes 3.5](../../code/signing/stateless-hash-signer/device.out).

### What the price buys

We want [anyone to be able to merge proofs](../../goals.md#r26), cut them and rerandomize them, and we want all the proofs for one list and ledger state to look alike. If each operation proves that its inputs verify, this forces unbounded depth, by Theorem 1 and Corollary 2(a) of [the page on bounded depth](bounded-depth-merging.md), in the model given there. At unbounded depth, our designs that compute their challenges in a circuit assume extraction. With an ideal $f$, the protocol here has a bound at any depth, even beside simulated proofs. [Deriving the challenges from a public log](merging-cutting-proofs.md) is a much faster way to avoid that assumption. But its bound caps the size and height of the tree, and the log stays on chain and shows which payments were merged with which.

Section 3 put figures on a ledger that approves spends by a preimage. We can do the same with the prototype's signatures. Again we must suppose a full validator, since the prototype implements only some of the rules for blocks, and does not check issuance.

Assume that with the prototype's payments and fresh randomness, the games of [our ledger from hashes, signatures and proofs](../systems/hash-signature-ledger.md) fit Sections 3 and 4. Assume also that forging a signature takes a query to a hidden set of points in App, which holds any given point with probability at most $2^{-127}$. For an ideal $f$ and $2^{40}$ proofs, [we then compute](../../code/recursion/low-degree-oracle-pcd/costs/ledger_bits.py) [these bits](../../code/recursion/low-degree-oracle-pcd/costs/ledger_bits.out).

| | Classical | Quantum |
| --- | --- | --- |
| Supply integrity | 127.3 | 61.9 |
| Spend authority, by hash-based signature | 126.3 | 61.1 |
| Privacy (an estimate) | 125.3 | 60.6 |

The bounds start between $2^{-65}$ and $2^{-62}$ at a single query, and the classical bound on supply integrity reaches $2^{-20}$ at $2^{108}$ queries. The quantum column allows queries anywhere in $\mathbb{K}^m$, and uses the sketches of Remark 18. Counting all the bit planes at a point as one query takes 7 bits from the first column and 3.5 from the second. Privacy is up to the stated leakage of that ledger, with 256-bit seeds, ideal reads of the ledger and no timing. It also takes memos to be empty, which those of a working wallet would not be.

## 6. Limits

**Why the barriers do not apply.** The barriers of Section 1 are for a plain random oracle, which can be changed at a point that a later verifier does not query, without that verifier noticing. [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) (Section 8.3) give a short argument of this kind. A low-degree polynomial over a large field cannot be changed at just one point. Changing one hash changes $f$ almost everywhere, and the query at $Z$ sees it.

**What the curve needs.** The field must be larger than the degree $M\Delta$ of $f$ along the curve. No row may name the cell that judges it, which is the purpose of (H2), and $Z$ must be hashed before the challenges that tie it to $\Pi_1$. The verifier must also read all of $Z$. A uniform $Z$ has $m\nu$ bits, which in the prototype is 21 kB of every proof. We leave open whether a proof that need not hide its witness could describe $Z$ in far fewer than $m$ bits.

**Circuits that compute the hash.** Once $f$ is replaced by code, a circuit can compute it. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) use such a circuit to prove false statements in a standard Fiat–Shamir argument. Their attack relies on the prover not committing to the circuit's inner wires, so that the circuit can compute its own challenge. [Fenzi](https://eprint.iacr.org/2026/1838) extends the idea to statements generated by a program that computes the hash, where it can work even if all the wires are committed. Our prototype has one fixed circuit, which the attacker does not choose. But its gate rows evaluate the same hash that draws its challenges, and the wires inside that hash are never committed. Whether an attack of this kind reaches it is an open question.

**What the model leaves out.** The theorems do not cover advice that depends on $f$, or an ideal permutation whose inverse can also be queried. They treat an honest proof as one indivisible act, and so say nothing about timing, joint proving, a prover's state in mid-proof or randomness that is revealed later. We give no mode for hashing long inputs in App, and the prototype has no way to change its index. Finally, Theorem 5 uses the randomness of $f$. Would long enough salts make proofs unlinkable for every $f$?

## 7. Prior work

We owe most to [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383). Besides the model, they give the reduction along a curve (after Kalai and Raz, and Chiesa, Forbes, Gur and Spooner), its masking point and the recursive circuit for PCD. They cast the reduction as an accumulation scheme in the sense of [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499), and adapt that paper's zero-finding game. Their version (Lemma 2.5) meets the circle that (H2) breaks, by a binding commitment and a forking lemma, with a bound of order $\sqrt{t\Delta M/|\mathbb{K}|}$ for $t$ queries and a curve of degree $M$.

They define the determined points, bound their number, and detect them with an algorithm of [Ben-Sasson et al.](https://eprint.iacr.org/2016/988) (4.6 to 4.17). For circuits that do not call the oracle, they also build a zero-knowledge SNARK that needs no collision-resistant hash (Lemma 8.4 and Section 2.5.2). Its extractor rewinds, because the straight-line one of [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1) needs all the hashes that a prover has learned, which they could not list efficiently. Lemma 1(c) lists them.

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when circuits may call the oracle and extraction is straight-line. [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study PCD beside simulated proofs, and our notion of an extractor that stops at simulated statements is close to one used by [Chakraborty et al.](https://eprint.iacr.org/2025/311) For a single layer of proof and a plain random oracle, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove that BCS is universally composable.

Recursion has been proved secure in other ideal models too. [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html) use an oracle that signs its answers, [Chen et al.](https://eprint.iacr.org/2023/587) use their arithmetized random oracle, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/2086) reach unbounded depth from proofs in the algebraic group model. In the other direction, [Chiesa and Liu](https://eprint.iacr.org/2019/1430) prove limits on probabilistically checkable proofs for computations that query an oracle, including a low-degree one.

The polynomial in Lemma 1 that moves one hash and nothing else goes back to [Aaronson and Wigderson](https://doi.org/10.1145/1490270.1490272). Chen et al. (Lemma 5.5) build on it to simulate a random low-degree extension of a given function, and [Gur, O'Connor and Spooner](https://eprint.iacr.org/2024/462) make that simulation efficient. The test for dependence in Lemma 1(c) is a case of what Ben-Sasson et al. call succinct constraint detection.

Several smaller pieces are also known. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) build SNARKs from a chain of steps over a hashed memory, as Theorem 8(b) does. [Arun and Setty](https://eprint.iacr.org/2024/1605) carry random fingerprints of multisets through a recursion, as Lemma 19 does. [Diamond and Posen](https://eprint.iacr.org/2024/504) describe the passage between bits and conjugates in a binary field, which they credit to Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster). [Eagen and Gabizon](https://eprint.iacr.org/2023/1106) fold many instances at once by interpolating a curve through them.

## 8. Lean

[The Lean files](../../lean/recursion/low-degree-oracle-pcd) prove Lemma 1(a, b), Lemma 2, the first bound of Lemma 19, and Theorems 4 and 5 with the constants stated here, in the forms described at each result. The oracle-free IOP, the wiring of (H3), and (H4) are hypotheses. Each theorem has an instance at the prototype's oracle. That of Theorem 4 is not succinct, that of Theorem 5 is not sound, and none meets (H1)–(H4) at once. For Proposition 3's format, `ld_cell_pcd_extraction` and `tot_cell_pcd_extraction` state the bound and the unfolding directly for the two polynomial models.

Lean also proves round-by-round soundness of a two-stage curve step with lists, for every map of bounded total degree (`gate_rbr`). It is the abstract form of case (B) in Theorem 27, with the weights drawn in one round, and without the pins, the array layout or the opening. Theorems 6, 8, 27 and 28, Lemma 7 and Proposition 29 are argued on paper only. Section 6 of [the quantum companion](../quantum-proofs/quantum-query-pcd.md) says which of its results Lean proves.

## Appendix A. Proof of Theorem 8

We write poly for a polynomial in $\lambda$ alone. Letters other than those of Section 2 are local, and $\mathsf{t}=\sigma$. Note that $\sigma$ grows faster than $\log\lambda$, and that $\log_2|\mathbb{K}|\le m/2$ is polynomial.

### Layout

Number the elements of $\mathbb{K}$ by the integers below $|\mathbb{K}|$, through their coordinates over the prime field, with 0 numbered 0. In an answer's number, the low $2\sigma$ bits are the challenge part and the next $\sigma$ bits are the digest. Given the challenge part, the remaining quotient is uniform on an interval of $n\ge 2^{\sigma}$ integers, so a digest has probability at most $\lceil n/2^{\sigma}\rceil/n\le 2^{1-\sigma}$. A challenge part has probability at most $2^{-2\sigma}(1+2^{-\sigma})$. So for $b\le 2^{\sigma-1}$, a set of challenges has at most twice the density that it has under uniform bits. We count under uniform bits below, and double at the end.

Let $\mathbb{S}$ be the $2^{2\sigma}$ elements numbered $2^{2\sigma}+c$ for $`c<2^{2\sigma}`$, so that one challenge part names one element. All interpolation and evaluation points are numbered below $2^{2\sigma}$, and so lie outside $\mathbb{S}$.

All trees are binary. A leaf holds one field element and, in the outer format, a salt of $\sigma$ bits. A cell has three slots, for the previous state, the root of $\Pi_r$ and the root of a tree that holds $\mu_r$ and is opened whole. There are polynomially many types, which take $O(\log\lambda)$ bits. So a cell needs $4\sigma+O(\log\lambda)$ bits with its nonce, and a leaf $\log_2|\mathbb{K}|+\sigma+O(\log\lambda)$. Both fit in $m$ bits.

Every row of a trace fixes a single value, which has density $1/|\mathbb{K}|\le\eta$. The trace also holds the bits of each value's number as hints, and with poly gates the circuit checks that they are bits of an integer below $|\mathbb{K}|$ and that this integer numbers the value. The same check turns challenge bits into elements of $\mathbb{S}$ and evaluation points. It checks that the points of gate rows are bits. The rows of an unflagged input hold any true values, and the circuit multiplies that input's tests by its flag.

Both formats are instances of Proposition 3. The polynomial $p$ is given by its values at $M\Delta+1$ fixed points, among them the $M+1$ interpolation points of $\gamma$. Call $z_0=(1,x,\alpha,\beta,Z,v)$ the *public values*. Whether $(\theta,Z_0)$ and $p$ fit is then tested by an arithmetic circuit, the *fit circuit*, whose outputs must all be 0. With prefix and suffix products for the Lagrange coefficients at $\beta$, it has $|\mathcal{C}|+O(M(\Delta+m))$ gates, counting all the variables in $m$.

### The inner format

Let $\mathsf{k}\ge 8$ be a power of two, and $2^n=4\mathsf{k}^2$. Write the fit circuit as a rank-one constraint system $Az\circ Bz=Cz$ with $2^n\times 2^n$ matrices, where $z=(z_0,z_1,z_2,z_3)$ has four blocks of length $\mathsf{k}^2$: the public values, $(\theta,Z_0)$, the values of $p$, and the wires, each padded with zeros. If some $z_3$ satisfies the system, then $(z_1,z_2)$ fits, and the honest wires satisfy it.

Let $E$ and $E'$ be the $4\mathsf{k}\times\mathsf{k}$ and $8\mathsf{k}\times 2\mathsf{k}$ matrices that evaluate a polynomial from its coefficients. Their codes have distances $3\mathsf{k}+1$ and $6\mathsf{k}+1$. For $j=1,2,3$, the string $\Pi_j$ is the $\mathsf{k}\times 4\mathsf{k}$ array $U_j$ that encodes each row of $z_j$, read as a square. The index $\Pi_0$ reads $A$, $B$ and $C$ as tensors with four axes of length $2\mathsf{k}$, and applies $E'$ along every axis. It determines the matrices.

For $y\in\mathbb{K}^n$, let $`\mathrm{eq}_y`$ be the vector with entries $\prod_i(y_ic_i+(1-y_i)(1-c_i))$, for $`c\in\{0,1\}^n`$. It is a tensor product over any split of the $n$ coordinates. After the rounds for $\alpha$ and $\beta$, the protocol runs as follows. Every field challenge lies in $\mathbb{S}$, and every column or place comes from the low bits of a challenge part of its own, so $b=\mathsf{k}+n+2\mathsf{t}$ is enough.

1. Send $\Pi_3$, $Z$ and $v$. Draw $r\in\mathbb{S}^n$ and $s\in\mathbb{S}^{\mathsf{k}}$.
2. Run the sumcheck protocol on $`\sum_c\mathrm{eq}_r[c]\,((Az)_c(Bz)_c-(Cz)_c)=0`$, with each factor extended multilinearly. It has $n$ rounds of degree 3, and ends at a point $y$.
3. Send $`\mathsf{a},\mathsf{b},\mathsf{c}=\langle\mathrm{eq}_y,Az\rangle,\langle\mathrm{eq}_y,Bz\rangle,\langle\mathrm{eq}_y,Cz\rangle`$, which the verifier tests against the last claim. Draw $\varsigma$, and put $S=A+\varsigma B+\varsigma^2C$.
4. Run the sumcheck protocol on $`\sum_c(\mathrm{eq}_y^{\top}S)_cz_c=\mathsf{a}+\varsigma\mathsf{b}+\varsigma^2\mathsf{c}`$, in $n$ rounds of degree 2 that end at $y'$. Write $`\mathrm{eq}_{y'}=e\otimes w\otimes w'`$ with lengths 4, $\mathsf{k}$ and $\mathsf{k}$, and $`\mathrm{eq}_y\otimes\mathrm{eq}_{y'}=u_1\otimes u_2\otimes u_3\otimes u_4`$ with lengths $2\mathsf{k}$.
5. Send $\psi=S(u_1,u_2,u_3,u_4)$ and, for $j=1,2,3$, the vectors $g_j=w^{\top}z_j$ and $g'_j=s^{\top}z_j$. The verifier computes $g_0=w^{\top}z_0$, and tests that the last claim is $\psi\sum_je_j\langle g_j,w'\rangle$. Draw $\mathsf{t}$ columns $c$. On each, the verifier tests that $(Eg_j)_c=(w^{\top}U_j)_c$ and $(Eg'_j)_c=(s^{\top}U_j)_c$.
6. Prove $\psi$ in four rounds, of which the first is sent with step 5. Before round $i$ there are $\mathsf{t}^{i-1}$ claims, each on a tensor $S'$ with $5-i$ axes, of the form $\psi'=S'(u_i,\ldots,u_4)$. For each, send $`g=S'(\cdot,u_{i+1},\ldots,u_4)`$, which the verifier tests against $\psi'=\langle g,u_i\rangle$. Draw $\mathsf{t}$ places $c$, common to all the claims. Each gives the claim $(E'g)_c$ on the tensor obtained by applying row $c$ of $E'$ to the first axis of $S'$. The $\mathsf{t}^4$ claims left at the end are on entries of the encoded $S$, and the verifier tests each against three symbols of $\Pi_0$.

Put $\mathsf{e}=3\mathsf{k}/4$. Call $U_j$ *near* if it differs from an encoded array in at most $\mathsf{e}$ columns, and *far* otherwise. That array is unique, since $2\mathsf{e}$ is below the distance, and decoding each row finds it. It is the one candidate, so $L=L'=1$. For far arrays we use Lemma 4.2 of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), whose argument also works for coefficients from a subset of the field.

*Claim.* If $U$ is far, then $s^{\top}U$ is within distance $\mathsf{e}$ of the code with probability at most $(\mathsf{e}+1)/|\mathbb{S}|$.

Suppose first that some row $U_i$ is more than $2\mathsf{e}$ from the code. Fix the other coefficients. If two values of $s_i$ put $s^{\top}U$ within $\mathsf{e}$, then their difference puts a multiple of $U_i$ within $2\mathsf{e}$. So at most one value does. Otherwise each $U_i$ is within $2\mathsf{e}$ of a codeword $v_i$, and since $U$ is far, there are $\mathsf{e}+1$ columns $c$, each with a row $i$ where $U_i$ and $v_i$ differ. If $s^{\top}U$ is within $\mathsf{e}$ of a codeword, the two agree on one of these columns. Fix such a column $c$, its row $i$ and the other coefficients. If this happens at $c$ for two values $s_i\ne s'_i$, then $(s_i-s'_i)U_i$ is within $2\mathsf{e}$ of a codeword that agrees with it at $c$. That codeword is within $4\mathsf{e}<3\mathsf{k}+1$ of $(s_i-s'_i)v_i$, and so equals it, although $v_i$ disagrees with $U_i$ at $c$. So each column has probability at most $1/|\mathbb{S}|$, which proves the claim.

*Bad challenges.* Suppose that no pair of candidates fits. If some $U_j$ is far, take the first. In step 1 the challenge is bad if $s^{\top}U_j$ is within $\mathsf{e}$ of the code. If it is not, then $Eg'_j$ differs from $s^{\top}U_j$ on more than $3/16$ of the columns, whatever $g'_j$ is sent. The columns are bad if they all miss these, which has density at most $(13/16)^{\mathsf{t}}$.

Otherwise all three arrays are near, and their candidates give a $z$ that violates the system. The sum in step 2 is then a nonzero multilinear polynomial in $r$, and $r$ is bad if it is a root, with density at most $n/|\mathbb{S}|$. In a round of either sumcheck, if the claim is false of $z$ and the message passes its test, then the message is not the true polynomial. The challenge is bad if the two agree there, with density at most $3/|\mathbb{S}|$, and otherwise the next claim is false. In step 3 a false claim that passes makes $(\mathsf{a},\mathsf{b},\mathsf{c})$ false, and at most two values of $\varsigma$ cancel the errors. In step 5 a false claim that passes makes some $g_j$ false, or else $\psi$. If $g_j$ is false, $Eg_j$ differs from $E(w^{\top}z_j)$ on at least $3\mathsf{k}+1$ columns, and so from $w^{\top}U_j$ on more than half of all columns. If $\psi$ is false, take the first false claim in each round of step 6. Its $g$ is false if it passes, so $E'g$ is false on more than $3/4$ of the places, and the round is bad if all $\mathsf{t}$ places miss them. With no bad round, a false claim reaches the symbols of $\Pi_0$, and the verifier refuses.

Each bad set is fixed by the transcript before it, and none reads $f$. So $`\varepsilon_0\le\max(\mathsf{k}/|\mathbb{S}|,(13/16)^{\mathsf{t}})`$, and Proposition 3 gives (H1) and (H2). The honest prover passes every test, for every $f$.

*Size.* There are $O(n)$ rounds of $b$ points. The messages have $O(m+n+\mathsf{t}^3\mathsf{k})$ elements, and the verifier opens $3\mathsf{t}\mathsf{k}+3\mathsf{t}^4$ symbols. It computes the weight vectors and each tested symbol of an encoding in $O(\mathsf{k})$ operations, and $\langle g_0,w'\rangle$ in $O((|x|+m)n)$. Since $\log\mathsf{k}\le\sigma$, the verifier with all its rows is a circuit of size $\mathrm{poly}\cdot(\mathsf{k}+|o|)$. It depends on $\mathsf{k}$ and $|o|$, and not on the matrices.

### The outer format

The outer circuit has one input, which is always flagged. It runs the inner verifier on its own $x$. Its statement holds idx, but its verifier opens nothing under it, and instead has the outer fit circuit built in. That circuit has size $\mathrm{poly}\cdot(\mathsf{k}+|o|)$, and is fixed by $\mathsf{k}$ and $|o|$. The oracle-free IOP is the linear decomposition of ZKBoo, by [Giacomelli, Madsen and Orlandi](https://eprint.iacr.org/2016/163), in $\mathsf{t}$ runs with three parties $i\in\mathbb{Z}/3$.

In each run, $\Pi_1$ holds three uniform additive shares of $(\theta,Z_0)$, and $\Pi_2$ three of $p$. The parties evaluate the fit circuit on shares, with the public values as constants. Sums and multiples by constants are local, and one fixed party adds the constants. For each product of wires with shares $a_i$ and $b_i$, party $i$ has a uniform tape element $\varrho_i$ and the share

```math
c_i=a_ib_i+a_{i+1}b_i+a_ib_{i+1}+\varrho_i-\varrho_{i+1}.
```

The string $\Pi_3$ holds the $\varrho_i$ and $c_i$, and $\mu_3$ holds $Z$, $v$ and all the shares of the outputs. One challenge part then gives two bits per run, which name a party $e$, each party with probability at least $1/4$. The verifier opens all the leaves of parties $e$ and $e+1$ in that run. It tests every $c_e$ by the formula, tests both parties' output shares, and tests that the three shares of each output sum to 0.

The candidates are the sums of the shares in each run, so $L=L'=\mathsf{t}$. If all three values of $e$ pass in a run, then every $c_i$ is right. The three formulas sum to $(\sum a_i)(\sum b_i)$, so by induction the shares of each wire sum to its true value on the run's candidates. Hence the outputs are 0, and the pair fits. So if no pair fits, each run has a value of $e$ that fails, and $\varepsilon_0\le(3/4)^{\mathsf{t}}$.

For (H4), fix $\theta$, $Z_0$, $p$ and the challenges. In each run the input shares and tapes of parties $e$ and $e+1$ are uniform. Each $`c_{e+1}`$ is uniform given these and the earlier ones, because of the unseen $`\varrho_{e+2}`$ of its own gate. The $c_e$ and both parties' output shares follow, and so do those of the third party, since the outputs are 0. The simulator $`\mathcal{S}_0`$ draws the view in this way from the public values, so $\zeta_0=0$. Every unopened leaf has its salt. Proposition 3 gives (H1), (H2) and (H4), with $\zeta_1=0$ because $\beta\in\mathbb{S}$.

The outer verifier repeats the fit circuit $O(\mathsf{t})$ times, and the challenge bits select its types and constants. With its rows it is again a circuit of size $\mathrm{poly}\cdot(\mathsf{k}+|o|)$.

### Closing the cycle

The inner circuit checks $\Phi$, and holds one outer verifier for each input, as (H3) asks. Its fit circuit has size $\mathrm{poly}\cdot(|\Phi|+|o|+\mathsf{k})$, where poly absorbs the arity. This is at most $\mathsf{k}^2$ for some $\mathsf{k}\le\mathrm{poly}\cdot(\sqrt{|\Phi|}+\sqrt{|o|})$, by the fixed-point argument of Fractal, by [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076). Neither verifier depends on the matrices, so the definition is not circular. With $M$ the larger number of rows, both formats have $u=u'\le\mathsf{t}(M\Delta+1)$ and

```math
\varepsilon\le 2\max\left((13/16)^{\sigma},\ \sigma^2(M\Delta+\mathsf{k})/2^{2\sigma}\right),
```

which is negligible. In the DAG of Theorem 4, an outer node is simulated or has one inner child with the same $o$, and an inner node is never simulated, because $\mathcal{S}$ simulates the released format and programs only outer types. Contracting each such pair leaves a DAG for $\Phi$. A prover makes the inner proof and then the outer one. In Theorem 5 the inner proof is part of $\theta$, and its prover's queries are deleted with those of the outer prover once $Z$ is uniform, which again only removes refusals. This proves (a).

### The SNARK

We use (a) with a single predicate $\Phi$ of arity 1 and size poly. As in [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095), $\Phi$ takes one step over a memory kept in a Merkle tree. Here a step is one gate.

*Trees.* There are three binary trees, for the gate table, for $x$ and for the memory. Their points lie in App, are typed by tree and level, and hold their children's digests as data, with no slots. The memory and the tree of $x$ have $2^{\sigma}$ leaves, and the table has $2^{\sigma}$ records of poly leaves each. Unused leaves are 0. All the zero subtrees of one level have the same top point, so a tree costs poly calls for each leaf in use, and the zero memory costs $\sigma+1$ calls.

*Gates.* Record $j$ describes gate $j$ of $\mathcal{D}$, and is not zero. A gate copies an entry of $x$, takes a free value (an entry of the witness), is a constant, adds or multiplies two earlier wires, or calls $f$ at a point given by earlier wires. The circuit accepts if its last wire is 1.

*Messages.* The indexer outputs idx and the root $\mathsf{r}_{\mathcal{D}}$ of the table, and the verifier computes the root $\mathsf{r}_x$. A *running* message is $(\mathsf{r}_{\mathcal{D}},\mathsf{r}_x,\mathsf{r},j)$ with $j$ an integer of $\sigma$ bits, which $\Phi$ increments on its bits and never past $2^{\sigma}-1$. A *final* message is $(\mathsf{r}_{\mathcal{D}},\mathsf{r}_x)$, marked as final, and is the input of no step. The predicate has three cases, and keeps the first two roots in each.

- With input $\bot$, the output is running, with $j=0$ and $\mathsf{r}$ the root of the zero memory.
- With a running input whose record $j$ opens to a gate, it opens the operands under $\mathsf{r}$ or $\mathsf{r}_x$, and computes wire $j$. It opens leaf $j$ under $\mathsf{r}$, hashes the new value up the same path with the same siblings, and outputs the new root and $j+1$.
- With a running input whose record $j\ge 1$ opens to zero, it opens leaf $j-1$ under $\mathsf{r}$, tests that it is 1, and outputs the final message.

The prover runs the chain, and releases the outer proof of the final message, with $`\mathrm{st}_{\ell}`$ and $\rho$. There is no grinding, so completeness is perfect.

*Extraction.* Let the adversary of Theorem 4 run the prover, build the two honest trees and claim the proof, at $N=0$. Outside that theorem's event, the claim unfolds to a finite chain. Only the first case has no input and only it outputs $j=0$, so the counters run from 0 to some $n'$ in steps of one, under the two honest roots. No two points of one type, among those queried and the rows, share a digest. So a path that is opened under the root of a tree whose points are all of this kind agrees with that tree from the top down, and opens its true leaf. This applies to the table and to $x$. Hence the records are those of $\mathcal{D}$, and $n'=|\mathcal{D}|$. It also applies to the memory after $j$ steps, meaning the tree with the first $j$ wires that the chain computed. For $j=0$ its points are rows of the first node. If it holds for $j$ with root $\mathsf{r}$, then step $j$ opens the true siblings, and the points of the next tree are the old ones and the rows on the new path. So every operand is the wire that was written, every call is a true row, and the free values are a witness that $\mathcal{D}^f$ accepts. The extractor reads them from the traces. It does not need the honest trees, so the last clause of Theorem 4 lets it work from the prover's queries alone.

*Simulation.* A request $(\mathcal{D},x,w)$ is tested by running $\mathcal{D}^f$. The simulator builds the two trees, and runs $\mathcal{S}$ on the final message. This is Theorem 5 with the last inner proof in $\theta$, where the queries of all the unreleased provers are deleted as in (a). Here $\zeta=0$ and $`\eta^{*}=\eta`$. ∎

## Appendix B. The prototype's oracle proof

This appendix gives the IOP of Section 5, and proves (H1), (H2) and (H4) for it. We take two children first, and then list what changes for final proofs and for four children. The prover commits to its witness and to a few polynomials, all in one large array, and the protocol then has two halves.

The first half turns three nonlinear statements into linear claims on the array. A sumcheck of two rounds handles the circuit's equations, the two stages of curves handle the values of $f$, and a third curve handles the values of the wiring map. All three use the same two challenges $r_1$ and $r_2$. The second half proves a random combination of the linear claims, by folding the array in half again and again. It follows the opening in [the page on one proof for many blocks](flat-block-seal.md), and "Lemma 4" and "Lemma 5" below are from that page.

Letters are local, except $\mathbb{K},f,m,D,\theta,\rho,Z,v,o$ without indices and, in Theorems 27 and 28, $\varepsilon,b,u,u',\zeta,s,\omega_1$. A *row* is now a row of an array, unless it is said to belong to the trace. We put $q=|\mathbb{K}|=2^{128}$, and drop signs, since the characteristic is 2.

### Polynomials, points and arrays

**Polynomials.** We use the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), in which a sum over a subspace is a single coefficient. Take $\epsilon_0=1$ and $`\epsilon_i^2+\epsilon_i=\epsilon_{i-1}`$. For an integer $a$ with bits $a_i$, put $w_a=\sum_ia_i\epsilon_i$. These elements form the subspaces $`\mathsf{V}_k=\{w_a:a<2^k\}`$, with $`\mathsf{V}_2=\mathrm{GF}(4)`$. Put $s_0=t$ and $`s_{i+1}=s_i^2+s_i`$. Then $X_a=\prod_is_i^{a_i}$ is monic of degree $a$, and we write $p[a]$ for the coefficient of $X_a$ in $p$. The roots of $s_k$ are $`\mathsf{V}_k`$ and its derivative is 1, so the sum of $p$ over $`\mathsf{V}_k`$ is $p[2^k-1]$.

The curves use the Lagrange polynomials $`\mathsf{L}_a`$, $`\mathsf{L}'_b`$ and $`\mathsf{L}''_n`$ on the first 112, 28 and 5 of the $w_a$, and we put $`\mathsf{N}=\prod_{a<112}(t+w_a)`$. For a tuple $\nu$, the monomial $\nu^i$ is the product of the $\nu_b$ over the set bits $b$ of $i$.

**Points.** A *word* is an element of $\mathbb{K}$, and its 128 bits are its coordinates in a fixed $`\mathbb{F}_2`$-basis $`\beta_0,\ldots,\beta_{127}`$. A *block* of ten words and 32 type bits make a cube point, with bit $e$ of word $j$ as coordinate $128j+e$ and the type last. A general point $Z\in\mathbb{K}^m$ is stored as 32 type words and 128 blocks $Z[u]$, its *slices*. Slice $u$ holds bit $u$ of each coordinate outside the type:

```math
Z_{128j+e}=\sum_u\beta_u\,\mathrm{bit}_e(Z[u][j]).
```

In an answer $y_0,\ldots,y_7$, the digest is $(y_0,y_1)$, challenges are taken from $y_2,\ldots,y_6$, and grinding zeroes bits of $y_7$.

**Arrays.** An array $\mathsf{M}$ of *height* $h$ has $2^h$ rows and $k\le 2^{\kappa}$ columns. Row $\varrho$ is read as the polynomial $`\sum_{c<k}\mathsf{M}[\varrho][c]X_c`$, and the top bit of $\varrho$ splits the array into halves $\mathsf{M}^0$ and $\mathsf{M}^1$. A Merkle tree commits to some of the rows, by holding the column of their values at each point of a domain.

A dishonest tree may be close to several arrays. To single one out, the verifier asks for *pins*, which are values of the whole array, read as one polynomial, at random points. The pin of $\mathsf{M}$ at $\chi\in\mathbb{K}$ is $`\sum\mathsf{M}[\varrho][c]X_{c+2^{\kappa}\varrho}(\chi)`$. It equals the pin of $\mathsf{M}^0$ plus $`s_{\kappa+h-1}(\chi)`$ times that of $\mathsf{M}^1$.

The prover's main array, *level 0*, has $h=6$, $\kappa=13$ and $k=k_0=7{,}232$. The columns below $k_d=7{,}168$ hold *data*, and the last 64 hold masks. It is committed in three trees, as follows. The polynomials' coefficients sit at fixed, distinct positions, and the other data positions in their rows are 0. So are all the rows not listed.

| Tree | Rows | Data |
| --- | --- | --- |
| 0 | 32–41 | the witness $\mathsf{W}$ |
| 1 | 0–31 | $p_1$ and $P_1$, with 227,328 and 512 coefficients |
| 2 | 48–55, and a mask in row 56 | $p_2$, $P_2$ and $P_3$, with 55,328, 256 and 256 coefficients |

The domain consists of 35 *strata*, each of $5^6$ points $w_a$ with $`2^{14}\le a<2^{32}`$. The verifier opens one place in each stratum, addressed by 14 challenge bits.

### The index

The circuit has two *sides* $`c\in\{0,1\}`$, one for each input. A side can be of four *kinds* $k$: a child (kind 1), a payment's values, a signature, or a reading of past epochs. A flag $`\varphi_{ck}`$ switches on the equations for kind $k$ on side $c$, which form the *class* $(c,k)$. The equations of class 0 are always on. Each equation says that a weighted sum of products of two witness words is zero.

The index is fixed before $f$. It consists of the following, where each word named lies at a fixed position of $\mathsf{W}$.

- (i) *Entries* $(\mathsf{c},i,s,\wp,\lambda)$, each of which adds the term $`\lambda B_s\mathsf{W}_{\wp}`$ to equation $i$ of class $\mathsf{c}$. Here $\lambda\in\mathbb{K}$, $\wp$ is a position, and $s$ is a point of the grid $`\mathsf{V}_8\times\mathsf{V}_7`$. The factor $B_s$ is the word at a position fixed by $s$, or 0.
- (ii) The flags $`\varphi_{ck}`$, masks $`m_{ck}`$ and words $\pi_c$.
- (iii) Gates $(a,b)$, for $`a<112`$ in group $`b<25`$. Each has a block and 32 linear forms in $\mathsf{W}$ for the type, which together make a point $`x_{ab}`$. It has outputs $`y_{abj}`$ for $`j<j_b`$, where $`j_b\in\{2,8\}`$.
- (iv) The accumulators $(Z^0,v^0)$ and $(Z^1,v^1)$ with $v^c\in\mathbb{K}^8$, and the masking point $Z^2$. Each slice is a block of $\mathsf{W}$, and each type word has a position. The accumulators count as groups 25 and 26, with $`j_{25}=j_{26}=8`$.
- (v) Points $\mathsf{T}^0,\ldots,\mathsf{T}^3\in\mathbb{K}^{56}$ with values $\mathsf{p}^0,\ldots,\mathsf{p}^3$, which are the children's claims on the wiring map $\Psi$ defined below, and a masking point $\mathsf{T}^4$.
- (vi) Eleven public words: 1, two words of idx and eight of $o$.

The witness is *good* if it passes four tests.

- (D) The public words are right.
- (A) The terms sum to 0 in each equation of class 0, and of each class with $`\varphi_{ck}=1`$.
- (C) $\Psi(\mathsf{T}^n)=\mathsf{p}^n$ for $`n<4`$.
- (B) $`f_j(x_{ab})=y_{abj}`$ for every output of every gate, and $f(Z^c)=v^c$ for $`c<2`$.

In the terms of Section 2 and its last two variants, $\mathcal{C}$ tests (D) and (A), and the rows of the trace $\theta$ are the 2,800 gates, the two accumulators and the four values of $\Psi$.

We ask five properties of the index. The first two ensure that the equations in force can be given distinct weights, and the third that the gates are cube points. The last two provide the masks.

- (I1) Class 0 has $`i<2^{16}`$, kind 3 has $`i<2^{15}`$, and the other kinds have $`i<2^{14}`$. Class 0 avoids the numbers 0 and $2^{15}$, and $i+2^{15}c$ for every $i$ that a class $(c,k)$ uses.
- (I2) (D) and the equations of class 0 force the $`\varphi_{ck}`$ to be bits, with at most one set on each side, and force $`\pi_c=\sum_k\varphi_{ck}m_{ck}`$.
- (I3) (D) and (A) force the type forms to be bits.
- (I4) The *mask words* are those of $Z^2$ and $\mathsf{T}^4$, the $`m_{ck}`$, and two words $u_A$ and $u_B$. They and the $\pi_c$ have positions of their own, and no type form reads them. There is one more such word $\mathsf{z}$, which only the equation of $u_A$ reads. A good $\mathsf{W}$ stays good when $\mathsf{z}$ is set to 0, the mask words change and the $\pi_c$ follow. Only the equations of class $(c,1)$ read the two $(\mathsf{T}^n,\mathsf{p}^n)$ of side $c$, or the outputs of gates that hold their words. No gate's block holds those outputs, no type form reads them or these words, and no accumulator holds any of them in a slice, a type word or a value.
- (I5) $u_B=B_s$ for one grid point $s$, and no other mask word is a $B_s$. As the factor $`\mathsf{W}_{\wp}`$, the word $u_A$ is in one entry, which is of class 0 and has $\lambda\ne 0$. The $`m_{ck}`$ and $\pi_c$ are that factor only in entries of class 0, and the other mask words in none.

### From the witness to linear claims

The verifier's first challenges $`\nu_0,\ldots,\nu_{15}`$ supply random weights for everything that is to be added up.

For (A), equation $i$ gets the weight $\nu^i$. Put $`A_s^{\mathsf{c}}=\sum\nu^i\lambda\mathsf{W}_{\wp}`$, summed over the entries of class $\mathsf{c}$ at $s$, and $`A=A^0+\sum_{c,k}\nu_{15}^c\varphi_{ck}A^{ck}`$. The weighted sum of the equations is then $\sum_sA_sB_s=0$. We extend all these tables and $B$ from the grid to polynomials in two variables, of degrees below 256 and 128. The sumcheck will reduce the sum to their values at $\bar{r}=(r_1,r_2)$.

For (B), output $j$ of group $b$ gets the weight $`\omega_{bj}=(\nu_5,\ldots,\nu_{12})^{8b+j}`$ if $b\le 26$ and $`j<j_b`$, and 0 otherwise. Let $C_j$ have degree below 32, with $`C_j(w_b)=\omega_{bj}`$. The curves of the first stage, that of the second, and the curve for (C) are

```math
\gamma_b=\sum_a\mathsf{L}_ax_{ab},\qquad\Gamma=\sum_{b<25}\mathsf{L}'_b\gamma_b(r_1)+\sum_{c<3}\mathsf{L}'_{25+c}Z^c,\qquad\mathsf{T}=\sum_n\mathsf{L}''_n\mathsf{T}^n.
```

In the steps below, the prover sends and the verifier draws. Each draw is one query, so cells have one point, and its number of grinding bits is in brackets. The $\nu_i$ for $`i<15`$, and $r_1$ and $r_2$, are squares of challenge words, and so are uniform. We put $`\nu_{15}=\nu_0^2`$.

1. Send tree 0. Draw $\nu_0,\ldots,\nu_4$, then $\nu_5,\ldots,\nu_9$, then $`\nu_{10},\ldots,\nu_{14}`$, with no message in between [15 each].
2. Send tree 1. Here $p_1$ is the quotient of $`\sum_{b<25,j}\omega_{bj}f_j\circ\gamma_b`$ by $\mathsf{N}$ (the gates' outputs give the remainder), and $`P_1(t)=\sum_{t'\in\mathsf{V}_7}AB(t,t')`$. Draw $`\chi'_1,\chi'_2`$ [0].
3. Send the pins $`\alpha'_1,\alpha'_2`$ at these points, of $\mathsf{M}$ with its rows from 48 on set to 0. This is a round without a challenge. In the next round, with no message, draw $r_1$ [19].
4. Send tree 2, with $p_2=\sum_jC_j\cdot f_j\circ\Gamma$, $P_2=AB(r_1,\cdot)$ and $P_3=\Psi\circ\mathsf{T}$. Draw $\chi_1,\ldots,\chi_5$ [4].
5. Send the pins $\alpha_1,\ldots,\alpha_5$ of $\mathsf{M}$ at these points. Draw $r_2$ [17].
6. Send $Z=\Gamma(r_2)$ and $v=f(Z)$, and likewise $\mathsf{T}^{\circ}=\mathsf{T}(r_2)$ and $\mathsf{p}^{\circ}=\Psi(\mathsf{T}^{\circ})$. Send $\mathsf{a}=A(\bar{r})$, $\mathsf{b}=B(\bar{r})$ and the $`\mathsf{a}_{ck}=A^{ck}(\bar{r})+m_{ck}`$. Draw $\mathsf{u},\mathsf{v},\mathsf{w}$ [8].

The verifier tests $v=f(Z)$ and $\mathsf{p}^{\circ}=\Psi(\mathsf{T}^{\circ})$ itself. Everything else that it wants to know is now linear in $\mathsf{M}$, and makes up fifteen claims. Some of them add several equations, their *summands*, under powers of $\mathsf{v}$ and $\mathsf{w}$.

- *Claim 0* gives the value of $A$. Its summands are $`A^0(\bar{r})+\sum_c\nu_{15}^c(\pi_c+\sum_k\mathsf{a}_{ck}\varphi_{ck})=\mathsf{a}`$, in which the $\pi_c$ cancel the masks, and each $`A^{ck}(\bar{r})+m_{ck}=\mathsf{a}_{ck}`$. The latter has the weight $\mathsf{v}^{k+64c}$, or $\mathsf{v}^{16\cdot 2^c}$ for $k=3$.
- *Claim 1* is $B(\bar{r})=\mathsf{b}$.
- *Claim 2* links the two stages of curves. It is $S(r_1)=p_2[31]$, for $`S=\mathsf{N}p_1+\sum\omega_{bj}\mathsf{L}_ay_{abj}+\sum\omega_{25+c,j}v_j^c`$.
- *Claim 3* says that the 32 type words of $\Gamma(r_2)$ are those of $Z$, that $\mathsf{T}(r_2)=\mathsf{T}^{\circ}$, that the public words are right, and that $P_3(w_n)=\mathsf{p}^n$ for $`n<4`$. These summands have the weights $\mathsf{v}^0,\ldots,\mathsf{v}^{102}$ in turn.
- *Claim 4* says that the slices of $\Gamma(r_2)$ are those of $Z$. With the additive map $`\mathsf{F}(g)=\sum_{k<128}\mathsf{w}^kg^{2^k}`$, it is $`\sum\mathsf{F}(g)\mathsf{v}^j\mathsf{W}[\text{block},j]=\sum_{u,j}\mathsf{F}(\beta_u)\mathsf{v}^jZ[u][j]`$. The left sum is over the words $j$ of each block, and $g$ is the block's coefficient in $\Gamma(r_2)$. This is $`\mathsf{L}_a(r_1)\mathsf{L}'_b(r_2)`$ for gate $(a,b)$, and $`\beta_u\mathsf{L}'_{25+c}(r_2)`$ for slice $u$ of $Z^c$. A block may be both.
- *Claim 5* ends the second curve: $p_2(r_2)=\sum_jC_j(r_2)v_j$.
- *Claims 6, 7 and 8* are the sumcheck: $P_1[255]=0$, $P_1(r_1)=P_2[127]$ and $P_2(r_2)=\mathsf{ab}$.
- *Claim 9* ends the third curve: $P_3(r_2)=\mathsf{p}^{\circ}$.
- *Claims 10 and 11* say that the pins $`\alpha'_1`$ and $`\alpha'_2`$ are right.
- *Claims 12, 13 and 14* are there only for hiding. For $e=1,2,3$, claim $11+e$ is $`\sum_{\varrho}w_e^{|\varrho|}\mathsf{M}[\varrho][k_0-e]=0`$, where $|\varrho|$ is the number of set bits of $\varrho$.

With claim $e$ weighted by $\mathsf{u}^e$, they add up to one claim $\langle\mathsf{A},\mathsf{M}\rangle=\mathsf{y}$, where $\mathsf{A}$ is a public array of weights.

### The opening

A *fold* replaces the array by a random combination of its two halves, and carries the claim and the pins along. After six folds one row is left, which the verifier can compare with the opened columns. That row is still long, so it is committed and opened in the same way, as *level 1*.

7. Fold six times. In each fold, send $h_0=\langle\mathsf{A}^1,\mathsf{M}^0\rangle$ and $h_2=\langle\mathsf{A}^0,\mathsf{M}^1\rangle$. Send the pin $\alpha$ of $\mathsf{M}$ at the point that the previous fold drew, if there is one, and the pin $\hat{\alpha}$ of $\mathsf{M}^1$ at every point $\chi$ so far (but not at the $\chi'$). Draw $z$ and, except in the last fold, one new $\chi$ [14]. Then put $\mathsf{M}:=\mathsf{M}^0+z\mathsf{M}^1$, $\mathsf{A}:=z\mathsf{A}^0+\mathsf{A}^1$ and $\mathsf{y}:=h_0+\mathsf{y}z+h_2z^2$, and for each pin $`\alpha:=\alpha+(z+s_{\kappa+h-1}(\chi))\hat{\alpha}`$. One row $D_1$ is left.
8. Send tree 3, which holds the $D_1[16c+\varrho]$ as an array with $h=4$, $\kappa=9$ and $k=452$. Its domain has 26 strata of 6,250 points of $\mathbb{K}$, all distinct, addressed by 13 bits. Draw five points [4].
9. Send the pins of that array at these points. Draw one place in each stratum of level 0, and $\varsigma$ from another challenge word [17]. Addresses out of range are refused. Each of the 35 places and 10 points $\chi$ gives a claim on a value of the polynomial $D_1$, which should be the folded column or the pin $\alpha$. Add the $i$-th of these to the running claim with weight $\varsigma^i$, for $i\ge 1$.
10. Fold four times, as in step 7 [14]. One row $D_2$ is left.
11. Send $D_2$ in the clear. Draw the places of level 1, and $\varsigma'$ [8]. Add the claims of the 26 places and 8 points as in step 9.
12. Pad $D_2$ with zeros to length $2^9$, and fold it down to one word. Four rounds each fold two bits of the column number, at $(z^2,z)$, and a fifth folds the last bit [3 each]. Each round sends the folded $\langle\mathsf{A},D_2\rangle$ as a polynomial in $z$, except for its middle coefficient, which is set to $\mathsf{y}$. The new $\mathsf{y}$ is its value at the $z$ drawn.

The verifier's last test is that $\mathsf{y}$ is the product of the folded $\mathsf{A}$ and the folded $D_2$.

**The wiring map.** The folded $\mathsf{A}$ depends on every entry of the index, so a parent circuit cannot afford to compute it. The costly part is what we carry as $\Psi$. Take the weights that claims 0 to 3 put on $\mathsf{W}$, less the terms $`\mathsf{a}_{ck}\varphi_{ck}`$, and fold them over the four low row bits and the 13 column bits. Read the Lagrange values as multilinear in $s_0,\ldots,s_7$ at $r_1$ and $s_0,\ldots,s_6$ at $r_2$, and read $\mathsf{v}^i$ as multilinear in the seven $\mathsf{v}^{2^b}$. With $\mathsf{u}$, the 16 $\nu_i$ and the 17 folding values, the result is a polynomial $\Psi$ in 56 variables. It is fixed by the index, and by (I1) its degree is at most $17+16+15=48$.

This part of the folded $\mathsf{A}$ is $\Psi$ at the verifier's own challenges, times the $z$ of its second fold. So a verifier needs $\Psi$ at that point and at $\mathsf{T}^{\circ}$, and a parent holds these as two of its $\mathsf{T}^n$.

**The prover's randomness.** The mask words, row 56, and the columns from $k_d$ on in the other 50 rows are uniform, subject to claims 12 to 14, and $\mathsf{z}=0$. While grinding, the prover skips any challenge that would spoil a mask. It requires that

- the $\nu_i$ and $\mathsf{u}$ are nonzero, and $`r_1,r_2\notin\mathsf{V}_8`$;
- the twelve points $\chi'$ and $\chi$ of level 0 are distinct and outside $`\mathsf{V}_{32}`$;
- the challenges $z_1,\ldots,z_6$ of step 7 lie outside $\mathrm{GF}(4)$, with $z_5^2z_6\ne 1$.

On a side without a child, the prover replaces the two points $\mathsf{T}^n$ by those on the curve of least degree through the other points, which lowers the degree of $P_3$. It recomputes their values of $\Psi$, and the outputs of any gate that holds their words or these values. These rows then depend on the mask $\mathsf{T}^4$. In Theorem 28, $\theta$ is the trace before the replacement.

In trees 0 to 2, the first hash input of each column has no slot, and holds the values of at least eight rows other than 56. All the other points of these trees have a slot.

### Extraction

Lemma 5 is tuned by a few constants. Let a level have $n$ points, initial height $R$, and $\mathsf{t}$ strata addressed by $\iota$ bits. Take $a_0$ and $L$ as in Lemma 4(a), the Johnson bound, so that at most $L$ arrays agree with the trees on $a_0$ points. Take integers $d'$ and $D'$ such that $a_1=a_0+Rd'$ satisfies $a_1-2Rd'\ge k$, and take $\vartheta$ with

```math
(qL/D')^3(2^{\kappa+R-i}/q)^{4+i}\le\vartheta^i\qquad\text{for }1\le i\le R.
```

[A script](../../code/recursion/low-degree-oracle-pcd/costs/round_errors.py) finds the following values, and [computes](../../code/recursion/low-degree-oracle-pcd/costs/round_errors.out) the bits in the theorem.

| Level | $n$ | $\mathsf{t}$ | $a_0$ | $L$ | $D'$ | $d'$ | $\vartheta$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 546,875 | 35 | 62,975 | 2,674 | 1,024 | 36 | $2^{-126.9}$ |
| 1 | 162,500 | 26 | 8,581 | 3,817 | 4 | 10 | $2^{-134}$ |

**Theorem 27 (extraction for the prototype's format).** Assume (I1)–(I3). For every $f$ of total degree at most $D=2{,}048$, the protocol meets (H1) and (H2) with the errors below, $b=1$ and $`u=u'=2{,}802\cdot 2{,}674<2^{23}`$. So $\varepsilon\le 2^{-128}$. Under (I4) as well, it is complete. In steps 1 and 2, $L$ is that of level 0.

| Step | $q$ times the error, before grinding | Bits after grinding |
| --- | --- | --- |
| 1 | $7L$, $5L$, $5L$ | 128.8, 129.2, 129.2 |
| 2 | $2^{37}L^2/q$ | 196 |
| 3 | $112D$ | 129.1 |
| 4, 8 | $qR\vartheta+1$ | 128.2, 131.9 |
| 5 | $28D$ | 129.1 |
| 6 | 140 | 128.8 |
| 7, 10 | $n/d'+D'+2+qR\vartheta$ | 128.01, 128.01 |
| 9, 11 | $q((a_1-1)/(\mathsf{t}2^{\iota}))^{\mathsf{t}}+\mathsf{t}+R+4$ | 128.3, 128.08 |
| 12 | 6 | 128.4 |

*Proof.* The pins single out one array. We show that if its witness is not good, then some claim is false of it, and that the opening accepts only true claims.

*Lists.* Let $\Lambda_0$ be the set of arrays on the rows of tree 0 that agree with that tree on $a_0$ points. Define $\Lambda_1$ for trees 0 and 1, and $\Lambda$ for trees 0 to 2, by agreement on $a_0$ common points. Each list has at most $L$ members by Lemma 4(a), and restrictions of members are members.

The pins of two members differ by a nonzero polynomial in $\chi$, of degree below $2^{19}$. Call the challenge of step 2 bad if two members of $\Lambda_1$ have equal pins, which has probability at most $\binom{L}{2}(2^{19}/q)^2$. Do the same for $\Lambda$ in step 4, where five points bring the probability below $1/q$, and for the list of tree 3 in step 8. Otherwise at most one $\mathsf{M}'\in\Lambda_1$ fits the $\alpha'$, and at most one $`\mathsf{M}^{*}\in\Lambda`$ fits the $\alpha$. If $`\mathsf{M}^{*}`$ does not restrict to $\mathsf{M}'$, then claim 10 or 11 is false of it.

*A witness that is not good.* For each member of $\Lambda_0$, take the first of (D), (A), (C) and (B) that its witness fails. Cases (A) and (B) below each name a nonzero polynomial $E(\nu)$, whose degrees in the three groups of variables are at most 7, 5 and 5. A challenge of step 1 is bad if it turns a nonzero partial substitution of some member's $E$ into zero.

Now let $`\mathsf{M}^{*}`$ restrict to $\mathsf{M}'$, and let $\mathsf{W}$ be their witness. A star marks a polynomial computed from $\mathsf{W}$ and $f$, as opposed to the committed one. The challenges $r_1$ and $r_2$ are each bad if they are roots of the one nonzero difference that the case names for them. Given the verifier's tests $v=f(Z)$ and $\mathsf{p}^{\circ}=\Psi(\mathsf{T}^{\circ})$, we find a summand that is false of $`\mathsf{M}^{*}`$.

*Case (D).* A summand of claim 3 is false.

*Case (A).* The words $\pi_c$ may be wrong, so put $`\delta_c=\pi_c+\sum_k\varphi_{ck}m_{ck}`$, $`A^{*}=A+\delta_0+\nu_{15}\delta_1`$ and $`E=\sum_sA_s^{*}B_s`$. The $\nu^i$ with $`i<2^{16}`$ are distinct monomials in $`\nu_0,\ldots,\nu_{14}`$. By (I1), a false equation of class 0 is alone on its monomial. If there is none, (I2) gives $\delta_c=0$ and at most one kind on each side, so the false equation is again alone. Hence $E\ne 0$.

Form $`P_1^{*}`$ and $`P_2^{*}`$ with $`A^{*}`$. Since $`P_1^{*}[255]=E(\nu)\ne 0`$, either claim 6 is false or $`P_1\ne P_1^{*}`$. In the latter case $`P_1(r_1)\ne P_1^{*}(r_1)=P_2^{*}[127]`$, so either claim 7 is false or $`P_2\ne P_2^{*}`$. Then $`P_2(r_2)\ne A^{*}B(\bar{r})`$, while the summands of claims 0 and 1 give $`\mathsf{a}=A^{*}(\bar{r})`$ and $\mathsf{b}=B(\bar{r})$. So one of them or claim 8 is false.

*Case (C).* Either a summand $P_3(w_n)=\mathsf{p}^n$ is false, or $P_3\ne\Psi\circ\mathsf{T}$. Both polynomials have degree below 256, and they then differ at $r_2$. So $\mathsf{T}(r_2)\ne\mathsf{T}^{\circ}$, or claim 9 is false.

*Case (B).* Put $`S^{*}=\sum\omega_{bj}f_j\circ\gamma_b+\sum\omega_{25+c,j}f_j(Z^c)`$. The value of $`S+S^{*}`$ at $w_a$ does not depend on $p_1$. It sums the errors of the gates $(a,\cdot)$ and of both accumulators, on distinct monomials in $\nu$. Let $E$ be the first of these sums that is nonzero. Then $`S\ne S^{*}`$, both of degree below $112D$, and so $`S(r_1)\ne S^{*}(r_1)`$. The right side is the sum of $`p_2^{*}`$ over $`\mathsf{V}_5`$, which is $`p_2^{*}[31]`$. So either claim 2 is false or $`p_2\ne p_2^{*}`$, both of degree below $28D$. In the latter case, either claim 5 is false or $Z\ne\Gamma(r_2)$.

A wrong type word of $Z$ is a false summand of claim 3. The slices of $\Gamma(r_2)$ are $`Z^{*}[u][j]=\sum\mathrm{bit}_u(g)\mathsf{W}[\text{block},j]`$, and $\mathsf{F}$ is additive, so the error of claim 4 is

```math
\sum_{j,k}\mathsf{v}^j\mathsf{w}^k\sum_u\beta_u^{2^k}(Z+Z^{*})[u][j].
```

The Moore matrix $(\beta_u^{2^k})$ is invertible, so a wrong slice makes some coefficient nonzero.

*Adding up.* The summands have distinct monomials in $\mathsf{u},\mathsf{v},\mathsf{w}$, of degree at most $4+9+127$. The challenge of step 6 is bad if the error of their sum at $`\mathsf{M}^{*}`$ is a nonzero polynomial that vanishes there. This condition does not read $f$.

*The opening.* Steps 4, 7 and 9 are one level of Lemma 5, and steps 8, 10 and 11 are another. There are $4+i$ pins at fold $i$, with the answers $`(\alpha+s_{\kappa+h-1}(\chi)\hat{\alpha},\ \hat{\alpha})`$. We take that lemma's bad sets, and change its proof in three places.

- A pin vanishes on a nonzero array of height $R-i$ at fewer than $2^{\kappa+R-i}$ points. This replaces the degree in Lemma 4(b).
- The pinned array is the list member that fits the first five pins. For the lemma's backward induction ends at an array that fits these pins and agrees with the trees on $a_0\ge k$ points, and so is zero in the rows that no tree holds. It is therefore that member. If there is no such member, no transcript without a bad challenge is accepted.
- A set of fewer than $a_1$ points holds all the opened places with probability at most $((a_1-1)/(\mathsf{t}2^{\iota}))^{\mathsf{t}}$, by the inequality of means over the strata. The powers of $\varsigma$ cancel a false claim for at most $\mathsf{t}+R+4$ values of $\varsigma$.

In step 12 the true polynomial has degree at most 6, and its middle coefficient is the true value before the round. So on an accepted transcript with no bad challenge, $`\langle\mathsf{A},\mathsf{M}^{*}\rangle=\mathsf{y}`$ holds at step 6. Then every summand is true and $\mathsf{W}$ is good, and by (I3) its gates are cube points.

Ext is the decoder of Lemma 5, run from $D_2$ to $D_1$ and then to the rows of tree 0. It reads neither $f$ nor the last challenge, and returns a trace with no rows unless (D) and (A) hold. The ground bits lie in $y_7$, apart from the challenge words, so each of them halves the error. Completeness is the same chain of identities with $E=0$, since each polynomial fits the room that it is given.

*Probes.* Only case (B) reads $f$, and its $E$ does not involve $\nu_0,\ldots,\nu_4$. The second and third challenges of step 1 probe the 2,802 gates and accumulators of each member of $\Lambda_0$. At $r_1$ and $r_2$ we name the difference of case (B) whenever (D), (A) and (C) hold. So $r_1$ probes $Z^0$, $Z^1$ and $111D+1$ points on each $\gamma_b$ of $\mathsf{M}'$, which makes 5,683,227 in all, and $r_2$ probes $27D+1$ points on its $\Gamma$. In each case, all that fixes the probes lies at or under the cell that $`\mathrm{st}_{r-1}`$ names, which gives (H2). For $r_1$, that cell is the round without a challenge. ∎

### Hiding

Each thing that the verifier sees has a mask of its own. The mask words cover the values sent in step 6. The last columns of each row cover its values at the opened places and the pins' points, and row 56 covers the folded row $D_1$. These two masks follow Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) (Section 4.6), which randomizes the encoding of each row and blinds the combination of the rows with a random codeword. That leaves the twelve messages $h_0$ and $h_2$ of step 7. Claims 12 to 14 put weight on the last three columns just so that fresh randomness enters these too.

**Theorem 28 (hiding for the prototype's format).** Assume (I1)–(I5) and true randomness. Then (H4) holds for every $f$ of total degree at most 2,048, with $\zeta=0$ and $s=1{,}024$. The view consists of all the clear messages, including $\mathsf{p}^{\circ}$, the 35 opened columns of trees 0 to 2 with their paths, and all of tree 3.

*Proof.* Fix $\theta$, $f$ and challenges that the prover's grinding accepts. Take $\omega_1=(Z^2,\mathsf{T}^4)$, and count $\mathsf{T}^{\circ}$ as a part of $Z$.

*Step 6.* The prover queries the recomputed gates and points of the $\gamma_b$ and of $\Gamma$, which depend only on $\theta$, $\rho$ and $\omega_1$. The mask $\mathsf{T}^4$ enters $\mathsf{T}^{\circ}$ with a nonzero coefficient, on either form of the curve, because $`r_2\notin\mathsf{V}_8`$. Given $\mathsf{T}^4$, the point $Z$ is uniform because $`\mathsf{L}'_{27}(r_2)\ne 0`$. So $(Z,\mathsf{T}^{\circ})$ is uniform. By (I4) and (I5), the masks $`m_{ck},u_B,u_A`$ enter $`\mathsf{a}_{ck},\mathsf{b},\mathsf{a}`$ respectively, each with a nonzero coefficient, and none enters an earlier value in this order. So these values are uniform given $\omega_1$.

*Columns and pins.* Now fix the data of the 50 rows other than 56, and let $U$ be their values at the 35 places and 12 points. For $i\le 60$ we have $`X_{k_d+i}=X_{k_d}X_i`$, and $`X_{k_d}=s_{10}s_{11}s_{12}`$ has no root among those 47 points. So the columns $k_d+i$ make $U$ uniform, given the last three columns. Row 56 enters $D_1$ with the factor $z_1z_2z_3\ne 0$, so outside the last three columns $D_1$ is uniform given the rest. The values of row 56 at the 47 points follow from $U$ and $D_1$, and hence so do all the pins and opened columns.

*The folding messages.* Write $h$ for the twelve messages of step 7, which pair rows of $\mathsf{A}$ with rows of $\mathsf{M}$. Claims 0 to 9 weigh only data columns, where row 56 follows from $D_1$, and claims 10 and 11 give values at the $\chi'$. So $h=h^{\circ}+h^{\bullet}$, where $h^{\circ}$ is a function of the data, $U$ and $D_1$, and $h^{\bullet}$ is the part due to claims 12 to 14. We must show that $h^{\bullet}$ and the last three words of $D_1$ are as random as the folded claim allows.

In column $k_0-e$, weigh row $\varrho$ by $w_e^{|\varrho|}$. Let $\varpi_i^e$ be the weighted sum after fold $i$, and let $d_i^e$ be that of the half $\mathsf{M}^1$ before it, with rows numbered within the half. Then

```math
\varpi_0^e=0,\qquad\varpi_i^e=\varpi_{i-1}^e+(z_i+w_e)d_i^e,\qquad\varpi_6^e=D_1[k_0-e].
```

Rows 0, 1, 2, 4, 8, 16 and 32 are all masked, so the $d_i^e$ are uniform. Put $`G_i^e=\mathsf{u}^{11+e}\prod_{j\le i}(z_j+w_e)`$, which is nonzero, and $`\hat{d}_i^e=G_{i-1}^ed_i^e`$. Then fold $i$ has

```math
h_2^{\bullet}=\sum_e\hat{d}_i^e,\qquad h_0^{\bullet}=\sum_ew_e^2\hat{d}_i^e+\sum_ew_eG_{i-1}^e\varpi_{i-1}^e.
```

The map $\hat{d}\mapsto(\sum\hat{d}^e,\sum w_e^2\hat{d}^e)$ is onto, and its kernel is spanned by $`(w_e^2)_e`$. So $h^{\bullet}$ is onto $\mathbb{K}^{12}$.

Next take two inputs with $h^{\bullet}=0$ and $d_1=\ldots=d_4=0$. In the first, $`\hat{d}_5=0`$ and $`\hat{d}_6`$ is the kernel vector. In the second, $`\hat{d}_5`$ is the kernel vector and $`\hat{d}_6`$ is solved for. The first has $\varpi_6\ne 0$, and the form $\sum_eG_5^e\varpi_6^e/(z_6+w_e)$ vanishes on it. On the second, that form is

```math
\sum_e\frac{w_e^2(z_5+w_e)^2}{z_6+w_e}=\frac{z_5^2z_6+1}{z_6^3+1}\ne 0.
```

So the 15 values $(h^{\bullet},\varpi_6)$ have rank 14. The one relation among them is that of the folded claim, in which the last $h_0$ has coefficient 1, and so $\varpi_6$ is uniform.

*The simulator.* Hence $U$ and $D_1$ are uniform, and given them $h$ is uniform on an affine space of dimension 11. By completeness this is the public one, on which $\mathsf{y}=\langle\mathsf{A},D_1\rangle$ after step 7. The simulator $`\mathcal{S}_0`$ draws all these values in that way, and runs steps 8 to 12 honestly on $D_1$. Finally, the values at a 48th point could join $U$, and nothing in the view reads them. So the first hash input of an unopened column holds eight uniform words. ∎

### The final proof

The final proof runs the same protocol with binary trees that fill each stratum. Its levels have 27 and 19 strata of $2^{16}$ points, and grind 22 and 20 bits at the places. Theorems 27 and 28 hold for it too, with $(a_0,L,D',d')$ equal to $`(113{,}396;\ 2{,}953;\ 1{,}024;\ 116)`$ and $`(23{,}848;\ 4{,}075;\ 4;\ 77)`$, and the same $\vartheta$. Its weakest round again has 128.0 bits, and $`u<2^{23}`$.

### Four children

The wider step has four sides $`c<4`$, and runs the same twelve steps with larger sizes.

| | Two children | Four children |
| --- | --- | --- |
| Groups of 112 gates | 25 | 51 |
| Grid | $`\mathsf{V}_8\times\mathsf{V}_7`$ | $`\mathsf{V}_8\times\mathsf{V}_8`$ |
| Points of the second curve; degree bound of $C_j$ | 28; 32 | 58; 64 |
| Points $\mathsf{T}^n$ with the mask; variables of $\Psi$ | 5; 56 | 9; 59 |
| Level 0: $\kappa$, $k_d$, $k_0$ | 13; 7,168; 7,232 | 14; 14,784; 14,848 |
| Rows of trees 1, 0 and 2; mask row | 0–31, 32–41, 48–55; 56 | 0–15, 16–25, 32–39; 40 |
| Coefficients of $p_2$, $P_2$, $P_3$ | 55,328; 256; 256 | 116,800; 512; 512 |
| Level 0: points in each of 35 strata; address bits | $5^6$; 14 | $2\cdot 5^6$; 15 |
| Level 1: $h$, $k$ | 4; 452 | 5; 464 |
| Grinding in steps 5, 9 and 11 | 17, 17, 8 | 18, 18, 9 |

The domain of level 0 has $a\ge 2^{15}$. The accumulators are $Z^0,\ldots,Z^3$, and count as groups 51 to 54, and the masks are $Z^4$ and $\mathsf{T}^8$. The other changes are these.

- *Weights.* Put $`\nu_{16}=\nu_1^2`$. Side $c$ has the weight $`(\nu_{15},\nu_{16})^c`$ in place of $`\nu_{15}^c`$, and $`\omega_{bj}=(\nu_5,\ldots,\nu_{13})^{8b+j}`$. In (I1), class 0 has $`i<2^{17}`$, and avoids the four numbers $2^{15}c$ as well as the $i+2^{15}c$. In claim 0 the weights are $\mathsf{v}^{k+32c}$, and $\mathsf{v}^8,\mathsf{v}^{16},\mathsf{v}^{24},\mathsf{v}^{40}$ for $k=3$. Those of claim 3 run up to $\mathsf{v}^{109}$.
- *The second curve.* It passes through $\gamma_b(r_1)$ at $w_b$ for $b\le 50$, through $`\gamma_{50}(r_1)`$ again at $`w_{51}`$, through $Z^c$ at $`w_{52+c}`$ for $`c<4`$, and through $Z^4$ at both $`w_{56}`$ and $`w_{57}`$. So a repeated point has the coefficient $`\mathsf{L}'_{50}+\mathsf{L}'_{51}`$ or $`\mathsf{L}'_{56}+\mathsf{L}'_{57}`$. The polynomial $C_j$ takes the value $`\omega_{bj}`$ at the first place of group $b$, and 0 on the rest of $`\mathsf{V}_6`$. The repetition lets a step whose inputs come in equal pairs compute $p_2$ at half the cost.
- *Positions.* Claim 2 reads $p_2[63]$, claim 7 reads $P_2[255]$, and $P_1$ sums over $`\mathsf{V}_8`$. The pins $\alpha'$ set the rows from 32 on to 0. Tree 3 holds the $D_1[32c+\varrho]$, and step 10 folds five times, so step 11 adds the claims of 9 points. Since $\mathsf{W}$ starts at row 16, $\Psi$ is multiplied by the $z$ of the first fold.
- *Step 9.* The places take 525 bits, which fills all five challenge words. So $\varsigma$ is drawn in a further round with no message [6].

The final proof has 27 strata of $2^{17}$ points and 19 of $2^{16}$, grinds 22 and 21 bits at the places, and draws $\varsigma$ with the places.

**Proposition 29 (four children).** With these changes, Theorems 27 and 28 hold for mergeable and final proofs, with $\varepsilon\le 2^{-128}$, $b=1$, $`u=u'<2^{24}-2`$, $\zeta=0$ and $s=1{,}024$.

*Proof.* For extraction, the cases run as before, and we check the counts. The $\nu^i$ with $`i<2^{17}`$ are distinct monomials in $`\nu_0,\ldots,\nu_{14}`$, of degrees at most 9, 5 and 5 in the three groups. In case (A), $`A^{*}=A+\sum_c(\nu_{15},\nu_{16})^c\delta_c`$, whose extra terms fall on the four numbers that class 0 avoids. In case (B), the sum of $`p_2^{*}`$ over $`\mathsf{V}_6`$ counts each group once, and is $`p_2^{*}[63]`$. Both $p_2$ and $`p_2^{*}`$ have degree at most $57D+63$, which is below $58D$. The seventeen powers of $\mathsf{v}$ in claim 0 are distinct and at most 100, so step 6 keeps the degree 140.

In $\Psi$, a term of claim 0 has at most 17 factors among the $\nu_i$ and $\mathsf{v}^{2^b}$. In class 0 this is the bound on $i$. In kind 3 it is $15+2$, and in the other kinds $14+3$, from the set bits of $i$ and of the power. With 18 folding values and 16 values $s_i$, the degree is at most 51, and the terms of claims 1 to 3 stay below that. So $\Psi\circ\mathsf{T}$ has degree at most $8\cdot 51=408$, and fits $P_3$. Pins of level 0 have degree below $2^{20}$.

The errors before grinding, times $q$, thus change to $9L$ for the first challenge, $2^{39}L^2/q$ in step 2 and $58D$ in step 5. In step 9 of a mergeable proof the two terms fall in separate rounds. Take $\vartheta=2^{-126.7}$ and $2^{-131}$, and the following values of $(a_0,L,D',d')$.

| | Level 0 | Level 1 |
| --- | --- | --- |
| Mergeable | 127,618; 2,599; 8,192; 134 | 8,694; 3,841; 4; 10 |
| Final | 229,792; 2,907; 8,192; 433 | 24,161; 4,079; 4; 77 |

[The script](../../code/recursion/low-degree-oracle-pcd/costs/round_errors.py) then [gives](../../code/recursion/low-degree-oracle-pcd/costs/round_errors.out) every round at least 128 bits. The probes are the 5,716 gates and accumulators of each listed array, or the 11,593,783 points at $r_1$, so $u=5{,}716L$.

For hiding, the first 56 points $w_a$ come in pairs that differ by 1, so their vanishing polynomial has the same nonzero value at $`w_{56}`$ and $`w_{57}=w_{56}+1`$. Hence $`\mathsf{L}'_{56}+\mathsf{L}'_{57}`$ is a nonzero multiple of it, which has no root outside $`\mathsf{V}_8`$, and $Z$ is uniform. There are 34 rows besides the mask row. Here $`X_{k_d}=s_6s_7s_8s_{11}s_{12}s_{13}`$, whose roots lie in $`\mathsf{V}_{14}`$ and so avoid the places and the pins' points. Row 40 enters $D_1$ with the factor $z_1z_3\ne 0$. Rows 0, 1, 2, 4, 8, 16 and 32 are again masked, level 0 still has six folds, and the first hash input of a column still holds eight rows other than the mask row. The rest of the proof of Theorem 28 is unchanged. ∎

### What we assume

**Assumption (the implementation).**

- (a) The prototype's prover and verifier run this protocol, for both mergeable and final proofs and for two or four children, under the compiler of Section 2, with each type occurring once under a cell, and with one of the two steps alone under $f$.
- (b) Its index has (I1)–(I5).
- (c) Its index meets (H3). That is, if $\mathsf{W}$ passes (D) and (A), then $o\ne\bot$, the predicate $\Phi$ holds with its calls answered by gates in App, and unflagged inputs are $\bot$. On each side with kind 1 flagged, $\mathcal{V}$ accepts the child under idx when its queries are answered by gates (with $j_b=8$ where they draw challenges), its $(Z,v)$ by $(Z^c,v^c)$, and its two values of $\Psi$ by two of the $(\mathsf{T}^n,\mathsf{p}^n)$. Conversely, honest inputs over accepted children give a good $\mathsf{W}$.

With Theorems 27 and 28, this gives the prototype's fit of Section 5 for true randomness. With Proposition 29 it gives the same for four children, with $`u<2^{24}`$, which moves no figure in bits. Mergeable and final proofs have disjoint types, but the steps with two and with four children share theirs, so a ledger that runs both steps is not covered.

The code computes idx by hashing the index under $f$. No path is opened under it, so it is plain data, and these queries count once in $T$. The prototype hashes its masks and the nonce of $\xi_1$ from 512 fresh bits, its inputs and a key from its caller (Remark 9). It verifies each proof that it makes, and returns none if the check fails. It erases its memory only in part, so a later leak of memory is not covered.

For two children, [a program](../../code/quantum-proofs/quantum-query-pcd/prototype/recursion.cpp) [checks](../../code/quantum-proofs/quantum-query-pcd/prototype/recursion.out) (I1)–(I5) on the index, and checks that each side holds every equation, call and claim of the verifier's list of operations. It runs as compiled code, which we trust. Section 6 of [the quantum companion](../quantum-proofs/quantum-query-pcd.md) derives (H3) from these checks, for that list and with $\Phi$ taken as what the other equations and gates impose. For four children we have no such program or derivation, so (b) and (c) rest on tests alone. [A layout check](../../code/recursion/low-degree-oracle-pcd/checks/layout.out) compares the index with the circuit's list of operations on random words, and the step [refuses dishonest proofs](../../code/recursion/low-degree-oracle-pcd/node/four_cheats.out).

The rest of our evidence is [a set of tests](../../code/recursion/low-degree-oracle-pcd). The prototype [merges 32 signed payments](../../code/recursion/low-degree-oracle-pcd/node/payments.out) to depth 5, and builds [a chain of 12 steps](../../code/recursion/low-degree-oracle-pcd/node/chain.out) and [a full tree of depth 8](../../code/recursion/low-degree-oracle-pcd/node/tree.out). It refuses dishonest proofs built against each family of its checks, both [mergeable](../../code/recursion/low-degree-oracle-pcd/node/cheats.out) and [final](../../code/recursion/low-degree-oracle-pcd/node/final_cheats.out), and against [single checks of payments](../../code/recursion/low-degree-oracle-pcd/node/single_checks.out). [A second verifier](../../code/recursion/low-degree-oracle-pcd/checks/plain_verifier.out), which shares no code with the prover, accepts its honest proofs with two children. [An extractor](../../code/recursion/low-degree-oracle-pcd/node/extractor.out) that reads only cube queries recovers witnesses to depth 10. For hiding, [a rank computation](../../code/recursion/low-degree-oracle-pcd/checks/layout.out) on the masks of the four-child format finds only the linear relations that the verifier itself checks.
