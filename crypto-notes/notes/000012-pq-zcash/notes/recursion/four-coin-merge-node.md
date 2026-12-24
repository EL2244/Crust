# Exact extraction over Module-SIS, and a merge proof with four challenges

Tachyon merges proofs to any depth by *folding* commitments, that is, by taking random linear combinations of them ([Chapter 7](../../07-recursion.md)). A Module-SIS commitment $U=As$ is linear too, and folds just as easily. But it binds only short vectors $s$, and that makes it much harder to show that whoever made a merged proof knows what went into it. This page gives four tools for that task, and then builds a merge proof as a worked example.

## Why extraction is hard

Take the smallest fold. A prover has committed to two short vectors, its *columns*, as $U_1=As_1$ and $U_2=As_2$ modulo $q$. It receives short challenges $c_1,c_2$ and responds with $z=c_1s_1+c_2s_2$. The verifier checks that $Az=c_1U_1+c_2U_2$ and that $z$ has norm at most $B$. To extract the first column, we rewind the prover, change $c_1$, and divide:

```math
W=\frac{z-z'}{c_1-c_1'}\pmod q.
```

Then $AW=U_1$, and for an honest prover $W=s_1$. In general, though, we know only that $W$ is a fraction with a short numerator and denominator. Its coefficients modulo $q$ may be huge. If the column was meant to hold the response of an earlier fold, then we have not recovered a response that the earlier verifier would accept. We want extraction to be *exact*: it should give an integer vector that meets the stated bound, so that the next step can start on the same terms.

Fractions cost us a second time. To show that a prover cannot open $U_1$ to two different fractions, one cross-multiplies them. This gives a Module-SIS solution of norm up to $8\Omega B$, where $\Omega$ is the most by which a challenge can stretch a vector. We call this norm the *radius*. A larger radius needs longer commitments.

The last difficulty is depth. Once a proof has been merged, its response is thrown away, and the extractor must recover it by rewinding the parent. It must do so again each time that it rewinds the child. So the number of runs is multiplied at every level.

## Four tools

**A shortness test (Section A).** Multiply the entries of a vector by products of random binary polynomials, and add up the results without reducing their degree. One large entry almost certainly makes the sum large, whatever the modulus. With two factors, of 213 and 134 bits, a scalar entry of more than four times the threshold gets through with probability at most $2^{-133.59}$.

**A pin (Section B).** Right after the commitments, ask for one random linear function of each column. This early answer, the *pin*, singles out one fraction, so that the reduction can compare responses and never cross-multiplies. The radius falls from $8\Omega B$ to $2B$. We prove this for a single fold. Under Fiat–Shamir our reduction is looser than the usual one, and keeps about a third of the bits of hardness in place of a half.

**Chained digits (Section C).** To keep norms from growing, a response is split into a high and a low digit before it is folded again. The low digit of one response can double as the high digit of the next. Then $f$ responses need $f+1$ columns and one new commitment, in place of $2f$ and $f$.

**A symbol (Section D).** When a proof is merged, publish one random linear combination of what is thrown away, its *symbol*. The extractor can then decode the lost proof from the symbols that appear in reruns, without extracting any of its ancestors. Under its four hypotheses, Theorem 4 adds up the errors in a tree, and with the weights of Lemma 8 the reduction's number of runs for one path grows linearly with its depth.

## The worked example

Sections E to G build a *merge proof*, a proof that verifies two others of its own kind. It uses the shortness test and, optionally, symbols.

The prover sends four messages and a response, which together form the proof's *body*. The messages are hashed by Module-SIS into four *digests*, and a random oracle derives the four challenges from those. The digests stay on chain. For every merge, validators recompute the challenges outside any circuit, and combine them with the statement into a list of public coefficients. What remains is an algebraic check of the body against these public values, and a parent proves it. The parent's columns hold the bodies of both children, and also a witness for a statement of its own, its *payload*. The children's bodies are then dropped, and their digests join the proof's *history*.

Theorem 6 extracts the payloads from an accepted tree of such merges, up to a fixed cap on its depth. They come out as exact integer vectors, and the radius is $2^{22.35}$ whatever the cap. The tree may repeat subtrees. It may also have *cuts*, where a subtree has been dropped and nothing more is claimed about it.

Here are the costs of [our prover and verifier](../../code/recursion/four-coin-merge-node/README.md) for the layout of Section F, which Theorems 5 and 6 cover. The times are medians on one core, without symbols. Section H has the details.

| Quantity | Value |
|-|-|
| Mergeable proof, without its history | 115 kB, or up to 120 kB at the norm caps |
| Payload | 1.25 kB |
| On chain per merge, without its public input | 1.44 kB, plus 640 bytes per child with symbols |
| Left by a cut | 11 kB |
| Merging, with decoding and checks of both inputs | 19 ms |
| Validating, per merge in the history | 0.83 ms |

To count bits of security, we assume that time $t$ solves our Module-SIS instances with probability at most $t/2^{186}$. That is the classical core-SVP cost at block size 638, the SIS estimate for ML-DSA-65, which is the target for our matrices. On this page, "$`b`$ bits" means that our bound on failure reaches 1 when the attacker has $2^b$ time and queries. Our reduction reruns the attacker for each of its queries, which squares the work. So the bound always gives fewer than half of the 186 bits. For the extraction of one chosen payload, it gives these:

| Depth | 10 | 20 | 1,024 |
|-|-|-|-|
| Bits without symbols | 75.8 | 62.9 | none |
| Bits with symbols | 80.9 | 80.4 | 77.6 |

The example has clear limits. A merge leaves more bytes on chain than its payload, so at these parameters it would be shorter to publish the payloads. The proof is not zero-knowledge: its response and symbols leak the witness. The children must be proofs of this same kind, and anyone can push a proof toward the depth cap by merging it again. Anyone can also cut, and a payload's statement never reads a child's. So the result is a mergeable proof of knowledge for a batch of separate statements, which is less than the accumulation that Tachyon uses.

Verification is also linear in the history. Tachyon's merges leave nothing on chain and cost validators nothing. There [a wallet's proof takes 6.2 kB](../../code/shared/tachyon-sizes/README.md), and an aggregator's takes 145 MB for as long as it can be merged again. Hash-based recursion keeps no history either. The form in Appendix C of [the study of releasing and absorbing proofs](release-then-absorb.md) merges two proofs into 115 kB in about 0.3 s, on the same processor. Our proof is longer as soon as it has any history, and our merge is faster only while the merger has fewer than about 340 earlier merges left to validate.

We build on a good deal of lattice work. In LaBRADOR, [Beullens and Seiler](https://eprint.iacr.org/2022/1341) commit to a prover's messages, derive the challenges outside the circuit, and prove the verifier's check one level up, along a chain. [Chen](https://eprint.iacr.org/2025/1905)'s Symphony does so at depth two, and we do so along a tree. [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) prove an exact norm by an inner product, once a projection has ruled out wraparound. [Zhang, Chow, Gao and Xiao](https://eprint.iacr.org/2025/1903) bring exact norms to polynomial commitments, and [Osadnik](https://eprint.iacr.org/2026/721) brings them to folding. Other lattice folds are LatticeFold+ by [Boneh and Chen](https://eprint.iacr.org/2025/247), Neo by [Nguyen and Setty](https://eprint.iacr.org/2026/242), and ProtogaLattice by [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/1317).

## Setting

Our proofs cover classical attackers, and the random oracle stays outside every relation that is proved. Letters introduced in a section, lemma or proof are local to it, and $\mathrm{e}$ is Euler's number.

**Lean.** [The Lean files](../../lean/recursion/four-coin-merge-node/README.md) prove the counting and algebra of the four tools, on finite probability spaces, and each Lean theorem is cited at the result it formalizes. Because the files do not formalize oracles or forks, Theorems 3 and 6, Theorem 5 as a whole, and Lemmas 9 to 11 are proved by hand.

**Module-SIS.** Let $R$ be a power-of-two cyclotomic ring, $R_q=R/qR$, and $\Vert\cdot\Vert$ the Euclidean norm of all coefficients. For a uniform matrix $A$ over $R_q$ and a radius $`\rho<q`$, a *$`\rho`$-solution* is a vector $x$ over $R$ with $Ax=0$ modulo $q$ and $`0<\Vert x\Vert\le\rho`$.

A *key* is a sample of all the matrices. A search problem on the key has *level* $\mathcal{W}$ if every algorithm that always stops within time $t$ solves it with probability at most $t/\mathcal{W}$, over the key and its own randomness. If a solution of any of several problems counts, the values $1/\mathcal{W}$ add. Whether something is a solution depends only on the key, and can be checked efficiently.

**Rewinding.** A *fork* is a prefix of a run that ends at a fresh oracle query, possibly with some independent blocks of the answer fixed. A *continuation* of the fork draws the rest of the run afresh.

We count reruns by Wald's identity. Make independent, identically distributed trials, each with a cost $X\ge 0$, until one falls in a set of probability $p>0$. The expected total cost is $\mathbb{E}[X]/p$, and the last trial is distributed as a trial conditioned on the set. So if such a loop is entered only with probability $p$, it costs one trial on average, however small $p$ is.

## A. The shortness test

Suppose that a prover is bound to residues $s_i$ modulo $q$, and we want to see that they are all small. The familiar test asks for random subset sums of them, and checks that each sum has size at most $\eta$. If some $s_i$ exceeds $2\eta$, then the sums with and without it cannot both pass. So $D$ sums all pass with probability at most $2^{-D}$. [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759) use this test in their amortized proofs of shortness. We can write the $D$ sums as the coefficients of one polynomial $y=\sum_ia_is_i$, where each $a_i$ is a random polynomial in $Z$ with coefficients 0 and 1.

That takes a fresh polynomial for every entry. Instead, arrange the entries in an $n\times n$ grid and ask for

```math
y=\sum_{i,j}a_i\,b_j\,s_{ij}.
```

Now $2n$ polynomials serve $n^2$ entries. We call the $a_i$ and the $b_j$ two *layers*.

This form also suits a fold. The verifier, who does not have the entries, checks $y$ at one random point $\theta$, where the weights $a_i(\theta)b_j(\theta)$ form a matrix of rank one. If $i$ indexes the fold's columns, then every column is read by the same linear form $`\sum_jb_j(\theta)s_{ij}`$. The prover sends its value on each column, and the verifier checks them all at once by applying that form to the response $z$.

Why should this still catch a large entry $s$? Suppose that the test passes for two values of its $a_i$ and two of its $b_j$, in all four combinations. Subtracting twice cancels every other entry, and leaves $(a_i-a_i')(b_j-b_j')s$, of size at most $4\eta$. For example, this might be

```math
(1-Z)(Z+Z^2)\,s=sZ-sZ^3.
```

Because we never reduce in $Z$, the lowest term of such a product always has coefficient $\pm s$. So $s$ has size at most $4\eta$. Nothing was divided modulo $q$, which is why the modulus does not matter. We call the factor 4 the *slack*.

The entries may themselves be polynomials. Their coefficients are then recovered one at a time from the bottom, with a bound that grows at each step. [Damgård, Pastro, Smart and Zakarias](https://eprint.iacr.org/2011/535) use one layer of this kind in their proof of plaintext knowledge. We can equally work down from the top, and so need only go halfway from each end.

### The test in general

Let $\mathbb{G}$ be an abelian group with a *size* $|\cdot|\ge 0$ that has $|0|=0$, $|-g|=|g|$ and $|g+g'|\le|g|+|g'|$. Our main example is $`\mathbb{Z}_q^4`$ with the largest absolute centered residue, for any integer $q$. The size of a polynomial in $\mathbb{G}[Z]$ is the largest size of a coefficient. Integer polynomials act on $\mathbb{G}[Z]$ by multiplication.

Fix $u\ge 1$ layers, where layer $l$ has $n_l$ polynomials of degree below $D_l$. The *entries* $s_i\in\mathbb{G}[Z]$ have degree below $m_0$, and are indexed by $i=(i_1,\ldots,i_u)$ with $`i_l<n_l`$. After the entries are fixed, the verifier draws the challenges

```math
a_{l,i}=\sum_{t<D_l}\epsilon_{l,i,t}\beta_{l,i,t}Z^t.
```

The bits $\beta$ are uniform and independent. The signs $\epsilon=\pm 1$ may have any distribution that is independent of the bits. They are there to keep an honest output short. The output is $`y=\sum_ia_{1,i_1}\cdots a_{u,i_u}s_i`$, and the test passes if $|y|\le\eta$. At any point $\theta$ of a ring acting on $\mathbb{G}$, the weight of $s_i(\theta)$ in $y(\theta)$ is $`a_{1,i_1}(\theta)\cdots a_{u,i_u}(\theta)`$, so the weights form a tensor of rank one. If $\mathbb{G}$ is a vector space over a finite field $K$, then a wrong output of degree at most $d=\sum_lD_l-u+m_0-1$ agrees with the true one at a uniform $\theta\in K$ with probability at most $d/|K|$. This error adds to that of the test, so the check at one point needs a large field. Section E has $d=352$ and $|K|=q^4$.

The difference of two challenges with the same signs is *ternary*: its coefficients lie in $`\{-1,0,1\}`$. The cost of dividing by $u$ such differences is measured by

```math
c_j^{(u)}=\sum_{i\le j}[Z^i]\Big(\frac{1-Z}{1-2Z}\Big)^u,
```

where $[Z^i]$ takes a coefficient of the power series. For example, $c_0^{(u)}=1$ and $c_j^{(1)}=2^j$.

**Lemma 1 (solving from both ends).** Let $\Delta$ be a product of $u$ nonzero ternary polynomials. Let $w\in\mathbb{G}[Z]$ have degree below $m$, and suppose that $|\Delta w|\le E$. Then the coefficients of $Z^j$ and of $Z^{m-1-j}$ in $w$ have size at most $c_j^{(u)}E$.

*Proof.* A nonzero ternary polynomial is $\pm Z^v(1-g)$ with $g$ ternary and $g(0)=0$. Signs and powers of $Z$ do not change sizes, so drop them. The series $1/(1-g)=\sum_ig^i$ has integer coefficients, bounded in absolute value by those of $\sum_i(Z/(1-Z))^i=(1-Z)/(1-2Z)$. Write $w=\Delta^{-1}(\Delta w)$ in power series over $\mathbb{G}$. Coefficient $j$ of $w$ is then an integer combination of coefficients of $\Delta w$, with absolute weights that sum to at most $c_j^{(u)}$. For the top end, reverse $w$ at formal degree $m-1$, and each factor at its own degree. ∎

**Theorem 1 (shortness test).** Let $h=\lceil m_0/2\rceil$, and define

```math
p_0=0,\qquad p_l=2^{-D_l}+\frac{1}{2}\Big(\frac{3}{2}\Big)^{D_l}p_{l-1}.
```

- (a) If some entry has $`|s_{i^{*}}|>2^uc_{h-1}^{(u)}\eta`$, then the test passes with probability at most $p_u$.
- (b) Let $u=2$, $m_0=1$ and $1\le g\le D_2/2$. If some entry has $`|s_{i^{*}}|>2^{g+1}\eta`$, then the test passes with probability at most $`2^{-D_1}+2^{-D_2}+\frac{1}{2}\,3^{D_2-2g}\,2^{-D_1-D_2}`$.

*Proof.* Fix the signs.

(a) We remove one layer at a time. Let $y_l$ be the sum of $`a_{1,i_1}\cdots a_{l,i_l}s_i`$ over all $i$ that agree with $`i^{*}`$ in the layers above $l$, so that $`y_0=s_{i^{*}}`$ and $y_u=y$. We claim that, for every fixed product $\Delta$ of $u-l$ nonzero ternary polynomials,

```math
\Pr\big[|\Delta y_l|\le 2^{u-l}\eta\big]\le p_l.
```

For $l=0$ the event is empty by Lemma 1, since every coefficient is within $h-1$ places of an end and $c_j^{(u)}$ grows with $j$.

Let $l\ge 1$ and $`b=a_{l,i_l^{*}}`$. Then $`y_l=by_{l-1}+r`$, where $`y_{l-1}`$ depends only on lower layers and $r$ does not depend on $b$. Fix all the bits except those of $b$. Suppose that $N$ values of $b$ put us in the event, and let $b_0$ be the one with the lexicographically least bits. The other $N-1$ give distinct nonzero ternary differences $\delta=b-b_0$ with $`|\Delta\delta y_{l-1}|\le 2^{u-l+1}\eta`$. By the choice of $b_0$, the lowest nonzero coefficient of $\delta$, at $Z^t$ say, equals the sign $`\epsilon_{l,i_l^{*},t}`$. So $\delta$ lies in a fixed set of $(3^{D_l}-1)/2$ polynomials. Applying the claim for $l-1$ to each of them gives $`\mathbb{E}N\le 1+\frac{1}{2}3^{D_l}p_{l-1}`$. Divide by $2^{D_l}$.

(b) Fix all the challenges except $`a=a_{1,i_1^{*}}`$ and $`b=a_{2,i_2^{*}}`$, and put $`s=s_{i^{*}}`$. Then $y=sab+av+bv'+v''$ for fixed $v,v',v''$ with $`\deg v<D_2`$. We count the passing pairs $(a,b)$.

The $b$ with at most one passing $a$ give at most $2^{D_2}$ pairs. If $b$ has two, then their difference $\delta$ has $|\delta(sb+v)|\le 2\eta$. By Lemma 1, the $g$ lowest and $g$ highest coefficients of $sb+v$ then have size at most $2^g\eta$. Two such $b$ that differed at one of these places would give $|s|\le 2^{g+1}\eta$. So they all lie in one subcube of dimension $D_2-2g$.

For each $a$, subtract the least passing $b$ of that subcube from the other passing ones. As in (a), the differences $\delta'$ lie in a fixed set of at most $\frac{1}{2}3^{D_2-2g}$ elements, and each has $|\delta'(sa+v')|\le 2\eta$. If one $\delta'$ arose for both $a$ and $a'\ne a$, then $|\delta'(a-a')s|\le 4\eta$, and Lemma 1 would give $|s|\le 4\eta$. So each arises at most once, and the subcube gives at most $2^{D_1}+\frac{1}{2}3^{D_2-2g}$ pairs. ∎

For honest entries, random signs make the cross terms cancel on average. One sign per polynomial and one per power of $Z$ in each layer are enough.

**Lemma 2 (energy).** Let $\mathbb{G}=\mathbb{Z}^e$ and $`\epsilon_{l,i,t}=\epsilon_{l,i}\epsilon'_{l,t}`$, with all $`\epsilon_{l,i},\epsilon'_{l,t}`$ uniform and independent. Then

```math
\mathbb{E}\Vert y\Vert^2=\sum_i\Vert s_i\Vert^2\prod_l\frac{D_l}{2}.
```

*Proof.* A cross term $i\ne i'$ is odd in $`\epsilon_{l,i_l}`$ for a layer with $`i_l\ne i'_l`$, so its mean is 0. For $w$ independent of layer $l$, the cross terms $t\ne t'$ of $`\Vert a_{l,i}w\Vert^2`$ are odd in $`\epsilon'_{l,t}`$, and the squares give $D_l\Vert w\Vert^2/2$. Apply this layer by layer. ∎

Lean proves Lemma 1 (`fact_low`, `fact_high`) and both parts of Theorem 1 for any group and size, with signs from any finite distribution that is independent of the bits (`big_entry_pass_rand`, `two_layer_pass_rand`). A counterexample shows that this independence is needed (`signs_must_be_independent`). It proves Lemma 2 with any norm-preserving map in place of multiplication by $Z$ (`moment`).

### Choosing the degrees

A single nonzero entry passes whenever one of its factors is 0, so the error is at least $2^{-D_l}$ for every layer (`coin_pass_single` in Lean). Part (a) asks for more: to pay for its union bound, each layer needs about 1.6 times the degree of the next. Part (b) allows equal degrees, in return for much more slack. [We compute](../../code/recursion/four-coin-merge-node/tools.py) these examples.

| Part | Degrees $D_l$ | Error | Slack at $m_0=1$ | At $m_0=8$ | At $m_0=16$ |
|-|-|-|-|-|-|
| (a) | 213, 134 | $2^{-133.59}$ | 4 | 80 | 2,304 |
| (a) | 415, 262 | $2^{-261.3}$ | 4 | 80 | 2,304 |
| (a) | 337, 213, 134 | $2^{-133.3}$ | 8 | 304 | 13,568 |
| (b), $g=25$ | 134, 134 | $2^{-132.8}$ | $2^{26}$ | | |

In $`\mathbb{Z}_q^4`$ no entry exceeds $q/2$, hence the last row says something only if $`q>2^{27}\eta`$. At the modulus of Section E this caps $\eta$ at about $2^{13}$, far below the threshold $2^{24.56}$ of the merge proof.

With the signs of Lemma 2, the challenges take $\sum_l((D_l+1)n_l+D_l)$ bits. The output has $\sum_lD_l-u+m_0$ coefficients in $\mathbb{G}$, however many entries there are.

The merge proof uses the first row at $m_0=8$. Its threshold $\eta$ must leave room for honest outputs, and the resulting bound $80\eta=2^{30.9}$ is about $2^{18}$ times the Euclidean norm of all the columns. So the test is only approximate. That is enough to rule out wraparound modulo $q$, after which Section F gets exact norms from an inner product.

Other structured projections are close to ours. [Geng and Plançon](https://eprint.iacr.org/2026/2146) prove the same slack $2^u$ for scalar entries, in their Theorem 2, using tensor trains; Section H compares the costs. [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) give projections that keep a tensor structure, and [Osadnik](https://eprint.iacr.org/2026/1809) gives layered ones whose image is short enough to send. [Note 000005](../../../000005-pq-voprf/README.md) proves shortness by a dense ternary projection with a mask, which bounds the Euclidean norm. The mask limits what the projection shows of the vector, and that note absorbs the rest by smoothing or by a Rényi argument in place of rejection.

## B. A pin that lowers the radius to $2B$

Here is where the usual radius comes from. Suppose that two extractions give different fractions $\bar{z}/\bar{c}$ and $\bar{z}'/\bar{c}'$ for one commitment, where a bar marks a difference of two responses or two challenges. Then $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is a solution. Each of its two terms has norm at most $2\Omega\cdot 2B$, where $\Omega$ bounds the operator norm of a challenge. [Wang and Fu](https://eprint.iacr.org/2026/1962) study how much can be saved by comparing extractions before clearing their denominators.

Two responses to the *same* challenge need no cross-multiplication. If they differ, their difference is already a solution, of norm at most $2B$. So a prover that cannot find such solutions behaves, once it has sent its commitments, as if it had a fixed table with one response for each challenge.

The table need not be linear in the challenge. Different pairs of entries may give different fractions, and a prover might hope to choose among them after seeing how the verifier will test its columns. The pin takes that choice away. Before drawing any test, the verifier asks for a random linear function of each column. Different fractions almost never have the same value under it, so the answer all but determines the fraction. An out-of-domain sample picks one codeword from a list in the same way, as in STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390).

### The protocol

Fix a finite set of challenges $C\subset R$, a number $k$ of columns in $R^n$, the matrix $A$, and a bound $B$ with $`2B<q`$. Let

```math
\mu=\max_{c\in C}\Pr_{c'}[c-c'\text{ is not a unit of }R_q]
```

for uniform $c'\in C$, with $c'=c$ included. A *slope* is a fraction $(z-z')/(c-c')\in R_q^n$, where $z,z'$ are integral vectors of norm at most $B$, and $c,c'\in C$ differ by a unit.

1. **Commit.** The prover sends all the commitments $U_1,\ldots,U_k$, a commitment $U_0$ to a mask (possibly 0), and whatever defines a relation $\mathrm{Rel}$ on $(R_q^n)^k$.
2. **Pin.** The verifier draws an $R_q$-linear *pin map* $\varphi:R_q^n\to S$, and the prover sends the pins $F_1,\ldots,F_k\in S$. We require that any two distinct slopes have the same image with probability at most $\delta$.
3. **Middle.** A public-coin *middle* protocol, such as a sumcheck, reduces $\mathrm{Rel}$ to linear claims. It ends with an $R_q$-linear map $E$, values $V_1,\ldots,V_k$ and a verdict. We require that it has error $e$: for every family $W\notin\mathrm{Rel}$ of slopes with $AW_j=U_j$, fixed before its first challenge, it accepts with all $V_j=EW_j$ with probability at most $e$. The mask's values $F_0,V_0$ are sent at any time before step 4, and the middle does not read them.
4. **Fold.** The verifier draws $c$ uniformly from $C^k$, and the prover sends an integral $z$. With $c_0=1$, the verifier checks the verdict and

```math
\Vert z\Vert\le B,\qquad Az=\sum_jc_jU_j,\qquad\varphi(z)=\sum_jc_jF_j,\qquad Ez=\sum_jc_jV_j.
```

The extractor changes one challenge at a time, as in the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846). It runs the prover. If the run accepts, then for each $j\ge 1$ it redraws $c_j$, and the prover's later randomness, until a run accepts with some $`(c'_j,z')`$. It puts $`W_j=(z-z')/(c_j-c'_j)`$. By linearity $AW_j=U_j$, $\varphi(W_j)=F_j$ and $EW_j=V_j$. The extractor *fails* if the first run accepts, and either some difference is not a unit or $W\notin\mathrm{Rel}$.

### Why the pin works

A *table* assigns to some of the $c\in C^k$ an integral $`z^{*}(c)`$ of norm at most $B$ with $`Az^{*}(c)=\sum_jc_jU_j`$. Fix a column $j$, and write $`c_{-j}`$ for the other challenges. An *edge* is a triple $`(c_{-j},c_j,c'_j)`$ for which $`c_j-c'_j`$ is a unit and both table entries are defined. So each edge has a slope. The *mass* of a set of edges is its share of all triples.

For $F\in S$, the *pinned slope* $`\mathrm{Pin}_j(\varphi,F)`$ is the slope with the largest mass of edges among those with image $F$, with ties broken by a fixed rule. An edge is *stray* if its slope has image $F$ but is not the pinned slope. Stray edges can be common only if $\varphi$ often confuses slopes. To measure that, let $\gamma_j(\varphi)$ be the mass of the pairs of edges that have distinct slopes with the same image under $\varphi$.

**Lemma 3 (redrawing one challenge).**

- (a) If $\varphi$ is independent of the table, then $\mathbb{E}\gamma_j\le\delta$.
- (b) Fix a table, $\varphi$, $F$ and acceptance probabilities $\mathsf{a}(c)\in[0,1]$. Draw $c$ uniformly and accept with probability $\mathsf{a}(c)$. On acceptance, redraw $c_j$ until a second point is accepted. Then the expected number of redraws is at most 1, and the accepted second point has the same sub-probability distribution as the accepted first point. The pair has a non-unit difference with probability at most $\mu$, and is a stray edge with probability at most $\gamma_j(\varphi)^{1/4}$.

*Proof.* (a) Exchange the expectation with the sum over pairs.

(b) Fix $`c_{-j}`$, and let $\bar{\mathsf{a}}$ be the mean of $\mathsf{a}$ over $c_j$. The loop is entered with probability $\bar{\mathsf{a}}$, and then takes $1/\bar{\mathsf{a}}$ trials on average. The pair has density $\mathsf{a}(c)\mathsf{a}(c')/\bar{\mathsf{a}}$ against the uniform distribution on $C^2$, and this is symmetric. Non-unit pairs therefore have probability at most $`\mathbb{E}_c[\mathsf{a}(c)]\mu/\bar{\mathsf{a}}=\mu`$.

If stray edges are a share $b$ of the pairs at this $`c_{-j}`$, their probability is at most $\min(\bar{\mathsf{a}},b/\bar{\mathsf{a}})\le\sqrt{b}$. By Jensen's inequality the mean over $`c_{-j}`$ is at most $\sqrt{r}$, where $r$ is the total stray mass. Let $m_1\ge m_2\ge\ldots$ be the edge masses of the slopes with image $F$, and $M$ their sum, so that $r=M-m_1$. Then

```math
\gamma_j\ge M^2-\sum_im_i^2\ge M(M-m_1)\ge r^2,
```

and so $\sqrt{r}\le\gamma_j^{1/4}$. ∎

**Theorem 2 (interactive).** The extractor makes at most $k+1$ runs in expectation. It fails with probability at most

```math
e+k\mu+k\delta^{1/4}+(k+1)n_0,
```

where $n_0$ is the probability that a reduction with at most 2 expected runs finds a $2B$-solution for $A$.

*Proof.* Fix the prover's state after step 1, and let $p(c)$ be the probability of acceptance given the last challenge $c$. For each $c$ with $p(c)>0$, draw $`z^{*}(c)`$ from the distribution of $z$ given acceptance and $c$, independently of everything else. This is a table, and it is independent of the pin map of the real run.

The reduction runs the prover and, on acceptance, reruns steps 2 to 4 with the same $c$ until a run accepts. The reruns cost $`\mathbb{E}_c\,p(c)/p(c)\le 1`$, and they sample $`z^{*}(c)`$. The difference $`z-z^{*}(c)`$ lies in the kernel of $A$ and has norm at most $2B$. So $`n_0=\Pr[\text{accept},z\ne z^{*}(c)]`$, which is the probability that the first response is off the table.

By Lemma 3(b), applied to a point together with its response, each of the $k$ second responses is also off the table with probability $n_0$. So except with probability $(k+1)n_0+k\mu$, each $W_j$ is the slope of an edge and has image $F_j$. Everything before step 4 is independent of $c$, so that edge is stray with probability at most $\mathbb{E}\gamma_j^{1/4}\le\delta^{1/4}$.

In the remaining case, every $W_j$ is $`\mathrm{Pin}_j(\varphi,F_j)`$. The pinned slopes are functions of the table, $\varphi$ and the pins, so they are fixed before the middle's first challenge. They pass the middle while lying outside $\mathrm{Rel}$ with probability at most $e$. Average over the state. ∎

The reduction runs in expected time, while a level speaks of strict time. Suppose that finding a $2B$-solution has level $\mathcal{W}$, and that a run takes time at most $T$. The bound holds for each key, so on average over keys, Lemma 7 of Section D with $\mathsf{Z}=k+1$ replaces the term $(k+1)n_0$ by $2\sqrt{2(k+1)T/\mathcal{W}}$. At $k=10$ and $\mathcal{W}=2^{186}$ that is $2^{-89.8}\sqrt{T}$.

The theorem gives one family $W$ for each fold. It does not bind a commitment across different folds. It also needs every commitment to come before the pin map, since a later one would change $\sum_jc_jU_j$ between reruns.

Lean proves the bound of Theorem 2 for one state of the prover after step 1, whose randomness is drawn before step 4 (`slope_fourthRoot`). The errors $\mu$, $\delta$ and $e$ are hypotheses. The bounds $B$ and $2B$ are any two predicates such that a difference of vectors that satisfy the first satisfies the second, as the Euclidean bounds do (`Short.sub`). Lean also counts the runs of the extractor and of the reduction, at $1/p$ for a loop that waits for an event of probability $p$ (`runs_ext`, `runs_red`).

### Under Fiat–Shamir

Now take one fold whose messages and response are in the clear. Each challenge is a random oracle's answer to the parameters, the round number and all earlier messages. We wrap the prover so that it asks the queries for a transcript's earlier rounds first. A run takes time $T$, and makes at most $Q$ fresh queries for each round.

We need the middle to be sound round by round. That is, its rounds have fixed errors $e_i$ that sum to at most $e$. For each $W$ as in step 3, round $i$ has a set of challenges $`\mathrm{Bad}_i`$ of density at most $e_i$, which depends on $W$ and on the transcript before that challenge. If the middle accepts with all $V_j=EW_j$, then some challenge lies in its set.

The extractor forks at the last query of the prover's output. It redraws $c_j$ until a continuation is accepted with that same last query. The reduction has a harder task. It needs a second response to the same $c$, but cannot tell which query a rerun will use for its output. It has to guess, and that costs a second factor of $Q$.

**Theorem 3 (Fiat–Shamir).** The extractor makes at most $1+kQ$ runs in expectation. If finding a $2B$-solution has level $\mathcal{W}$, then the extractor fails with probability at most

```math
Q(e+k\mu+2k\delta^{1/5})+2\sqrt{(k+1)(1+Q^2)T/\mathcal{W}}.
```

*Proof.* Fix the key. The probabilities of the forks of one round sum to at most $Q$. For a fork $s_1$ at a first-round query, let $P(c)$ be the probability that a continuation is accepted, extends this query and has last challenge $c$. For each $s_1$, draw a table $`z^{*}(s_1,\cdot)`$ from the distributions of $z$ conditioned on these events, independently of the run.

To sample $`z^{*}(s_1,c)`$, the reduction repeats the following trial. It draws $t$ uniformly from $1,\ldots,Q$, continues from $s_1$, and answers the $t$-th later fresh last-round query by $c$. It stops if the output is accepted, extends the query of $s_1$, and has this $t$-th query as its last. In a real continuation the $t$-th answer is uniform, and may be drawn in advance. So a trial stops with response $z$ with probability $Q^{-1}|C|^k\Pr[\text{event of }P(c),z]$, which gives the right distribution. The expected number of trials is $\sum_cP(c)Q/(|C|^kP(c))\le Q$ per fork, and at most $Q^2$ in all. So in expected time at most $(1+Q^2)T$, the reduction finds a solution with probability $`n_0=\Pr[\text{accept},z\ne z^{*}(s_1,c)]`$.

At a last-round fork, $s_1$, $\varphi$ and the pins are fixed, and $c$ is fresh. So Lemma 3(b) applies, with $\mathsf{a}(c)$ the probability of acceptance with this last query. Summed over forks, it gives the count of runs, the probability $kn_0$ that a second response is off the table, and $Qk\mu$ for non-unit differences.

Put $\varepsilon=\delta^{1/5}$. At $s_1$ the map $\varphi$ is independent of the table, so by Markov's inequality $\gamma_j>\varepsilon^4$ has probability at most $\varepsilon$. Otherwise a stray edge has probability at most $\varepsilon$ per last-round fork. These two cases give $2Qk\varepsilon$. At a fork in the middle, the pinned slopes are fixed by the table and the prefix. This gives $Qe_i$ for round $i$, and at most $Qe$ in all.

The failure probability is at most these terms plus $\min(1,(k+1)n_0)$. Lemma 7 of Section D, with $\mathsf{Z}=k+1$, bounds the mean of the last term over keys. ∎

At $Q=T$, the square-root term allows $(\log_2\mathcal{W}-\log_2(4(k+1)))/3$ bits. The usual argument, at radius $8\Omega B$, pays for $Q$ only once. For a merge with no children, the proof of Theorem 6 has $(12k+11)Q$ in place of $(k+1)(1+Q^2)$, which allows $(\log_2\mathcal{W}-\log_2(4(12k+11)))/2$ bits. With $k=10$, and $\mathcal{W}=2^{186}$ at each radius, that is 60 bits against 88. Section H weighs this loss against the shorter commitments.

### Pin maps

The roots in these bounds call for a very small $\delta$. To make $\delta^{1/4}=2^{-137}$ in Theorem 2 we need $\delta=2^{-548}$, and to make $\delta^{1/5}=2^{-133}$ in Theorem 3 we need $2^{-665}$. One random evaluation is enough when $R_q$ has large enough factors. When $q$ is a large prime that splits completely, we use the fact that a short nonzero element cannot vanish in many factors.

**Lemma 4 (pins).**

- (i) Let $R_q$ be a product of fields of size at least $\mathsf{Q}$. Let $S=R_q$ and $`\varphi(x)=\sum_{i<n}\zeta^ix_i`$ for uniform $\zeta\in R_q$. Then $\delta\le(n-1)/\mathsf{Q}$.
- (ii) Let $R$ have degree $d$, and let $q=p$ be a prime that splits completely, so that $`R_p=\mathbb{F}_p^d`$. Let $\Gamma$ bound the norm of differences in $C$, and put $v=\lfloor d\log_2(4\Gamma B)/\log_2p\rfloor$. Keep $v+g$ fixed factors of the map in (i). Then $\delta\le((n-1)/p)^g$.

*Proof.* (i) The difference of two distinct slopes is nonzero in some factor. There a nonzero polynomial of degree below $n$ would have to vanish at a uniform point.

(ii) For two distinct slopes, let $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'$ over $R$. Modulo $p$ it is a unit multiple of their difference, so some entry $x_i$ is nonzero. Over the $d$ complex embeddings $\sigma$, the mean of $|\sigma a|^2$ is $\Vert a\Vert^2$. By the inequality of means and Cauchy–Schwarz, the field norm therefore has

```math
|\mathrm{N}(x_i)|^{1/d}\le\mathrm{mean}_{\sigma}|\sigma x_i|\le 2\cdot\Gamma\cdot 2B.
```

If $x_i$ vanishes in $v'$ factors, then $p^{v'}$ divides the nonzero integer $\mathrm{N}(x_i)$, so $v'\le v$. Thus the difference is nonzero in at least $g$ of the kept factors, and the components of $\zeta$ in those factors are independent. ∎

Lean proves (i) (`power_pin_delta`), and (ii) for the integers of any number field, with the root mean square of the embeddings as the norm (`slot_pin_delta`). For ten columns of 390 rows in the ring of Section E, it bounds the term $k\delta^{1/4}$ of Theorem 2 by $2^{-630}$ (`slope_bound_ringE`).

In the ring of Section E, the factors have $q^{64}$ elements, so (i) is ample. For an example of (ii), take $p\approx 2^{255}$, $n\le 2^{24}$ and $g=3$, which gives $\delta$ of about $2^{-693}$ or less. If $4\Gamma B$ lies between $2^{28}$ and $2^{39}$, a pin has 6 or 7 field elements at $d=32$, and 10 to 12 at $d=64$. That is about 190 to 380 bytes per column, whatever $k$. Whether pins need to be this long is open.

## C. Chained digits

Folding makes norms grow. Cyclo, by [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359), lets the accumulator's norm grow additively over a bounded number of folds, and checks ranges on fresh inputs only. More usually, each response is split into two digits before it is folded again, as $z=bs+s'$. For $f$ responses that makes $2f$ columns. It also takes $f$ new commitments, one for each high digit, since the low digit's commitment follows by linearity.

There is freedom in the split, because the low digit need not be less than $b$. Take $b=10$ and the two responses 347 and 583. We can write

```math
347=10\cdot 29+57,\qquad 583=10\cdot 57+13.
```

The last digit is 13 rather than 3, chosen so that the middle one ends in 7 and can serve both responses. Three digits now do the work of four. The price is larger digits: with $f$ responses, the last may reach $b^f/2$.

**Lemma 5 (chained digits).** Let $z_1,\ldots,z_f\in\mathbb{Z}^N$ and let $b\ge 1$ be an integer. Let $`s_{f+1}`$ be the centered residue of $\sum_i(-b)^{f-i}z_i$ modulo $b^f$, and put $`s_i=(z_i-s_{i+1})/b`$ for $i=f,\ldots,1$. Then all $s_i$ are integral, the entries of $`s_{f+1}`$ are at most $b^f/2$ in absolute value, and

```math
z_i=bs_i+s_{i+1},\qquad\Vert s_i\Vert\le\frac{\Vert z_i\Vert+\Vert s_{i+1}\Vert}{b}.
```

For an additive map $A$, the commitments $D_i=As_i$ follow from $D_1$ and the $U_i=Az_i$ by the rule $`D_{i+1}=U_i-bD_i`$. Conversely, if the $D_i$ are derived by this rule and $AW_i=D_i$ for all $i$, then $`A(bW_i+W_{i+1})=U_i`$.

*Proof.* Put $t_0=0$ and $`t_i=z_i-bt_{i-1}`$, so that $t_f$ is the sum in the statement. Suppose that $`s_{i+1}\equiv t_i`$ modulo $b^i$, as holds for $i=f$. Then $`z_i-s_{i+1}\equiv bt_{i-1}`$ modulo $b^i$. So $s_i$ is integral and congruent to $`t_{i-1}`$ modulo $b^{i-1}$, and we can continue downward. The rest is the triangle inequality and additivity. ∎

Lean proves the whole lemma (`chained_digits`, `names_derived`, `sound`), and the inequality of the next paragraph (`hostile`).

Norms stay bounded even when the inputs are malicious, provided that they respect a cap. Take a fold with $\mathbb{E}\Vert\sum_ic_is_i\Vert^2\le 27\sum_i\Vert s_i\Vert^2$, with $f=2$, $b=11$, and inputs of norm at most $619\sqrt{N}$. The three columns have norms at most 60.5, 61.78 and 61.89 times $\sqrt{N}$, and their squares sum to at most $11{,}308N$. As $`1.25\cdot 27\cdot 11{,}308<619^2`$, Markov's inequality puts the new response under the same cap with probability at least $1/5$.

The larger digits make this a trade. In [the two-challenge lattice merge](two-call-lattice-merge.md) at $N=2^{16}$, [we compute](../../code/recursion/two-call-lattice-merge/sizes.py) that the on-chain record of a merge would fall from 36 to 30 kB. But the witness would grow from 59 to 82 kB, and the radius from $2^{25.3}$ to $2^{28.4}$. The remark after Lemma 19 of [the study of releasing and absorbing proofs](release-then-absorb.md) treats the soundness of that use path by path, for the form of the merge in its Theorem 16.

Our own merge proof may use chained digits too, since the extractor of Section G lets two children share a column. At our parameters they would add bytes and violate a condition against wraparound (Section H).

## D. Extraction with loss linear in depth

The extractor needs the body $o$ of a proof deep in a tree. To get it by rewinding the parent, we need several bodies of the parent, and for each of those several of the grandparent. We would like to read $o$ from public data instead.

So regard $o$ as a matrix with $\ell$ columns, and let the proof's last challenge include a random vector $a$ of length $\ell$. Whoever merges the proof publishes the symbol $oa$, and proves it correct. One symbol says little. But the extractor can rerun the attacker with a fresh $a$, and every rerun that uses the same proof shows another linear equation for $o$ in the clear. From $\ell$ independent equations we could solve for $o$, without touching any ancestor. This is how a file is recovered in a proof of retrievability, a decoding problem studied by [Dodis, Vadhan and Wichs](https://eprint.iacr.org/2009/041). The use of symbols in merging comes from [the page on one symbol per merge](kept-symbol-merge-node.md), where the symbol is a polynomial evaluation.

The trouble is that a rerun may show a wrong symbol, and we cannot check one symbol alone. We know only that wrong symbols are rare, and we know that only because the parent could be extracted if we wished. So errors still pass from parent to child, in the analysis. If decoding doubled them at each level, the loss would be exponential again.

We cannot expect to decode when the real run's own symbol is wrong. So we ask that failures on a right symbol be even rarer than wrong symbols. Suppose that these failures add only a fraction $\alpha$ to the probability of a wrong symbol. Then errors grow by a factor $1+\alpha$ per level, and $\alpha\approx 1/L$ keeps their growth over $L$ levels below a constant. Lemma 6 gives a decoder that achieves this with about $3.36\ell/\alpha$ reruns. That is linear in $L$.

### Reading a body along lines

On a line $a_0+tu$, correct symbols are an affine function of $t$, with slope $ou$. Our decoder starts from the symbol of the real run, at $a_0$, and reruns only on lines through that point. It believes a slope once two more points are collinear with the first. If the first symbol is right, wrong ones can hardly line up with it, since the reruns depend on the line but not on where $a_0$ lies along it. We choose $2\ell$ directions $u$ whose slopes form a Reed–Solomon codeword, so that a few missing or wrong slopes do no harm.

Let $\mathbb{F}$ be a field with exact arithmetic, and $\mathbb{A}\subseteq\mathbb{F}$ a subring with $2\ell$ distinct elements $\zeta_j$. The directions are $u_j=(1,\zeta_j,\ldots,\zeta_j^{\ell-1})$, and a *line* in direction $j$ is a coset of $\mathbb{A}u_j$. A *word* is a matrix $o\in\mathbb{F}^{e\times\ell}$, and its symbol at $a\in\mathbb{A}^{\ell}$ is $oa$. An efficient predicate says which words are *valid*.

A *trial* models a rerun. It draws $a$ from a distribution $\chi$ of countable support, and then shows either a value $\xi\in\mathbb{F}^e$, in which case it is *useful*, or nothing. We assume that $\chi$ conditioned on a line can be sampled. The probability of guessing a point from its line is at most

```math
\mu_{\chi}=\max_j\sum_l\max_{a\in l}\chi(a),
```

where $l$ runs over the lines in direction $j$. For a finite field, $\mathbb{A}=\mathbb{F}$ and uniform $\chi$, this is $1/|\mathbb{F}|$.

The decoder, which we call the *reader*, has a parameter $m\ge 6$. Its input is a useful *starting trial* $(a_0,\xi_0)$, at which all its lines are anchored.

1. For each $j$, draw trials conditioned on the line $a=a_0+tu_j$. Stop when $m$ of them have been useful, or when one slope $(\xi-\xi_0)/t$ has been seen at two distinct $t\ne 0$. Let $y_j$ be that slope, or an erasure if there is none.
2. Decode each row of $`(y_j)_j`$ in the Reed–Solomon code of length $2\ell$ and dimension $\ell$. This succeeds if the erasures plus twice the errors number at most $\ell$.
3. Return the decoded word if it is valid.

**Lemma 6 (anchored lines).** Make a starting trial, and run the reader if it is useful.

- (a) The expected number of the reader's trials is at most $2\ell m$.
- (b) Let $`o^{*}`$ be a fixed valid word. Call a useful trial *true* if $`\xi=o^{*}a`$, and *junk* otherwise. Then the starting trial satisfies

```math
\Pr[\text{true, and the reader does not return }o^{*}]\le\frac{1.68}{m-2}\Pr[\text{junk}]+2.5m^2\mu_{\chi}.
```

So for $`0<\alpha\le 0.42`$, the choice $m=\lceil 1.68/\alpha\rceil+2$ gives the factor $\alpha$, with at most $3.36\ell/\alpha+6\ell$ trials in expectation.

*Proof.* Fix $j$ and a line $l$, and condition on $a_0\in l$. Let $P$ and $\pi$ be the probabilities that a trial on $l$ is useful and that it is true. Put $\tau=\pi/P$, and let $\mu_l$ be the largest conditional probability of a point.

(a) The reader runs with probability $P$, and $m$ useful trials cost $m/P$. Average over lines and sum over $j$.

(b) Draw the $m$ useful trials in advance, independently of the starting trial. Let them have positions $x_i$ on $l$ and errors $`e_i=\xi_i-o^{*}a_i`$. If the starting trial is true and lies at $x_0$, then trial $i$ gives the slope $`o^{*}u_j+e_i/(x_i-x_0)`$.

A wrong $y_j$ needs nonzero errors $e,e'$ at positions $x\ne x'$ with $e(x'-x_0)=e'(x-x_0)$. This forces $e\ne e'$, and then holds for at most one $x_0$ per pair. So it has probability at most $\binom{m}{2}\mu_l$.

An erasure can arise in three ways. One of the first two true trials may lie at $x_0$, with probability at most $2\mu_l$. Those two may share a position, which together with a true start has probability at most $\pi\cdot\mu_l/\pi=\mu_l$. Or fewer than two of the $m$ trials may be true. Together with a true start, this last case has probability

```math
\pi(1-\tau)^{m-1}(1+(m-1)\tau)=P(1-\tau)\,g.
```

Here $P(1-\tau)$ is the probability of junk. Putting $M=m-2$ and $x=M\tau$, the other factor satisfies $Mg=x(1-\tau)^M(1+x+\tau)$.

We claim that $`Mg<0.84`$. We have $(1-\tau)^M\le\mathrm{e}^{-x-x\tau/2}$. For $x\ge 1$, also $1+x+\tau\le(1+x)\mathrm{e}^{\tau/(1+x)}\le(1+x)\mathrm{e}^{x\tau/2}$, so $`Mg\le x(1+x)\mathrm{e}^{-x}<0.84`$. For $`x<1`$, we use $`\tau<1/M\le 1/4`$ to get $Mg\le(x(1+x)+x/4)\mathrm{e}^{-x}$. Both terms increase on $[0,1]$, so this is at most $`2.25/\mathrm{e}<0.84`$.

Now count each wrong slope twice, and use $m(m-1)+3\le 1.25m^2$. Average over lines and sum over $j$. On true starts, the erasures plus twice the errors have expectation at most

```math
2\ell\Big(\frac{0.84}{M}\Pr[\text{junk}]+1.25m^2\mu_{\chi}\Big).
```

The values $`o^{*}u_j`$ form the codeword of $`o^{*}`$, so the reader fails only if this count exceeds $\ell$. Apply Markov's inequality. ∎

Lean proves (a) for any cap on the trials per line (`get_trials_bound`). It proves (b) given $m$ useful trials on each line and a correct Reed–Solomon decoder (`get_fail_bound'`), and the case of uniform $\chi$ (`get_fail_uniform`). For a reader that draws at most $n$ trials per line, the bound has a further term $2\ell m/n$ (`get_fail_concrete`).

### From expected time to a bound

Our reductions run in expected time, and may find a solution far less often than the extractor fails. Repeating them on the same key deals with both, at the price of a square root.

**Lemma 7 (repeating on one key).** For each key, let a *try* solve a problem of level $\mathcal{W}$ with probability at least $\mathsf{e}/\mathsf{Z}$, in expected time at most $\mathsf{y}/\mathsf{Z}$. Here $\mathsf{e}$ and $\mathsf{y}$ may depend on the key, and tries are independent given the key. Then, with expectations over the key,

```math
\mathbb{E}\min(1,\mathsf{e})\le 2\sqrt{\mathbb{E}\mathsf{y}/\mathcal{W}}.
```

*Proof.* Repeat tries, and stop at time $t$. The expected time to success is at most $x=\mathsf{y}/\mathsf{e}$. By Markov's inequality we succeed with probability at least $(1-x/t)^{+}$, so $\mathbb{E}(1-x/t)^{+}\le t/\mathcal{W}$.

Next, $\min(1,\mathsf{y}/x)\le(1-x/t)^{+}+\mathsf{y}/t$. For $x>t$ this is clear. For $x\le t$, both sides are affine in $\mathsf{y}$ on $[0,x]$ and the bound holds at both ends, while for $\mathsf{y}\ge x$ the right side is at least 1. So $\mathbb{E}\min(1,\mathsf{e})\le t/\mathcal{W}+\mathbb{E}\mathsf{y}/t$. Take $`t=\sqrt{\mathcal{W}\,\mathbb{E}\mathsf{y}}`$. ∎

Lean proves the lemma for finite sets of keys and of outcomes of a try (`retry_form`). Because the tries on this page rerun a prover without a cap, they have infinitely many outcomes. Such a try, cut off after $s$ steps, has finitely many, takes no longer, and wins with a probability that tends to the uncut try's as $s$ grows. Lean passes to this limit, given these properties and the level's bound for the repeated cut tries at every $s$ (`retry_limit`). The lemma does not cover a problem whose challenger keeps state, since there an earlier try could spoil a later win.

### Adding up the errors in a tree

We now make the factor of $1+\alpha$ per level precise, in an abstract model that Section G applies to the merge proof. The *items* below stand for the bodies and payloads that we want to recover.

A *run* takes the key and time at most $T$. It efficiently defines a forest of at most $Q'$ items, with parent map $\mathrm{par}$. An *experiment* extends the run with four things for each item $v$:

- a procedure $\mathrm{Get}(v)$, such as the reader, which succeeds or fails;
- a flag, *true* or *junk*, which says whether the item's symbol is right;
- an event $\mathrm{Bad}(v)$, which stands for an unlucky challenge;
- a solver $\mathcal{B}(v)$ for a problem of level $\mathcal{W}$.

Each item also has weights $\alpha,\Psi\ge 0$, which are efficient functions of the run. Think of $\alpha$ as the reader's factor at the item, and of $\Psi$ as a potential that pays for the further decoding failures which an error there may cause below it. Put $\Phi=\alpha+(1+\alpha)\Psi$, so that $1+\Phi=(1+\alpha)(1+\Psi)$. Let $\mathsf{C}\ge 1+\Phi$ for all items but the roots. We make four hypotheses, for every key.

- **(Root)** Roots are true, and their Get succeeds.
- **(Pot)** The potential covers the children: $`\Psi(p)\ge\sum_{\mathrm{par}(v)=p}\Phi(v)`$ for every $p$ that is not a root.
- **(Dec)** Decoding rarely fails on true items. Let $\mathcal{J}$ be the junk items, and $\mathcal{T}$ the true items whose Get fails. Then $`\mathbb{E}\sum_{\mathcal{T}}(1+\Psi)\le\mathbb{E}\sum_{\mathcal{J}}\alpha(1+\Psi)+\varepsilon_D`$.
- **(Lift)** If $v$ is junk and $`\mathrm{Get}(\mathrm{par}\,v)`$ succeeds, then $\mathrm{Bad}(v)$ holds or $\mathcal{B}(v)$ outputs a solution. The expected number of $v$ with $\mathrm{Bad}(v)$ is at most $\varepsilon_B$. Each $\mathcal{B}(v)$ can be run alone after the run, with the same distribution, and $`\mathbb{E}\sum_v(1+\Phi(v))\,\mathrm{time}(\mathcal{B}(v))\le t_B`$.

When Get is the reader, its trials are continuations of a fork that belongs to the item. Then (Dec) follows from Lemma 6, provided that distinct items have distinct forks, that $\alpha$ and $\Psi$ are functions of the fork, and that $`o^{*}`$ is independent of the continuation and of the reader's trials. An item with no symbol fits the model too. It has $\alpha=0$, and is called junk exactly when its Get fails.

**Theorem 4 (extraction in depth).** Under these four hypotheses, the probability that some item is junk or has a failing Get is at most

```math
\mathsf{C}\varepsilon_B+\varepsilon_D+2\sqrt{(\mathsf{C}Q'T+t_B)/\mathcal{W}}.
```

The hypotheses concern only decoding and the step from a parent to its child. What the theorem adds is that these errors compound, over the whole depth, by no more than the factor $\mathsf{C}$.

*Proof.* Fix the key. Let $\mathcal{E}$ be the junk items whose parent's Get succeeds. These are the places where an error enters. Any other junk item has a parent in $\mathcal{J}\cup\mathcal{T}$, which is not a root. So (Pot) gives

```math
\sum_{\mathcal{J}}\Phi\le\sum_{\mathcal{E}}\Phi+\sum_{\mathcal{J}}\Psi+\sum_{\mathcal{T}}\Psi.
```

As $\Phi-\Psi=\alpha(1+\Psi)$, this says that $`\sum_{\mathcal{J}}\alpha(1+\Psi)\le\sum_{\mathcal{E}}\Phi+\sum_{\mathcal{T}}\Psi`$. Insert it into (Dec), and cancel the bounded sum of $\Psi$ over $\mathcal{T}$. That leaves $`\mathbb{E}|\mathcal{T}|\le\mathbb{E}\sum_{\mathcal{E}}\Phi+\varepsilon_D`$.

An element of $\mathcal{J}\cup\mathcal{T}$ with no ancestor in that set lies in $\mathcal{E}$ or $\mathcal{T}$. So the probability that we seek is at most

```math
\mathbb{E}\sum_{\mathcal{E}}(1+\Phi)+\varepsilon_D\le\mathsf{C}\varepsilon_B+\varepsilon_D+\mathsf{e},
```

by (Lift), where $\mathsf{e}$ is the expected sum of $1+\Phi(v)$ over the non-root items whose solver wins. Since we are bounding a probability, we may replace $\mathsf{e}$ by $\min(1,\mathsf{e})$.

It remains to turn $\mathsf{e}$ into solutions. A try makes one run and picks a uniform index in $1,\ldots,Q'$. If there is a non-root item $v$ at that index, the try runs $\mathcal{B}(v)$ with probability $(1+\Phi(v))/\mathsf{C}$. It wins with probability $\mathsf{e}/(Q'\mathsf{C})$, in expected time at most $T+t_B/(Q'\mathsf{C})$. Apply Lemma 7. ∎

### Choosing the weights

A smaller $\alpha$ lowers $\mathsf{C}$ but makes the reader slower. In Section G the solver for an item reads that item's parent, so $t_B$ grows with the parent's trials times the total weight of its children. The last lemma bounds this product by a number $\Gamma$, for one path and for a whole tree. In the tree, an item has a *slot* for each child that it may have.

**Lemma 8 (weights).** Let $L\ge 3$. Suppose that items with a symbol have a height $`h\in\{0,\ldots,L-1\}`$, that roots have a height $h\le L$, and that heights rise strictly along $\mathrm{par}$. All other items are childless, with $\alpha=\Psi=0$. Let $\mathsf{n}=3.36\ell/\alpha+6\ell$ be the reader's cost from Lemma 6. In each case below, (Pot) holds, and every item $p$ with a symbol has

```math
\mathsf{n}(p)\sum_{\mathrm{par}(v)=p}(1+\Phi(v))\le\Gamma.
```

(a) *One path.* Suppose that each item has at most one child. Put $x_0=1$, $\alpha_h=x_h/(2L)$ and $`x_{h+1}=(1+\alpha_h)x_h`$. At height $h$ take $\alpha=\alpha_h$ and $\Psi=x_h-1$. Then $1/(2L)\le\alpha\le 1/L$, and we may take

```math
\mathsf{C}=2,\qquad\Gamma=6.72\ell L+12\ell.
```

(b) *All items.* Suppose that $v$ has $\sigma_v\le\sigma$ slots, each with at most one child and with a size of at least 1. The size $\nu_v\le\nu$ of $v$ is 1 plus the sizes of its slots, and a child with a symbol has the size of its slot. Put $\Lambda=(\sigma+\mathrm{e})L+\sqrt{\mathrm{e}\nu L}$ and $\beta=\mathrm{e}/(\Lambda-\mathrm{e}L)$. For $v$ of height $h$ take

```math
\alpha_v=\frac{\sigma_v+\beta\nu_v}{\Lambda},\qquad\Psi(v)=\Big(1+\frac{1}{L}\Big)^h\,\frac{\nu_v-1-\sigma_v+\beta h(\nu_v-1)}{\Lambda}.
```

Then $\sigma_v/\Lambda\le\alpha_v\le 1/L$ and $\Psi(v)\le\beta\nu_v$, and we may take

```math
\mathsf{C}=2\big(1+\sqrt{\mathrm{e}\nu/L}\big),\qquad\Gamma=3.36\ell\Lambda(1+1.8/L).
```

*Proof.* (a) We have $`1/x_{h+1}=1/x_h-1/(2L+x_h)`$, so $1/x_h\ge 1-h/(2L)\ge 1/2$. A child of height $`h'<h`$ has $`1+\Phi=x_{h'+1}\le x_h`$, which gives (Pot). Finally $x_h\mathsf{n}=6.72\ell L+6\ell x_h\le\Gamma$.

(b) Since $\beta\le\mathrm{e}/\sqrt{\mathrm{e}\nu L}$, we have $\beta\nu\le\sqrt{\mathrm{e}\nu/L}$, and so $L\alpha_v\le 1$. From $\beta\Lambda=\mathrm{e}(1+\beta L)$ we get $\Psi(v)\le\mathrm{e}\nu_v(1+\beta L)/\Lambda=\beta\nu_v$. These bounds on $\alpha$ and $\Psi$ give $\mathsf{C}$.

For (Pot), put $g=1+1/L$, and let $v$ have height $h$. A child $c$ with a symbol has

```math
\Lambda\Phi(c)\le\sigma_c+\beta\nu_c+g^h\big(\nu_c-1-\sigma_c+\beta(h-1)\nu_c\big)\le g^h(\nu_c-1+\beta h\nu_c).
```

The right side depends only on the size of the slot, and is non-negative for every slot. Its sum over all the slots of $v$ is $\Lambda\Psi(v)$. So the weights $1+\Phi$ of the children sum to at most $\sigma_v+\Psi(v)\le\alpha_v\Lambda$, and $\alpha_v\Lambda\mathsf{n}\le 3.36\ell\Lambda+6\ell\Lambda/L\le\Gamma$. ∎

[Another Lean file](../../lean/recursion/release-then-absorb/PotentialWeights.lean) proves the counting in Theorem 4 for each run (`run_bound`), and assembles a bound of the same form from hypotheses on each item, roots included (`thinned_tries_full`). It also proves (Pot) and $\mathsf{C}$ for both choices of weights (`path_choice`, for heights below $L$, and `all_choice_slots`), but not $\Gamma$.

So $\Gamma$ is linear in the depth for one path. For a whole tree it also grows with the square root of the size $\nu$, in which a repeated subtree counts every time that it appears. The merge proof has $\ell=1{,}180$, and a path of depth 1,024 then has $\Gamma\approx 2^{23}$. Without symbols, our count of runs for one path grows sixfold with every level.

## E. The merge proof

A merge proof has to prove its own verifier's check. So the statements that it proves must be rich enough to express that check, and the check must be simple enough to be such a statement. We settle on exact norm bounds, linear equations, and one quadratic equation for each child.

Consider first a single column $s$, and the claim $\Vert s\Vert\le S$. Write $`x^{*}`$ for the *conjugate* $x(X^{-1})$ of a ring element. The constant term of $`xx^{*}`$ is $\Vert x\Vert^2$. So the prover sends $`h=\sum_{\iota}s_{\iota}s_{\iota}^{*}`$ with its commitment, and the verifier reads the norm off $h$. It remains to show that $h$ is right.

Random weights combine the equation for $h$ with all the other equations, into one sum over the entries of $s$. We lay the entries out in a grid. A sumcheck with two rounds, one for each side of the grid, reduces the sum to a linear function of $s$, which is checked on the folded response. This shows that $h$ is right modulo $q$. The shortness test runs alongside, and rules out wraparound.

That makes four challenges: one for the weights and the shortness test, two for the sumcheck, and one for the fold.

### A field inside the ring

The sumcheck needs a large field. Conjugation must fix this field, so that evaluating a polynomial commutes with conjugating it. Let $R=\mathbb{Z}[X]/(X^{128}+1)$ and $Y=X^{16}$, and take the prime $q=2^{40}+141$, which is 13 modulo 16. Let $O$ be the subring with basis 1 and $Y^i+Y^{-i}$ for $i=1,2,3$. Our field is $K=O/qO\subset R_q$.

Write $\mathrm{ct}$ for the constant term, and $R_q^{+}$ for the elements with $`x=x^{*}`$. If $x_Y$ is the part of $x\in R_q$ that lies in $`\mathbb{Z}_q[Y]`$, then $`\mathrm{tr}(x)=(x_Y+x_Y^{*})/2`$ projects $x$ to $K$. This gives a pairing $`[x,w]=\mathrm{tr}(xw^{*})`$, summed over the entries for vectors. The 32 elements $X^i$ and $X^iY$ with $`i<16`$ are called $\epsilon_e$.

The fold's challenge set $C$ consists of the ternary elements with 36 nonzero coefficients and operator norm at most $\Omega=14$. [Sampling](../../code/recursion/four-coin-merge-node/layout.py) gives $|C|\approx 2^{141.7}$, and our figures use $2^{139}$.

**Lemma 9 (the ring).**

- (i) $K$ is a field with $q^4$ elements.
- (ii) The pairing is $K$-bilinear and symmetric, and $\mathrm{ct}[x,w]$ is the inner product $\langle x,w\rangle$ of the coefficients. For $\delta\ne 0$, the form $[\delta,\cdot]$ maps $R_q$ onto $K$. If also $\delta\in R_q^{+}$, it maps $R_q^{+}$ onto $K$.
- (iii) The $\epsilon_e$ are an $O$-basis of $R$, and so give $x$ 128 *integer coordinates*. Each coefficient of $x$ is a signed sum of at most 2 of these, and each of these is a signed sum of at most 4 coefficients. The two changes of basis have squared operator norms below 3.54 and 8.3. Modulo $q$, the coordinate $`\mathrm{co}_e(x)\in K`$ at $\epsilon_e$ equals $[x,\epsilon_e^{\vee}]$ for a dual basis.
- (iv) A difference $\bar{c}$ of distinct elements of $C$ is a unit of $R_q$. It has norm at most 12, and its absolute coefficients sum to at most 72.
- (v) For independent uniform $c_j\in C$, $\mathbb{E}\Vert\sum c_js_j\Vert^2=36\sum\Vert s_j\Vert^2$.
- (vi) If $`h=\sum_ix_ix_i^{*}`$ over $R$, then $`\mathrm{ct}\,h=\Vert x\Vert^2`$ and $`\Vert h\Vert\le 8\,\mathrm{ct}\,h`$.

*Proof.* (i) $O$ is the ring of integers of the real subfield of the 16th cyclotomic field. As $q^2\equiv 9\ne\pm 1$ modulo 16, $q$ is inert there.

(ii) Both steps of $\mathrm{tr}$ are $O$-linear and commute with conjugation, and $\mathrm{ct}\circ\mathrm{tr}=\mathrm{ct}$. A nonzero $K$-linear form is onto, and $`[\delta,w]=[\delta,(w+w^{*})/2]`$ for $`\delta=\delta^{*}`$.

(iii) For $a,b\in O$, the coefficients $x_0,\ldots,x_7$ of $a+Yb$ are

```math
a_0+b_1,\quad a_1+b_0,\quad a_2+b_1,\quad a_3+b_2,\quad b_3,\quad -a_3,\quad -a_2-b_3,\quad -a_1-b_2.
```

Solve these starting from $b_3$ and $a_3$. The longest expressions are $a_0=x_0-x_2-x_4-x_6$ and $b_0=x_1+x_3+x_5+x_7$. [We compute](../../code/recursion/four-coin-merge-node/layout.py) the operator norms from the singular values of this matrix.

(iv) As $q\equiv 5$ modulo 8, it has order 64 modulo 256, so the primes over $q$ have norm $q^{64}$. But $`0<\mathrm{N}(\bar{c})\le 12^{128}<q^{64}`$.

(v) The cross terms vanish because $C=-C$. As $C$ is stable under the Galois group, $`\mathbb{E}\,cc^{*}`$ is rational, and so equals its constant term 36.

(vi) At the 64 conjugate pairs of embeddings, the values $\sigma h\ge 0$ have mean $`\mathrm{ct}\,h`$. So their mean square is at most $`64(\mathrm{ct}\,h)^2`$. ∎

### What can be proved

All merge proofs have one *shape*. There are $k$ columns $s_j\in R^n$, of $N=128n$ coefficients each. A column's ring elements, its *rows*, form a grid, with indices $\iota=(\iota_1,\iota_2)$ for $`\iota_1<n_1`$ and $`\iota_2<n_2`$. A large ring element $\sum_i\mathsf{B}^im^{(i)}$ is stored as its digits $m^{(i)}$ in a base $\mathsf{B}$, which we call *planes*. An element of $R_q$ takes $P$ planes. We require $k\le n_1$ and $P\le n_2$.

A *slice* is the $n_2$ rows of one column that share an $\iota_1$. The slices are partitioned into *blocks* $f$, each inside one column. A *digit* block has a bound $S_f$, with $S_f^2$ an integer. A *bit* block has $N_f$ coefficients.

A *system* demands of integral columns that $\Vert s_f\Vert\le S_f$ on digit blocks, and that all coefficients of bit blocks be 0 or 1. It also has three kinds of *clauses*, which are equations modulo $q$ with public data.

- **(L)** A linear equation over $K$: $`\sum_j([s_j,L_j]+[As_j,L'_j])=\kappa`$. A linear equation over $R_q$ is 32 of these, and one over $`\mathbb{Z}_q[Y]`$ is 2.
- **(G)** For each $I=1,2$, at most one clause of type (L) has the extra quadratic term $`\sum_{t<k}\mathrm{tr}(\omega_t^Iv_tv_t^{*})`$. Here $\omega_t^I\in R_q^{+}$, and $`v_t=\sum_{i<P}\mathsf{B}^is_{j_I,(t,i)}`$ is read from planes in one of two fixed columns $j_1\ne j_2$.
- **(F)** A linear equation over $`\mathbb{F}_q`$, on the slices $\iota_1=0$ only: $`\sum_j\langle s_{j,(0,\cdot)},M_j\rangle=\kappa'`$.

Clause (G) will be the last step of a child's sumcheck. The clauses (F) can single out one coefficient, such as the constant term that gives a child's norm.

### One sum for all the equations

The sumcheck proves that the prover's polynomials are right at every point. So we can add interpolation points beyond the grid, and read other combinations of rows there, with no further challenge. One such point, the *gadget point*, recomposes planes for (G). Four more serve (F), whose weights must lie in the small field $`\mathbb{F}_q`$ and are therefore drawn four times.

Let $`\mathcal{N}_1=\{0,\ldots,n_1+3\}`$ and $`\mathcal{N}_2=\{0,\ldots,n_2\}`$ in $`\mathbb{F}_q`$. The vector-valued polynomial $g_1$ interpolates the unit vector $`\mathsf{e}_t`$ at $`t<n_1`$, and $`\mathsf{e}_0`$ at the four extra points. Likewise $g_2$ interpolates $`\mathsf{e}_t`$ at $`t<n_2`$, and $(1,\mathsf{B},\ldots,\mathsf{B}^{P-1},0,\ldots)$ at the gadget point $n_2$. Column $j$ becomes the polynomial

```math
x_j(X_1,X_2)=\sum_{\iota}g_1(X_1)_{\iota_1}\,g_2(X_2)_{\iota_2}\,s_{j,\iota}.
```

The *norm form* $`\mathsf{h}_f(s)`$ of a digit block is $`\sum xx^{*}`$ over its rows $x$. For a bit block it is $`\sum(2x-\mathsf{J})(2x-\mathsf{J})^{*}`$, where $`\mathsf{J}=\sum_{i<128}X^i`$, so that bits count as $\pm 1$.

The first challenge supplies a weight for every equation. Block $f$ gets a uniform $\omega_f\in R_q^{+}$. The clauses (L) and (G) get weights $\gamma_l\in K$, which are linearly independent polynomials of degree at most $E$ in uniform elements of $K$. There are at most $E$ clauses (F), and the $l$-th gets the four coordinates $`\tau_{l,a}\in\mathbb{F}_q`$ of $\tau^l$, for one more uniform $\tau\in K$.

We gather the weights into polynomials $\Lambda_j$ over $R_q$ and $\omega_j$ over $R_q^{+}$. They interpolate the following values on $`\mathcal{N}_1\times\mathcal{N}_2`$, and 0 where none is given.

| Point | $\Lambda_j$ | $\omega_j$ |
|-|-|-|
| Row $\iota$ of a digit block $f$ | $`\sum_l\gamma_lL_{l,j,\iota}`$ | $\omega_f$ |
| Row $\iota$ of a bit block $f$ | $`\sum_l\gamma_lL_{l,j,\iota}-4\omega_f\mathsf{J}`$ | $4\omega_f$ |
| $(t,n_2)$ with $`t<k`$, for $j=j_I$ | | $`\gamma_{l_I}\omega_t^I`$, where $l_I$ is the index of the clause (G) |
| $(n_1+a,t)$ with $`a<4`$, $`t<n_2`$ | $`\sum_l\tau_{l,a}M_{l,j,t}`$ | |

The sumcheck runs on

```math
\mathsf{F}=\sum_j\big([x_j,\Lambda_j]+\mathrm{tr}(\omega_jx_jx_j^{*})\big)\in K[X_1,X_2],
```

which has degrees at most $3(n_1+3)$ and $3n_2$. The rest of the clauses combines into $`\mathrm{wt}_j=\sum_l\gamma_lL'_{l,j}`$, $`\kappa'_a=\sum_l\tau_{l,a}\kappa'_l`$ and $`\kappa_0=\sum_l\gamma_l\kappa_l-\sum\mathrm{tr}(\omega_f\mathsf{J}\mathsf{J}^{*})`$, with the last sum over the rows of bit blocks.

### The rounds

For the shortness test, split each row into four entries of eight coordinates. That is, write $e=(e_1,e_0)$ with $`e_1<4`$ and $`e_0<8`$, and take the entries $`\sum_{e_0}\mathrm{co}_e(s_{j,\iota})Z^{e_0}`$ over $`\mathbb{G}=K=\mathbb{Z}_q^4`$. The layers are $`a_{j,e_1}`$ with $D_1=213$ and $`b_{\iota}`$ with $D_2=134$, signed as in Lemma 2. The output $\Pi(s)\in K[Z]$ has degree at most 352, and

```math
\Pi(s)(\theta)=\sum_j\Big[\sum_{\iota}b_{\iota}(\theta)s_{j,\iota},\ \hat{a}_j\Big],\qquad\hat{a}_j=\sum_ea_{j,e_1}(\theta)\,\theta^{e_0}\epsilon_e^{\vee}.
```

| $i$ | Message $i$ | Challenge $\rho_i$ |
|-|-|-|
| 1 | $U_j=As_j$, $`h_f=\mathsf{h}_f(s)`$ and a nonce | The layers $a,b$, and the weights $\omega_f,\tau,\gamma$ |
| 2 | $y=\Pi(s)$, and $`\psi_1=\sum_{t\in\mathcal{N}_2}\mathsf{F}(\cdot,t)`$ by its values at $0,\ldots,3(n_1+3)$ | $r_1\in K$ |
| 3 | $\psi_2=\mathsf{F}(r_1,\cdot)$ by its values at $0,\ldots,3n_2$ | $r_2,\theta\in K$ |
| 4 | $V_j=x_j(r_1,r_2)$, $`V'_j=\sum_{\iota}b_{\iota}(\theta)s_{j,\iota}`$ and a nonce | $c\in C^k$, and with symbols also $\mathsf{a}\in K^{\ell}$ |

The response is $z=\sum_jc_js_j$.

### Cells and digests

A parent will hold these messages in its own columns, so we write them as $n_c$ short elements of $R$, the *cells*. Values in $K$ or $O$ are packed 32 to a ring element by the basis $\epsilon_e$, and ring elements are given by their planes. The $h_f$ and $y$ are read from their planes over the integers. The $U$, $\psi$, $V$ and $V'$ are read modulo $q$, after subtracting a *mask*. The mask for message $i$ is an independent uniform part of $`\rho_{i-1}`$, and $\rho_0$ is just a mask. Masks are public. They make the digits uniform whatever the message, so that their norms are predictable.

The digests take two steps of Module-SIS. Let $p_i\in R_q^2$ be $A_1$ applied to the cells of messages 1 to $i$, with the others set to 0. If all residues of $p_i$ in $[0,q)$ are below $2^{40}$, then $\mathrm{bits}(p_i)\in R^{80}=\mathbb{Z}[Y]^{1280}$ lists their bit planes, and the digest is $`d_i=A_2\,\mathrm{bits}(p_i)`$. The key consists of the uniform matrices $A\in R_q^{6\times n}$, $A_1\in R_q^{2\times n_c}$ and $`A_2\in\mathbb{Z}_q[Y]^{9\times 1280}`$.

The body $o$ is the cells and $z$, which make $\ell=n+n_c$ ring elements. Modulo $q$ it is a word in $K^{32\times\ell}$, with symbol $`\sum_i\mathsf{a}_io_i\in R_q`$.

### The check

An *instance* holds the digests $d_1,\ldots,d_4$, the challenges $\rho_0,\ldots,\rho_4$, and the *public coefficients* $\Lambda_j(r_1,r_2)$, $\omega_j(r_1,r_2)\in R_q^{+}$, $`\mathrm{wt}_j`$, $\kappa_0$ and $`\kappa'_a`$. These are all that the check sees of the clauses, and it calls no oracle. A body is *valid* for the instance if it passes the following.

- **(D) Digests.** All $\mathrm{bits}(p_i)$ are defined, and $`d_i=A_2\,\mathrm{bits}(p_i)`$.
- **(N) Norms.** $\Vert\text{cells}\Vert\le S_c$, $\Vert h_f\Vert\le H$ and $\Vert z\Vert\le\beta$, and the integer coordinates of $y$ are at most $\eta$ in absolute value. Digit blocks have $`\mathrm{ct}\,h_f\le S_f^2`$, and bit blocks have $`\mathrm{ct}\,h_f=N_f`$.
- **(P) Output of the test.** $`y(\theta)=\sum_j[V'_j,\hat{a}_j]`$.
- **(S) Sumcheck.** There are four checks, with $\Lambda_j$ and $\omega_j$ taken at $(r_1,r_2)$:
  1. $`\sum_{t<n_1}\psi_1(t)=\kappa_0+\sum_f\mathrm{tr}(\omega_fh_f)-\sum_j[U_j,\mathrm{wt}_j]`$;
  2. $`\mathrm{ct}\,\psi_1(n_1+a)=\kappa'_a`$ for $`a<4`$;
  3. $`\sum_{t\in\mathcal{N}_2}\psi_2(t)=\psi_1(r_1)`$;
  4. $`\psi_2(r_2)=\sum_j([V_j,\Lambda_j]+\mathrm{tr}(\omega_jV_jV_j^{*}))`$.
- **(O) Opening.** $Az=\sum c_jU_j$, $`\sum_{\iota}g_1(r_1)_{\iota_1}g_2(r_2)_{\iota_2}z_{\iota}=\sum c_jV_j`$ and $`\sum_{\iota}b_{\iota}(\theta)z_{\iota}=\sum c_jV'_j`$.

From here on, a *solution* is an $8\Omega\beta$-solution for $A$, a $2S_c$-solution for $A_1$, or a nonzero ternary vector in the kernel of $A_2$. We require $`2S_c<q`$ and $`8\Omega\beta<q`$, and three conditions against wraparound, in which $2^{\mathsf{l}}$ exceeds every $S_f^2$ and $N_f$:

```math
\text{(W1) }72\cdot 160\eta+2\beta<q,\qquad\text{(W2) }48\Omega H+2(4\beta+2\Omega\sqrt{N})^2<q,\qquad\text{(W3) }H+2^{\mathsf{l}}<q.
```

## F. One merge

We need three things of a single merge. Extraction should be exact. A child's check should be expressible as a system. And an honest parent's body should be short enough to be merged in its turn.

### Extraction is exact

Rewinding the fold gives fractions, as always. A *view* of column $j$ is a fraction $W_j=\bar{z}/\bar{c}\in R_q^n$ with $AW_j=U_j$, where $\bar{z}$ is integral of norm at most $2\beta$, and $\bar{c}$ is a difference of distinct elements of $C$. Its *centered form* is the integer vector of its centered residues. We show first that the views satisfy every equation modulo $q$, and then that the equations for the norms hold over the integers. The errors of the first three challenges are

```math
\varepsilon_1=\max(2^{-133.59},E/q^4),\qquad\varepsilon_2=3(n_1+3)/q^4,\qquad\varepsilon_3=\max(352,3n_2)/q^4.
```

**Theorem 5 (one merge proof).** Fix a system, and let instances carry the public coefficients computed from it.

- (a) *Opening.* Take two valid bodies with equal cells, for instances that differ only in $`c_j\ne c'_j`$ and possibly in $\mathsf{a}$. They give a view $`W_j=(z-z')/(c_j-c'_j)`$, on which $V_j$ and $`V'_j`$ are the true values.
- (b) *Binding.* Each of the following gives a solution: two different views for one $U_j$; two valid bodies with equal $d_i$ and different cells in messages 1 to $i$; two different valid bodies for instances that differ at most in $\mathsf{a}$.
- (c) *Bad challenges.* For $i\le 3$ there are efficiently decidable sets $`\mathrm{Bad}_i`$ of density at most $\varepsilon_i$, which depend only on the system, $`\rho_0,\ldots,\rho_{i-1}`$, the cells of messages 1 to $i$, and $W=(W_j)$. Suppose that the cells pass (P), (S) and their part of (N), that all $W_j$ are views with true $V_j$ and $`V'_j`$, and that no $\rho_i$ lies in $`\mathrm{Bad}_i`$. Then the centered form of $W$ satisfies the system.

*Proof.* (a) Subtract the two copies of (O), and divide by the unit $`c_j-c'_j`$.

(b) For two views, $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is nonzero, lies in the kernel of $A$, and has norm at most $8\Omega\beta$. For equal $d_i$, either the bits differ, which gives a ternary vector in the kernel of $A_2$, or the $p_i$ agree, and the difference of the cells is a $2S_c$-solution. In the last case we may therefore take the cells to be equal, and then $z-z'$ is a $2\beta$-solution.

(c) Compute $\mathsf{F}$, $\Pi$ and $`\mathsf{h}_f`$ from $W$ modulo $q$. Let $\delta_l$ be the left side minus the right side of a clause (L) or (G) on $W$, and $`\delta'_l`$ the same for (F). Put $`\delta_f=\mathsf{h}_f(W)-(h_f+h_f^{*})/2\in R_q^{+}`$. Each bad set is given by the first case that applies, and is empty if none does.

- $`\mathrm{Bad}_1`$: if some integer coordinate of $W$ has size above $80\eta$, the event $|\Pi(W)|\le\eta$, which Theorem 1(a) bounds. If some $\delta_f$ or $\delta_l$ is nonzero, the zero set of $\sum\gamma_l\delta_l+\sum[\delta_f,\omega_f]$. This has density $q^{-4}$ by Lemma 9(ii) if some $\delta_f\ne 0$, and at most $E/q^4$ otherwise. If some $`\delta'_l`$ is nonzero, the roots $\tau$ of $`\sum\tau^l\delta'_l`$.
- $`\mathrm{Bad}_2`$: the roots $r_1$ of $\psi_1-\sum_t\mathsf{F}(\cdot,t)$, if this is nonzero.
- $`\mathrm{Bad}_3`$: the roots $\theta$ of $y-\Pi(W)$, if this is nonzero; or the roots $r_2$ of $\psi_2-\mathsf{F}(r_1,\cdot)$, if that is.

*The equations hold modulo $q$.* By (P) and the true $`V'_j`$, $\theta$ is a root of $y-\Pi(W)$, so $y=\Pi(W)$. By (N) the test passes, so all integer coordinates of $W$ have size at most $80\eta$. Evaluation at points of $K$ commutes with conjugation and $\mathrm{tr}$, so the last check of (S) says that $\psi_2(r_2)=\mathsf{F}(r_1,r_2)$. Hence $\psi_2=\mathsf{F}(r_1,\cdot)$, and the third check gives $\psi_1=\sum_t\mathsf{F}(\cdot,t)$. Every value of $\psi_1$ is therefore true.

At the gadget point $`x_{j_I}(t,n_2)=v_t`$, and on a bit block

```math
\mathrm{tr}\big(\omega(2x-\mathsf{J})(2x-\mathsf{J})^{*}\big)=4\,\mathrm{tr}(\omega xx^{*})-4[x,\omega\mathsf{J}]+\mathrm{tr}(\omega\mathsf{J}\mathsf{J}^{*}).
```

So the first check says that $\sum\gamma_l\delta_l+\sum[\delta_f,\omega_f]=0$, and all $\delta_l$ and $\delta_f$ vanish. At the extra points $`x_j(n_1+a,t)=W_{j,(0,t)}`$. So the second check gives the four coordinates of $`\sum\tau^l\delta'_l=0`$, and all $`\delta'_l`$ vanish.

*The norms hold over the integers.* By Lemma 9(iii), the centered form $s_j$ has coefficients of size at most $`160\eta<q/2`$. The vector $\bar{c}s_j-\bar{z}$ is 0 modulo $q$, and its entries are smaller than $q$ by (W1). So $\bar{c}s_j=\bar{z}$ in $R$.

At our parameters, $160\eta$ is too loose a bound to keep the squares of $s_j$ below $q$. But $\bar{z}$ is much shorter, so we multiply the equation for $h_f$ by $`\bar{c}\bar{c}^{*}`$. For a block of column $j$, let $w$ run over its rows $x$, or over $2x-\mathsf{J}$ for bits. Then the $\bar{c}w$ are rows of $\bar{z}$ or of $2\bar{z}-\bar{c}\mathsf{J}$, with total norm at most $4\beta+2\Omega\sqrt{N}$. As $\delta_f=0$,

```math
\bar{c}\bar{c}^{*}(h_f+h_f^{*})-2\sum(\bar{c}w)(\bar{c}w)^{*}\equiv 0\pmod q.
```

A coefficient of a product is at most the product of the norms, and $`\Vert\bar{c}\bar{c}^{*}\Vert\le 2\Omega\cdot 12`$. So by (W2) the left side is 0 in $R$. As $R$ is a domain, $`h_f+h_f^{*}=2\sum ww^{*}`$, and $`\mathrm{ct}\,h_f=\Vert w\Vert^2`$. For digits, (N) now gives the norm bound. For bits, $N_f$ odd integers whose squares sum to $N_f$ are all $\pm 1$. ∎

Lean proves two steps of (c). One is reading at extra points: a false sumcheck polynomial rarely passes, however its values are read (`node_read_pass`, `two_rounds`), the gadget point recomposes planes (`gadget_node`), and powers of $\tau$ batch the clauses (F) (`ring_switch`). The other is the passage from congruences to exact norms and bits, in this ring and under (W1) and (W2) (`chal_cancel_lift`), which hold for the layout below (`chal_cancel_lift_layout`).

**Corollary (the merge proof with a pin).** Send only the $U_j$ first, draw the pin map of Lemma 4(i) as a fifth challenge, and send the pins $F_j$ with the $h_f$, to be checked as in Section B. With the messages in the clear, Theorems 2 and 3 apply with $B=\beta$, $e=\varepsilon_1+\varepsilon_2+\varepsilon_3$, $\mu=1/|C|$ and $\delta\le n/q^{64}$.

*Proof.* Slopes with $AW_j=U_j$ are views, and (c) is the hypothesis on the middle. ∎

### A child's check is a system

Most of the check is linear in the child's body, and the last check of (S) is a clause (G). The child's norm bounds follow from the parent's own block bounds. The checks on constant terms take a little more work. We copy the values concerned to a slice where the clauses (F) can reach them, and add slack to make each inequality an equation.

A parent has two *child slots* $I=1,2$. Each has an instance and, with symbols, a value $\xi_I\in R_q$. A *layout* places the following for each slot.

- The cells lie in distinct rows of digit blocks, with the planes of $V_t$ at rows $(t,0),\ldots,(t,P-1)$ of column $j_I$.
- The response is read as $`z_I=\sum_j\vartheta_{Ij}s_j`$ with fixed integers $\vartheta$, either from two digits as $s+bs'$ or from chained digits.
- Bit blocks hold 320 rows $\mathsf{b}$ for the $\mathrm{bits}(p_i)$, and $\mathsf{l}$ slack bits for each digit block.
- One more ring element $\mathrm{cp}$, the *copy*, is written in $P$ planes on a slice $\iota_1=0$. Its 32 coordinates must hold four values of $\psi_1$ and one value for each block, so we require that the shape have at most 28 blocks.

Let $J(I)$ be the set of columns that hold the cells and the response. These sets may overlap. The clauses for slot $I$ are:

1. Of type (L): $`p_i=\sum_{t<40}2^t\mathsf{b}_{i,t}`$ and $`A_2\mathsf{b}_i=d_i`$; (P); the first and third checks of (S), with $\psi_1(r_1)$ by Lagrange interpolation; (O), with $`Az_I=\sum_j\vartheta_{Ij}As_j`$; and that the body has symbol $\xi_I$.
2. Of type (G): the last check of (S), with the child's $\omega_t(r_1,r_2)$ as $\omega_t^I$, and with $V_t=v_t-\text{mask}$ expanded.
3. Of type (L): that the coordinates of $\mathrm{cp}$ are the $\psi_1(n_1+a)$ and the $`\mathrm{tr}(h_f)+[\mathsf{b}'_f,w_f]`$. Here $`\mathsf{b}'_f`$ is the row with the slack bits of $f$, and $w_f$ has the powers of 2 at their places, or is 0 for a bit block. Of type (F): that $\langle\mathrm{cp},\epsilon_e^{\vee}\rangle$ equals the matching $`\kappa'_a`$, $S_f^2$ or $N_f$.

A third slot, the *application* slot, holds the payload in columns $J(3)$. It has clauses (L) and (F), whose data are functions of a public input. So the payload's statement consists of linear equations and block bounds. A Boolean circuit is written on a bit block, with gates such as $x_1+x_2=x_3+2x_4$, which makes $x_3$ the XOR of $x_1$ and $x_2$, and $x_4$ their AND. The layout below has 9,984 such bits, of which the clauses (F) reach 3,328. One BLAKE3 compression [takes](../../code/recursion/four-coin-merge-node/tools.out) about 22,000, with such a gate for each XOR and one equation for each 32-bit sum.

Finally, let $S^{(i)}$ be the bound of the block that holds plane $i$ of an element of $h$ or of $y$. For both child slots we require

```math
\beta\ge\sum_j|\vartheta_{Ij}|\Big(\sum_{f\subseteq j}S_f^2\Big)^{1/2},\qquad S_c^2\ge\sum_{f\text{ holds cells}}S_f^2,\qquad H\ge\sum_i\mathsf{B}^iS^{(i)},\qquad\eta\ge 2\sum_i\mathsf{B}^iS^{(i)}.
```

**Lemma 10 (closure).** If integral columns satisfy the parent's system, then the body read from $J(I)$ is valid for the instance of slot $I$, and has symbol $\xi_I$. The bounds $\beta,S_c,H,\eta$ depend only on the $S_f$, so they are the same at every depth.

*Proof.* Coordinates, $\mathrm{tr}$, and multiplication by elements of $R_q$ or $`\mathbb{Z}_q[Y]`$ are $K$-linear, and for a mask $\mathsf{m}$ we have $`\mathrm{tr}(\omega(v-\mathsf{m})(v-\mathsf{m})^{*})=\mathrm{tr}(\omega vv^{*})-2[v,\omega\mathsf{m}]+\mathrm{tr}(\omega\mathsf{m}\mathsf{m}^{*})`$. So the clauses have the stated types, and give (P), (O), the symbol and three checks of (S).

A sum $`\sum 2^t\mathsf{b}_t`$ of bits lies in $[0,2^{40})\subset[0,q)$. So it is the residue of $p_i$, its bits are the canonical ones, and (D) holds. The four norm bounds of (N) are triangle inequalities, where for $y$ a sum of 4 coefficients is at most twice the norm.

As $`\langle\mathrm{cp},\epsilon_e^{\vee}\rangle=\mathrm{ct}\,\mathrm{co}_e(\mathrm{cp})`$, the second check of (S) holds, and $`\mathrm{ct}\,h_f+\text{slack}\equiv S_f^2`$ with $`0\le\text{slack}<2^{\mathsf{l}}`$. By (W3) this congruence, and the one with $N_f$, hold over the integers. ∎

### A layout that fits

Take $k=10$ columns on a grid with $n_1=15$ and $n_2=26$, so that $n=390$. Let $\mathsf{B}=32$, $P=8$, $b=21$ and $\mathsf{l}=24$. We use 4 planes for $y$ and 5 for each $h_f$, of which the last is the *top* plane and the others are *low*. A body then has 680 masked cells, 86 low cells (counting the two nonces) and 24 top planes, so that $n_c=790$ and $\ell=1{,}180$. Two bodies fit in twelve blocks:

| Columns | Contents |
|-|-|
| 1 to 4 | The low and the high digit of each child's response |
| Two of 5 to 8 | For each child, 382 masked cells and the copy |
| The other two | For each child, the other 298 masked cells and the low cells |
| 9 | Three blocks: the payload (3 slices, including slice 0, or 9,984 bits), the top planes (2 slices), and bits (10 slices) |
| 10 | Bits |

So $|J(I)|=5$. All clauses can have independent weights, and $E$ may be as large as $2^{17}$.

A body that is merely valid may be too long to fit these blocks, since Lemma 10 loses a little in each triangle inequality. So we ask more of a body that is handed on. It is *tight* if it is valid and:

- $\Vert z\Vert\le\beta_h$, and $`\mathrm{ct}\,h_f\ge 0`$ for all $f$;
- each of the two groups of masked cells has mean square at most $1.05\cdot 85.5$, where 85.5 is the mean square of a uniform digit;
- the low cells have coefficients of size at most 16, and the top planes have squared norm at most $S_t^2/2$.

The blocks for a response have the bounds $S_0=10\sqrt{N}$ and $S_1=(\beta_h+S_0)/21$, and the block of top planes has $S_t$. Columns 5 to 8 have the bounds that the caps above imply, with 17 allowed for each coefficient of the copy. All squares are rounded up.

It remains to choose $\beta_h$ and $S_t$ so that tight children give a tight parent. The columns have squared norm at most $\mathsf{E}=\sum S_f^2+\sum N_f$ in all. We solve

```math
\beta_h^2=45\mathsf{E},\qquad\frac{S_t^2}{2}=\Big(\frac{\bar{y}}{32^3}+\frac{16}{31}\sqrt{1536}\Big)^2+\Big(\frac{\bar{h}}{32^4}+\frac{16}{31}\sqrt{1536}\Big)^2,
```

where $\bar{y}^2=2.5\cdot 8.3\cdot 3.54\cdot\frac{213\cdot 134}{4}\mathsf{E}$ and $\bar{h}^2=64(\sum S_f^4+\sum N_f^2)$ are our allowances for $y$ and the $h_f$. [We compute](../../code/recursion/four-coin-merge-node/layout.py) these values, which leave (W1) to (W3) below $q\approx 2^{40}$:

| | $\beta_h$ | $\beta$ | $S_t$ | $\eta$ | $H$ | (W1) | (W2) | (W3) | $8\Omega\beta$ | $2S_c$ |
|-|-|-|-|-|-|-|-|-|-|-|
| $\log_2$ | 15.40 | 15.54 | 8.21 | 24.56 | 28.56 | 38.05 | 38.32 | 28.62 | 22.35 | 12.70 |

The error of one merge proof, $\varepsilon=\varepsilon_1+\varepsilon_2+\varepsilon_3+k/|C|$, is then at most $2^{-133.28}$.

**Lemma 11 (completeness for malicious tight inputs).** Let both children be tight, with symbols $\xi_I$. Let the payload be valid, and all the parent's challenges independent of these inputs. Then the honest columns satisfy the system. The parent's cells meet the caps of a tight body except with probability 0.42, and each choice of the last nonce gives $\Vert z\Vert\le\beta_h$ with probability at least $1/5$. For all keys but a share $2^{-2000}$, whatever the inputs, some $\mathrm{bits}(p_i)$ is undefined with probability at most $2^{-22.8}$.

*Proof.* Balanced digits meet $S_0$ and $S_1$, the caps give the other blocks, and $`0\le S_f^2-\mathrm{ct}\,h_f<2^{24}`$ fits in the slack bits. The equations of (P), (S) and (O) are the identities in the proof of Theorem 5, with every $\delta$ equal to 0.

By Lemmas 2 and 9(iii) and Markov's inequality, the packed $y$ has norm at most $\bar{y}$ except with probability 0.4. Lemma 9(vi) gives $\bar{h}$. Low digits in $[-16,15]$ move each of the 1,536 top coefficients of $y$, and of the $h_f$, by at most $16/31$.

A masked value is uniform modulo $q$ given everything before, since its mask is independent of the message. Except with probability $2^{-19}$ in all, these values lie in the window of $32^8$ where the digits are independent and uniform. Their squares have mean 85.5 and variance $0.805\cdot 85.5^2$, so Chebyshev's inequality gives 0.016 for the two groups together. Lemma 9(v) and Markov's inequality give the claim about $z$. The looser bounds of (N) follow from the tight caps as in Lemma 10.

For the last claim, fix $i$ and one coefficient of $p_i$. It is a linear form over $`\mathbb{F}_q`$ in the masked cells $x$ of message $i$, plus a shift that depends on the other cells. Every message has at least 220 masked residues. So $x$ is uniform on at least $q^{220}$ vectors that are distinct modulo $q$, and it is independent of the shift. Over the key, the form is uniform, so it maps two distinct vectors to the same value with probability $1/q$. By the leftover hash lemma, its value at $x$ has a mean statistical distance below $q^{-109}<2^{-4000}$ from uniform. By Markov's inequality, all 1,024 distances are below $2^{-1000}$, except for a share $2^{-2000}$ of the keys. A uniform residue is at least $2^{40}$ with probability $141/q$, and $`1{,}024\cdot 141/q<2^{-22.85}`$. ∎

After any failure the prover retries, by changing a nonce or a byte of the header (Section G). Whoever makes the inputs can grind them against the prover's first tries. Arranging $t$ failures in a row at a rate $p$ costs about $p^{-t}$ attempts. So we estimate that $Q$ attempts force about $0.8\log_2Q$ restarts, or $3.1\log_2Q$ nonces. The estimate takes the tries as independent. Lemma 11 does not cover ground inputs, since it needs challenges that are independent of them.

## G. Trees of merges

Theorem 5 needs a system that is fixed before its challenges. A parent's system depends on its children's instances, so we hash all of those, with the public input, into a *state* from which the parent's challenges are derived. This also orders the oracle queries, with children before their parents.

### What is hashed

A finite table lists *identifiers*, each of which names a map from public inputs $\mathsf{x}$ to application clauses. All share one shape, one layout and one uniform key, whose name is part of every identifier. The random oracle $G$ takes typed inputs. Every input also carries the name of one fixed parameter set, which covers $q$, $C$, $(D_1,D_2)$, all bounds and caps, whether symbols are used, and the length $\lambda$ of a state in bits. We omit it below. If the oracle also expands the key, as in the prototype of Section H, it does so on inputs of a type of their own, and the reduction answers those with the given key in all its runs.

- A *token* is what a parent knows of a child: $(\mathrm{st},d_1,\ldots,d_4,\text{public coefficients},h,\nu',\xi)$. Here $\mathrm{st}$ is the child's state, and the integers $h\ge-1$ and $\nu'\ge 1$ are its height and size. Without symbols, $\xi$ is empty.
- A *header* is $`(\mathrm{id},\mathsf{x},\text{retry byte},\mathrm{tok}_1,\mathrm{tok}_2)`$, and its state is $\mathrm{st}=G(\text{header})$. Its height is 1 plus the larger height of its tokens, and its size is 2 plus their sizes. A *node* is a header with digests.
- The challenges are $\rho_i=G(y_i)$, where $y_i=(\mathrm{st},d_1,\ldots,d_i)$ for $i=0,\ldots,4$. They consist of independent blocks of oracle output, and are not expanded from a seed. So a token defines an instance, and a header defines a system.
- The *base* header stands for a missing child, and has no slots and no clauses. Its token, with $h=-1$ and $\nu'=1$, is made from zero columns by a public rule, retried until tight. These queries open every run, and are counted.

A mergeable proof is a *top* node with its body. Its *history* is a set of headers, and each child slot is marked as *expanded* or not. The verifier checks the formats, and then:

1. that the body is tight for the instance computed from the top node;
2. that the top header's height and size are at most the consensus caps $L$ and $\nu$;
3. for each expanded slot, that the token's state belongs to a header in the set other than the base, and that its public coefficients, height and size are those computed from that header.

The computed fields need not be sent, since the verifier can work from the bottom up. A slot that is not expanded holds the base or a cut, and claims nothing about a subtree. A cut's token travels in full. If application clauses have $L'=0$, the $`\mathrm{wt}_j`$ depend only on $\rho_1$ and on whether the child is the base, so a token carries that one bit in their place.

Sizes count the slots of the unfolded tree, including repeats and cut history. Anyone can raise the height and the size of a proof until the result cannot be merged again. The cap $\nu$ matters only for extracting many payloads with symbols.

Three attacks on weakened rules show why these details matter, and [we run each](../../code/recursion/four-coin-merge-node/attacks.cpp) against the prototype of Section H, with the rule and without it.

- *With $\mathsf{x}$ left out of the header,* the weights do not depend on it. After seeing them, the prover moves $\mathsf{x}$ within the kernel of its weight, and the proof is accepted for a false input.
- *With the public coefficients of a cut's token left out,* the same holds for them. The prover takes a sibling that fails its first check of (S), and chooses the cut's $\kappa_0$ to cancel the error in the weighted sum.
- *With $`q<2^{40}`$,* a residue $r$ below $2^{40}-q$ has a second list of bits, that of $r+q$. A child whose digest hashes that list fails (D), and yet satisfies its parent's clauses.

### Extraction from a tree

A *run* consists of the adversary, the verifier, and a selector that names some *target* headers, reachable from the top along expanded slots. All honest history counts as part of the adversary, which has no advice about the key or the oracle. The extractor *fails* if the proof is accepted, and for some target it finds no integral columns $J(3)$ that satisfy the application clauses and block bounds.

We wrap the run so that it asks $`y_0,\ldots,y_{i-1}`$ before $y_i$, and $y_0,\ldots,y_4$ of both tokens before a header. Let $Q$ bound the fresh queries of each of these six kinds. Let $T$ bound the total time of the run, one prover's work (centering, checks and the sets $`\mathrm{Bad}_i`$), and a share $1/(4\ell)$ of one Reed–Solomon decoding.

**Theorem 6 (extraction from a tree).** Let solutions have level $\mathcal{W}$, let $w=\max_I|J(I)|$, and let $L\ge 3$. The extractor fails with probability at most

```math
2Q^22^{-\lambda}+3\mathsf{C}Q\varepsilon+Q\zeta+2\sqrt{fQT/\mathcal{W}}.
```

- (a) *Without symbols,* $\mathsf{C}=1$, $\zeta=0$ and $f=8(k+1)\sigma w(\tilde{c}^L-1)/(\tilde{c}-1)+12k+11$. Here $(\sigma,\tilde{c})$ is $(1,w+1)$ for one target, and $(3,2w+2)$ for any set of targets. The extractor's expected time is at most $(1+fQ)T$.
- (b) *With symbols,* take $\alpha,\Psi,\mathsf{C},\Gamma$ from Lemma 8(a) for one target, and from Lemma 8(b) with $\sigma=3$ for any set. Then $f=5(k+1)\Gamma+(15k+12)\mathsf{C}$, and $\zeta$ is the largest value of $2.5(1+\Psi)(1.68/\alpha+3)^2/q^4$ on an item with a symbol. The extractor's expected time is at most $(1+wQ+(1+w)Q\max\mathsf{n})T$.

The four terms are for colliding states, bad challenges, coincidences in the reader, and Module-SIS. For one target in our layout, $f$ is about $88\cdot 6^L$ without symbols, and $55\Gamma+324$ with them.

The main difficulty is that the sets $`\mathrm{Bad}_i`$ depend on the views, which are extracted only after all the challenges are known. So when a challenge turns out to be bad, we rewind to just before it, and extract until this happens again. If the views or the cells have changed, we have a solution. If they have not, the bad set was in effect fixed in advance, and is rarely hit.

*Proof.* We fit the run to the model of Theorem 4. Of the top body we use only that it is valid.

*Items.* Call a run *proper* if no answer to a header equals an earlier one, or a state inside an earlier query. Every such state lies in an earlier query $y_0$, so a run is proper except with probability $2Q^22^{-\lambda}$. There are items only if the run is accepted and proper.

Walk breadth first from the top, along expanded slots. The first node met with a given header is its *representative*, and takes its parent and slot from the walk. The items are the representatives that are targets or their ancestors, and one application item in slot 3 of each target. So $Q'=2Q$. Different representatives have different states, and share no query.

In a proper run, a representative's header is older than every query that contains its state, and the challenges of its tokens are older still. So the prefix at any fork $y_i(p)$ fixes the system of $p$, its earlier challenges, and the height and size of $p$ and of its slots. By the verifier's checks, heights rise along $\mathrm{par}$, and a node has the height and size written in its slot. Hence the weight $\mathsf{w}=1+\Phi(v)$ of the item $v$ in slot $I$ of $p$ is fixed by $I$ and any fork of $p$, and also by any fork of $v$.

*Reading a slot by rewinding.* $\mathrm{Get}(\text{top})$ is the given body. Suppose that slot $I$ of $p$ holds an item, and that $\mathrm{Get}(p)$ returns a body. $\mathrm{Loop}(p,I,j)$ forks at $y_4(p)$ with $`c_{-j}`$ fixed. It draws continuations until some item $p'$ has this last query and an item in slot $I$, and $\mathrm{Get}(p')$ returns a second body. If the cells differ, it has a solution. If $`c'_j=c_j`$, it *collides*. Otherwise it returns the view of Theorem 5(a).

The procedure $Y(p,I)$ runs the loops for $j\in J(I)$ and centers the views. It returns the body or payload that they hold, if this meets the conclusion of Lemma 10 or the application's relation. Application items have no symbol, and their Get is Get at the parent followed by $Y$. In (a) the same goes for all items but the root, and $\Psi=0$. The recursion ends because heights rise.

*Reading a slot from symbols.* In (b), a node $v$ other than the root has the fork $s(v)$ at $y_4(v)$, with $c$ fixed and $\mathsf{a}$ fresh. A continuation is useful if some non-root item $v'$ has this last query, and it shows the $\xi$ of that item's token. A word is valid if its centered form is a valid body, which depends only on the fork. $\mathrm{Get}(v)$ is the reader.

To define $`o^{*}`$, give each such fork a sequence of independent continuations, drawn in advance, with Get and $Y$ run at the parent of $v'$. Let $`o^{*}`$ be the first body returned. If none can be, all useful trials are junk. Multiply Lemma 6(b) by $1+\Psi$ and sum over forks, to get (Dec) with $\varepsilon_D=Q\zeta$.

*The solver.* The experiment $X(p,I)$ runs $\mathrm{Get}(p)$ and $Y(p,I)$. If $Y$ fails after a successful Get, it runs the loops for the remaining columns. If all $k$ loops return views, their centered form violates the system, by Lemma 10. So Theorem 5(c) gives a least $i$ with $`\rho_i\in\mathrm{Bad}_i`$. The *outcome* is then $(i,\varsigma)$, where $\varsigma$ consists of $W$ and the cells of messages 1 to $i$.

$\mathcal{B}(v)$ runs $X$ at the slot that holds $v$. After an outcome, it draws continuations of the fork at $y_i(p)$, with none of $\rho_i$ fixed. In each it runs $X(p',I)$ for the item $p'$ with that query, if there is one and its slot $I$ holds an item. It stops at an outcome $(i,\varsigma')$. If $\varsigma'\ne\varsigma$, Theorem 5(b) gives a solution.

If instead $Y$ returns a body $o$ in (b), then $\mathcal{B}(v)$ evaluates the sequence at $s(v)$ as far as $`o^{*}`$. If $`o\ne o^{*}`$, Theorem 5(b) gives a solution, and if $`o=o^{*}`$, the item is true. Let $\mathrm{Bad}(v)$ be the event that one of the first $X$'s own loops collides, or that $\varsigma'=\varsigma$. This proves the first part of (Lift).

*The error.* In each loop, the original run is itself a trial at that fork, independent of the later trials. So, as in Lemma 3(b), a collision has probability at most $1/|C|$ per fork, slot and column. For a slot and a fork of round $i$, let $\mathsf{p}$ be the probability of an outcome with this $i$. Let $\mathsf{m}$ be the distribution of its $\varsigma$, and $`\varsigma^{*}`$ a most likely value. Then $\varsigma'=\varsigma$ has probability

```math
\mathsf{p}\sum_{\varsigma}\mathsf{m}(\varsigma)^2\le\mathsf{p}\,\mathsf{m}(\varsigma^{*})\le\Pr[\rho_i\in\mathrm{Bad}_i(\varsigma^{*})]\le\varepsilon_i.
```

With three slots, $\varepsilon_B=3Q\varepsilon$.

*The time,* in units of $T$. Take a family of loops, one for each fork and slot. Suppose that each is entered with at most the probability that a trial succeeds, and that a trial costs 1 plus some inner cost. By Wald's identity, a loop costs at most one trial on average. The weight $\mathsf{w}$ is fixed by fork and slot, and a continuation is distributed as the run. So the family's weighted cost is at most $3\mathsf{C}Q$, plus the expected weighted inner cost over the items of one run.

Let $`\mathsf{G}=\mathbb{E}\sum_v\mathsf{w}\cdot\mathrm{cost}(\mathrm{Get}(\mathrm{par}\,v))`$. The experiments $X$ cost $\bar{X}\le(1+k)\mathsf{G}+3k\mathsf{C}Q$ in all. The retries cost at most $3\mathsf{C}Q+\bar{X}$ for each of the three rounds, and the sequences in (b) at most $\mathsf{C}Q+\bar{X}$. In (b), $\mathsf{G}\le\Gamma Q$ by Lemmas 6(a) and 8. A reader makes at least $4\ell$ trials, which pay for its decoding.

In (a), let $O_h$ be the expected cost of Get summed over the nodes of height $h$ that are items, and $N_h$ the expected number of last-round forks of height $h$. Those nodes' children, other than application items, cost at most $\tilde{c}O_h+2wN_h$. So all $O_h$ are finite, by downward induction. With $u_0=1$ and $`u_h=1+\tilde{c}u_{h-1}`$, we get

```math
\sum_hu_hO_h\le\sum_{h\ge 1}u_{h-1}(\tilde{c}O_h+2wN_h).
```

Hence $`\sum O_h\le 2wu_{L-1}Q`$, and $\mathsf{G}\le\sigma\sum O_h$. Theorem 4 now gives the bound. The extractor itself runs Get only on the application items. That costs at most $\bar{X}$ in (a), and the same count without weights gives the time in (b). ∎

The same bound holds if a run has several accepted proofs, with targets under any of them. Take the union of their histories, and call a slot expanded if any of the proofs expands it. The walk then starts from all the tops at once, so every root has a given body, and every count is still a sum over forks.

### Shorter digests

Hashing the digests would leave fewer bytes on chain. Let $d_i$ be a further function of $`A_2\,\mathrm{bits}(p_i)`$, made of a bit decomposition, an SIS matrix, and hash calls on most of the result. The matrix, and a uniform salt for the hash, join the key. Suppose that a layout forces $d_i$ to be this function, by clauses on bit blocks whose values as integers stay below $q$. Then the proofs of Theorems 5 and 6 stand, with collisions of the added maps counted as solutions. The birthday search puts $\mathcal{W}$ at about $2^{128}$ or less for 32-byte outputs.

Finding such a layout is open. Constraints modulo another prime would violate the condition on size. And since clauses (L) are $K$-linear, an integer constraint outside the slices $\iota_1=0$ is repeated over the eight coefficients of $\mathbb{Z}[Y]$.

## H. Costs

[A short script](../../code/recursion/four-coin-merge-node/layout.py) computes the block sizes, the size of a body and the table of bits below.

### The matrices

The ring, modulus and ranks are our own. By the core-SVP estimate, the three matrices have these BKZ block sizes, against 638 for ML-DSA-65. At these radii and this modulus, each rank is the least that reaches 638. For $A_2$ we use the largest norm of a ternary vector.

| Matrix | Ring degree | Rank | Radius | Block size |
|-|-|-|-|-|
| $A$ | 128 | 6 | $2^{22.35}$ | 649 |
| $A_1$ | 128 | 2 | $2^{12.70}$ | 678 |
| $A_2$ | 8 | 9 | 101 | 697 |

### Bytes

With its short parts at the entropy of a Gaussian, a body takes 115 kB, or 120 kB at the tight caps. The response is 57 kB of the 115, and the masked messages are 54. History and public inputs come on top. Four digests of 360 bytes make the 1.44 kB that a merge leaves on chain. Without the $`\mathrm{wt}_j`$, a token takes 11 kB: the digests, ten $\Lambda_j$ of 640 bytes, and ten $\omega_j$ of half that, since conjugation fixes them. Each header hashes two tokens.

The payload is only 1,248 bytes, so a list of the payloads would be shorter than the list of digests, and could be checked directly. A single proof for all the payloads keeps nothing per merge, but cannot be merged again. For example, LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341), proves $2^{20}$ constraints in 58 kB.

### A prototype

[Our prototype](../../code/recursion/four-coin-merge-node/README.md) has the layout of Section F and the verifier of Section G, with BLAKE3 for the oracle, which also expands the key. It draws residues from 40 bits, and so misses 141 of the $q$ values. That is the uniform distribution, conditioned on a likely event: the 593,920 residues of a uniform key are all below $2^{40}$ except with probability at most $593{,}920\cdot 141/q\approx 2^{-13.7}$, and a challenge has fewer residues. So $1/\mathcal{W}$, the $\varepsilon_i$ and $\zeta$ grow by a factor below $1+2^{-13}$. A digest fits in 360 bytes only if its 72 residues are below $2^{40}$, so the verifier refuses other digests, and the prover retries with probability $288\cdot 141/q\approx 2^{-24.7}$.

The sample payload is 9,984 bits with a given image under a matrix and a given number of ones in one slice. [The tests](../../code/recursion/four-coin-merge-node/tests.out) merge to depth 64 with repeats and cuts, and along a path to height 1,024. Bodies take 114.1 to 115.7 kB, or 119.2 kB for a child near its caps. The tests also refuse changed proofs, columns that violate the system, and parents of invalid children, and [they notice](../../code/recursion/four-coin-merge-node/mutants.out) each of 63 weakenings of the verifier.

These are [the median times](../../code/recursion/four-coin-merge-node/merge_times.out) without symbols, in milliseconds on one core of a Xeon 8375C.

| Step | Time |
|-|-|
| A merge of two received proofs, in all | 19 |
| Decoding an input | 0.51 |
| Validating an input's node | 1.0 |
| Checking that a body is tight | 1.4 |
| Proving | 13 |
| Encoding the new body | 0.55 |
| Validating a history, per merge | 0.83 |

A merger must also validate any history that it has not cached. Retries at the rates that Lemma 11 allows would add 8.5 ms, not counting any grinding. In the tests, no parent of two children near their caps needed a retry. [Wide aggregation of hash-based proofs](../short-proofs/wide-aggregation-level.md) takes about 10 ms per proof.

Symbols leave the number of cells unchanged. Per child, they draw $\ell$ extra elements of $K$ from the oracle (23.6 kB) and cost every validator $\ell$ products in $K$. Computing the symbol costs the merger $32\ell$ products. With symbols, validation needs 1.1 ms per merge, and merge time barely changes.

### Bits

At $Q=T$, the last term of Theorem 6 reaches 1 at $(\log_2\mathcal{W}-\log_2f)/2-1$ bits, and with $\lambda=256$ the other terms are then far smaller. Here are the values at $\mathcal{W}=2^{186}$, $k=10$ and $w=5$. For all targets we take a full binary tree, with $\nu=6\cdot 2^L$.

| Depth $L$ | 5 | 10 | 20 | 1,024 | 65,536 |
|-|-|-|-|-|-|
| One target, no symbols | 82.3 | 75.8 | 62.9 | none | none |
| One target, symbols | 81.3 | 80.9 | 80.4 | 77.6 | 74.6 |
| All targets, no symbols | 79.6 | 70.6 | 52.7 | none | none |
| All targets, symbols | 79.8 | 78.6 | 76.0 | none | none |

For one target, each level costs 1.3 bits without symbols. With them, each doubling of the depth costs about half a bit. Symbols give more bits from depth 6 for one target, and from depth 5 for all. In the last row, "none" comes from the size of a full tree. With the cap $\nu=2^{32}$ that row has 72.3 bits at depth 1,024 and 70.8 at depth 65,536, and the prototype's caps, $L=1{,}024$ and $\nu=2^{62}$, give 64.8.

The statistical error per query, $3\mathsf{C}\varepsilon+\zeta$, is about $2^{-131.7}$ without symbols. With symbols and one target, it stays below $2^{-130.6}$ up to depth 1,024. For all targets it is $2^{-125.3}$ at depth 10, $2^{-120.8}$ at depth 20, and $2^{-86.7}$ at the prototype's caps.

Larger matrices gain half a bit for each bit of $\log_2\mathcal{W}$. If collisions of a salted 256-bit hash count as solutions, whether in the digests or in the application, then $\mathcal{W}$ falls to $2^{128}$ and every entry in the table loses 29 bits.

The extractor's own expected time, which is at most $(1+fQ)T$ in both cases, counts against any use of the payloads. Suppose that every valid payload of a target would solve a search problem of level $\mathcal{W}'$, whose instance joins the key. Lemma 7, with one run of the extractor as a try, then bounds the probability that a proof with such a target is accepted: it adds $2\sqrt{(1+fQ)T/\mathcal{W}'}$ to the bound of Theorem 6. So for that claim the count of bits holds, to within a bit, with the smaller of $\mathcal{W}$ and $\mathcal{W}'$ in place of $\mathcal{W}$.

### Would the other tools help?

A pin lowers the radius to $2\beta$, but we prove this only for one merge with its messages in the clear. Extending it to digests and trees is open. If it extends, the rank of $A$ could fall from 6 to 4 at our $\beta$. That drops 20 masked ring elements and adds 10 pins, which saves 6.4 kB, and a fifth digest leaves 360 bytes more on chain. But the pin's reduction is looser. By the count after Theorem 3, [rank 4 gives](../../code/recursion/four-coin-merge-node/tools.py) 80 bits for one merge, against 88 without a pin. Rank 5 makes up the loss, and saves nothing.

Chained digits save a column but have larger digits. [We compute](../../code/recursion/four-coin-merge-node/chained.py) that at rank 6 and $b=12$ they take the body from 115 to 120 kB and the radius to $2^{24.8}$. That radius needs rank 8 and 132 kB, and the larger $\beta$ violates (W2).

### The shortness test beside tensor trains

In the test of [Geng and Plançon](https://eprint.iacr.org/2026/2146), each output has its own independent weights, and a sumcheck verifies the outputs. With two layers, an output's weights form a random matrix whose rank is at most a parameter, the *internal rank*.

For two layers of scalar entries and error $2^{-133.59}$, their bound at internal rank 4 [needs](../../code/recursion/four-coin-merge-node/layout.out) 147 outputs, where we need 346. On an $n\times n$ grid they then draw $1{,}176n$ ternary challenges, and we draw about $349n$ bits, signs included. At internal rank 1 their figures are 322 and $644n$. So our test trades a longer output for fewer challenges and a single set of rank-one weights. Theirs scales better to many layers, since our degrees grow by a factor of 1.6 with each.

## I. Credit and limits

**Credit.** The extra points of $g_1$ are LaBRADOR's step for constant terms. A sumcheck over $R_q$ that runs in a subfield, after a random linear map onto it, is also in [Osadnik](https://eprint.iacr.org/2026/1809)'s PikkuFold, which adapts it from RoKoko, by [Klooß, Lai, Nguyen, Osadnik and Tucci](https://eprint.iacr.org/2026/575). [Kuriyama, Lai, Osadnik and Tucci](https://eprint.iacr.org/2025/2124) also check norms by a sumcheck. Lemma 7 is a folklore kind of argument, and [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) give general tools for concrete bounds in expected time. The loops of Theorem 6, and its way of fixing the bad sets, follow [extraction for release-then-fold](release-then-fold-extraction.md) and [the two-challenge lattice merge](two-call-lattice-merge.md). Its representatives follow [the page on one symbol per merge](kept-symbol-merge-node.md).

**Limits.** The masks of Section E are public, so they do nothing to hide the witness. A proof's shape, height and retry byte are visible too. Section B allows a secret mask, committed as $U_0$, but treats only its soundness. To hide anything, that mask, and so $B$, would have to be sized for the operator norm $\Omega\sqrt{k}$ of the whole fold on worst-case witnesses.
