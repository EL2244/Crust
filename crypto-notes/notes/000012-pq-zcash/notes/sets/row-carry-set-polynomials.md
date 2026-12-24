# Row carry: set polynomials in the leaves of a hash-based accumulator

Tachyon represents a multiset $S$ by the polynomial with those roots, $`f_S=\prod_{e\in S}(X-e)`$, so that set operations become algebra. The union of $`\{a,b\}`$ and $`\{c\}`$ is the product of $(X-a)(X-b)$ and $X-c$. Removal is a quotient, and $x$ is a member exactly when $f_S(x)=0$. Tachyon checks these identities when it merges, unmerges and splits sets. One example is the set in a *stamp*, which is a proof together with the published values that it covers. Each polynomial sits under a Pedersen commitment, whose openings are folded into the recursive proof. [Chapter 5](../../05-sets.md) has the background.

Can a hash-based proof check the same identities, at any depth, between provers who never meet? The plain way is to hash the input sets again inside the circuit, which costs about 4,900 hash calls for 8,000 elements. Here we put each set polynomial, as one more row, into a Merkle tree that the next step has to open anyway. We call this *row carry*. Proofs are then handed on unfinished, which makes them large and enlarges the circuit that merges them. With that counted, we compute from a cost model that a union which fits in one row costs about 510 to 1,140 hash calls whatever its size, so row carry beats rehashing only above roughly 850 to 1,900 elements. Where proofs are left open for other reasons, a union adds only 52 to 77 calls to the verifier. All these figures include field arithmetic, converted to hash calls.

We prove row carry sound against classical attackers in the random-oracle model, for proofs that are verified outside the circuit. Its use in recursion rests on a heuristic.

## The idea

A hash-based proof of the kind we use commits to a matrix whose *rows* are polynomials of degree below $k$. The prover evaluates every row on a domain several times larger than $k$, and builds a Merkle tree in which the leaf at $x$ holds the values of all rows at $x$. To test that the leaves are close to such a table, the rows are *folded* into one random combination $g$. The verifier opens a few dozen leaves, folds each in the same way, and compares the result with $g$.

Ordinarily $g$ is committed in a new tree and folded in turn, until what remains is small enough to send. We call the result a *closed proof*. An accumulation scheme stops early. It commits to $g$ and leaves that tree for the next step, its *parent*, to open. The tree, with one claim about its contents, is the *accumulator*. The parent's prover needs the matrix behind the tree, so the matrix travels with the proof, and the two together are an *open proof*.

Most of the cost of opening a leaf is its Merkle path, and the parent pays for those paths in any case. One more value in each leaf is cheap. So suppose that two children carry the set polynomials $L$ and $R$, and that their parent claims the union $O=LR$.

| Tree | The leaf at $x$ holds |
| --- | --- |
| First child | its folded rows at $x$, and $L(x)$ |
| Second child | its folded rows at $x$, and $R(x)$ |
| Parent | its folded rows at $x$, and $O(x)$ |

When the parent's verifier opens the children's leaves at $x$ to test the fold, it also sees the two set values there. It multiplies them and requires $O$ to take that value at $x$. This is one more claim about the parent's matrix, of the same kind as the claim about $g(x)$, and all of these are combined into the one claim of the new accumulator. No new path is opened.

It is less obvious that such spot checks make the identity exact. A malicious child can write anything in its leaves. The fold test shows only that they agree with some $L$ and $R$ on a fair part of the domain, and the product test shows only that $O$ agrees with their product on a fair part. These could be different parts: a child might fill half of its leaves from one set and half from another, with one half for each test.

That is why both tests use the *same* points. A prover must then make both hold on one large set. At rate 1/16, for example, the domain has $16k$ points and we draw 67. If both tests hold at fewer than $4.2k$ points of the domain, then all 67 pass with probability below $2^{-129}$. A property of Reed–Solomon codes, *mutual correlated agreement*, says that for almost every fold, each row of the leaves agrees with its own polynomial on that same large set. So $O-LR$ has at least $4.2k$ roots. Its degree is below $2k$, and so it is zero.

That probability was for one fixed $g$ and $O$. But the parent's own leaves can be half and half too, which would let it choose between candidates after seeing the 67 points. So each step states the values of its rows at one random point, after it commits to its tree and before the points for the tests are drawn. These values, the *pins*, single out one candidate, for these tests and for every later reader.

The same test handles removal, insertion and splitting. Over a binary field, a further identity certifies that a split sends each element to the side given by one linear bit of its value. That lets us route a large set without repeats into buckets, and prove a value absent by evaluating only the bucket where it would be (Sections E and F).

## What it costs

We count in *units*: one unit is one hash call, a BLAKE3 compression, proved in a circuit, and field multiplications are converted to the same scale. The field has $2^{256}$ elements, a full set has $2^{13}-1$, and the ranges for row carry run from rate 1/64 to rate 1/16. The 52 to 77 units above are the operations that [our prototype's verifier counts](../../code/sets/row-carry-set-polynomials/prover/counts.out). The circuit that would run this verifier is a design on paper. Its prices below are [computed](../../code/sets/row-carry-set-polynomials/prices.py) from the cost model of Section H, which underprices some work that open and closed proofs both need.

| Task | Row carry | With closed proofs |
| --- | --- | --- |
| A recursive step that merges two earlier merges | 7,559–8,825, with two unions | 6,543, with no sets |
| One union of full size | 508–1,141 | 1,482 with [stored polynomials](../short-proofs/stored-polynomial-oracle.md), each in its own tree; 4,900 or more by rehashing |
| Membership, in a set that a child already carries | 27–39 | 13–15, in a sorted Merkle tree |

Row carry's figure in the second line is half of its extra cost in the first, and a step with only one union pays 822–1,987 for it. In this model, then, row carry pays for bulk operations on large sets, though the extra cost may be larger against a tuned recursion on closed proofs (H.3). For single lookups, or for merging many small stamps, the alternatives of H.4 are cheaper.

Row carry also gives up some of what a Pedersen commitment offers. A carried set has no canonical name, since its name depends on the step that carries it, and the circuit has less access to the set (H.5). An open proof with two sets takes 1.4 to 1.5 MB in the prototype and hides nothing. In Tachyon's intended design, a wallet sends [a masked proof of 6.2 kB](../../code/shared/tachyon-sizes/) that an aggregator can merge, and only aggregators pass larger proofs, of about 145 MB, among themselves. To hide how a set was built, its holder has to close the proof and wrap it in a zero-knowledge one (D.4).

## Related work

The step is an accumulation scheme of a known kind, which defers a proximity test to the next step. [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) showed how to accumulate with Merkle trees and spot checks, and went on to Reed–Solomon codes in [Arc](https://eprint.iacr.org/2024/1731). [Kohrita, Nikolaev and Silva](https://eprint.iacr.org/2024/1993), [Baweja, Mishra, Mopuri and Shtepel](https://eprint.iacr.org/2025/737), [Bünz, Fenzi, Rothblum and Wang](https://eprint.iacr.org/2025/2065) and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) give further schemes, and we use the last of these for its notion of knowledge soundness. [Szepieniec](https://eprint.iacr.org/2024/1752) binds a tree to one polynomial by its value at a random point, as our pins do, an idea that comes from DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), by way of STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). Szepieniec's note merges STARKs to any depth and hands on one polynomial as the witness, where our open proofs hand on a matrix. It also observes that known zero-knowledge techniques keep this witness from revealing the traces. [Garreta et al.](https://eprint.iacr.org/2024/661) save paths by packing many polynomials into the same leaves. Deducing an identity from a large agreement set is the principle behind Ligero ([Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)) and Aurora ([Ben-Sasson et al.](https://eprint.iacr.org/2018/828)), and [Haböck](https://eprint.iacr.org/2022/1216) explains it for FRI.

[Papamanthou, Tamassia and Triandopoulos](https://eprint.iacr.org/2010/455) and [Canetti, Paneth, Papadopoulos and Triandopoulos](https://eprint.iacr.org/2013/724) verify set operations on committed set polynomials, and [Arun and Setty](https://eprint.iacr.org/2024/1605) carry commitments through a recursion. Sorting an epoch's values into buckets, so that one bucket can show a value absent, is Tachyon's design. Our partition is the binary-field analog of its split by quadratic residuosity. Separating roots by a linear bit is [Berlekamp](https://doi.org/10.1090/s0025-5718-1970-0276200-x)'s trace method ("Factoring polynomials over large finite fields", 1970). Our game idealizes recursion by making its oracle checks outside the circuit, and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) study recursion in related idealized models.

## What Lean checks

The [Lean files](../../lean/sets/row-carry-set-polynomials/) check the algebra: Lemma 4, the count of bad pin points for a list of given size, Lemmas 7 to 9, and the half of Corollary 1 that proves absence, for exact identities between rows. They show that agreement lifts back through the folds, taking mutual correlated agreement as a hypothesis. They also prove Lemma 6, without Certify, across a graph of any depth. This takes each step's agreement set as given, and for a partition the sides of its roots, which they derive separately from two hints, or from one if the input has no repeats. Theorems 1 and 2, and everything about digests, are proved on paper only.

## A. Definitions

### A.1 Codes, lists and linear claims

$F$ is a finite field with $q$ elements. Only the partitions and bucket filters, which rest on Section F, need characteristic 2.

**Rows.** Fix polynomials $w_0,w_1,\ldots$ with $\deg w_j=2^j$, and put $B_i=\prod_jw_j^{i_j}$, where $i_j$ is bit $j$ of $i$. Then $\deg B_i=i$. The monomial basis and the additive-FFT basis both have this form. A *row* of length $k$, a power of two, is a vector $c\in F^k$, which we identify with the polynomial $\sum_ic_iB_i$. If $k'$ divides $k$, cutting a row $g$ into blocks $g_j$ of length $k'$ gives $`g=\sum_jB_{jk'}\,g_j`$. So a long row can be stored as several short ones, and its value at a point is a linear function of theirs.

**Codes.** A step uses three Reed–Solomon codes: code 0 for its circuit's witness, code 1 for its children and code 2 for its output. Code $i$ has a domain $D_i\subset F$ of $n_i$ points, row length $k_i$ and rate $k_i/n_i=2^{-\beta_i}$, with $\beta_i\ge 2$. We require that $k_2$ divides $k_0$ and $k_1$. In an ordinary step codes 1 and 2 are the same, with row length $k$ and rate $2^{-\beta}$.

The *threshold* of code $i$ is $\alpha_i=1.05\cdot 2^{-\beta_i/2}$, a little above the Johnson bound, which is the square root of the rate. It is large enough to decide an identity between products of two rows, because

```math
\alpha_in_i=1.05\cdot 2^{\beta_i/2}k_i>2k_i.
```

**Words and lists.** A *word* with $m$ rows is any function $U:D_i\to F^m$. It stands for the leaves of a tree, honest or not. For a matrix $G$ of $m$ rows of length $k_i$, $G(x)\in F^m$ is the column of evaluations at $x$, and the *agreement set* is $`\mathrm{Ag}(U,G)=\{x\in D_i:U(x)=G(x)\}`$. The *list* $\Lambda_i(U)$ is the set of such $G$ with $|\mathrm{Ag}(U,G)|\ge\alpha_in_i$. Words are padded to a power-of-two number of rows by virtual rows, which come last, are zero by definition and are never committed or opened.

**Claims and folding.** A *linear claim* $(\Omega,\sigma)$ on $G$ says that the entrywise inner product $\langle\Omega,G\rangle$ is $\sigma$. "Row $i$ takes the value $y$ at $x$" is an example. *Batching* claims $`(\Omega_i,\sigma_i)_{i=1}^{\chi}`$ by $\gamma$ gives the single claim $(\sum_i\gamma^{i-1}\Omega_i,\sum_i\gamma^{i-1}\sigma_i)$.

For $r\in F$, the map $`\mathrm{fold}_r`$ halves the number of rows of a matrix or word: row $i$ of the result is $`G_{2i}+r(G_{2i+1}-G_{2i})`$. Folding commutes with evaluation at a point. Sumcheck carries a claim through a fold. The *round polynomial* of $G$ is $`h_G(Z)=\langle\mathrm{fold}_Z\Omega,\mathrm{fold}_ZG\rangle`$, which has degree at most 2 and satisfies $h_G(0)+h_G(1)=\langle\Omega,G\rangle$. In a *sumcheck round* on $(\Omega,\sigma)$ the prover sends $h$ of degree at most 2, and the verifier rejects unless $h(0)+h(1)=\sigma$. The verifier then draws $r$, and the new claim is $`(\mathrm{fold}_r\Omega,h(r))`$.

We can also read a matrix $M$ as one column vector and fold it by challenges $u=(u_1,u_2,\ldots)$ all the way to a scalar. We write $\tilde{M}(u)$ for the result, which is linear in $M$.

We need two facts about these codes. The first is that lists are short, so that a union bound over a list is cheap.

**Lemma 1 (list size).** $|\Lambda_i(U)|\le\ell_i:=\lfloor 10.25\cdot 2^{\beta_i/2}\rfloor$, for any number of rows.

*Proof.* Drop the index and let $\varrho=2^{-\beta}$. Take $\ell$ list members, and for each a subset of its agreement set of size exactly $\alpha'n=\lceil\alpha n\rceil$. Two members differ in some row, so two subsets meet in fewer than $k$ points. Let $c_x$ count the subsets that contain $x$. Then $\sum c_x=\ell\alpha'n$ and $\sum c_x^2\le\ell\alpha'n+\ell^2k$. Cauchy–Schwarz gives $\ell^2\alpha^{\prime 2}n\le\ell\alpha'n+\ell^2k$, so $\ell\le\alpha'/(\alpha^{\prime 2}-\varrho)$ with $\alpha'\ge\alpha$. The right side decreases in $\alpha'$, and at $\alpha=1.05\sqrt{\varrho}$ it equals $`1.05/(0.1025\sqrt{\varrho})<10.25/\sqrt{\varrho}`$. ∎

The second lets us undo a fold without losing any points of agreement. For one-row words $f_0,f_1$ on $D$, call $r$ *splitting* if there is a set $A\subseteq D$ with $|A|\ge\alpha n$ on which $f_0+r(f_1-f_0)$ equals a codeword, while $f_0$ or $f_1$ equals no codeword on $A$.

**Fact 2 (mutual correlated agreement).** For a code of rate $\varrho$, let $`\varrho_{+}=\varrho+1/n`$, $\eta>0$, $`\alpha>\sqrt{\varrho_{+}}+\eta`$ and $`\nu=\max(\lceil\sqrt{\varrho_{+}}/(2\eta)\rceil,3)`$. Then for any $f_0,f_1$, a uniform $r$ is splitting with probability at most

```math
\varepsilon^{\mathrm{mca}}=\frac{1}{q}\left(\frac{2(\nu+\frac{1}{2})^5+3(\nu+\frac{1}{2})(1-\alpha)\varrho_{+}}{3\varrho_{+}^{3/2}}\,n+\frac{\nu+\frac{1}{2}}{\varrho_{+}^{1/2}}\right).
```

This is the only cited result that Theorems 1 and 2 use. It is due to [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055), and we take it as [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) state it, in their Definition 4.3 and Theorem 4.12. Their statement is for the pair $(f_0,f_1-f_0)$, which consists of codewords on $A$ exactly when $(f_0,f_1)$ does. At our threshold and for $k\ge 2^7$ we may take $`\eta=\sqrt{\varrho_{+}}/22`$, which gives $\nu=11$. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) improve the bound, and another page gives [a short proof](../short-proofs/johnson-correlated-agreement.md) of theirs.

### A.2 The argument for the circuit

Besides operating on sets, a step proves that a circuit $C(\mathsf{x},T)$ accepts. Here $\mathsf{x}$ is the statement and $T$ is the witness, or *trace*, a matrix of $m_0$ rows of length $k_0$. We leave the circuit to a polynomial interactive oracle proof, *the PIOP*. It can be any public-coin protocol with field-element messages that ends by rejecting or by outputting linear claims on $T$. It includes any ring switching, which turns claims about bits into claims about the field elements that pack them.

We assume that the PIOP is perfectly complete and sound round by round. That is, there is a state bit $\mathrm{st}(\mathsf{tr},T)$, a function of the transcript so far, with four properties for every $\mathsf{x}$ and $T$.

1. On the empty transcript it is 1 only if $C(\mathsf{x},T)=1$.
2. A prover message never turns 0 into 1.
3. A challenge turns 0 into 1 with probability at most $\varepsilon^{\mathrm{piop}}$.
4. On a full transcript that was not rejected, it is 1 exactly when $T$ satisfies the output claims.

The step verifier folds the weights $\Omega$ of these claims itself. For a circuit with arbitrary wiring that work is linear in the circuit, unless the claims about its fixed description, the *index*, are deferred too, as [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) do. We do not model that deferral, and the theorems do not depend on this cost.

### A.3 Accumulators, rows and relations

**Instances.** An *instance* is a word $U$, for a stated code and number of rows, with at most one linear claim. A *witness* for it is a matrix $M\in\Lambda(U)$ that meets the claim. There are three kinds.

- An *accumulator instance* $\mathsf{acc}=(U;u,v)$ is the output of a step, and has the claim $\tilde{M}(u)=v$. We write $`R_{\mathrm{acc}}`$ for the relation between it and its witnesses.
- A *literal* has one row of length $k$ and no claim.
- A *pinned digest* $`(U;z_{\circ},y_{\circ})`$ has one row of length $k$ and the claim $`M(z_{\circ})=y_{\circ}`$.

The last two kinds are *digests*. They have no proof, and they let a set be stored as a tree of its own and brought back later. A literal holds a public set, whose tree the verifier recomputes. A pinned digest spares the verifier that work, because some step *certifies* once that it equals a set.

A step has at most four children, repeats allowed, and each is an instance over code 1. $W$ is the stack of their real rows, $m_1$ in number, padded as a whole, and $N$ denotes a matrix stacked in the same way. If $N\in\Lambda_1(W)$, then each block of $N$ is in the list of its own word.

**Output rows.** A step outputs *application rows* $Y$ of length $k_2$, each with a type. A SET row holds a set polynomial, and a POLY row holds any polynomial, possibly zero. A HINT row certifies a partition, and a DEAD row is never read again. A HINT row may be declared *halved*, and its two halves are then read as two polynomials of degree below $k_2/2$. A *piece* of a matrix is a row that is not halved, or a half of a halved row.

**Relations.** An identity among the step's own rows can be checked on the pins alone. Such an *own relation* $\Psi$ is a tuple of polynomials in the pieces of $Y$ and in $X$. Let $`d_{\Psi}`$ bound its degree in $X$ after substitution.

An identity that involves the children is checked at the opened leaves. Such a *cross relation* $\Phi$ is a tuple of polynomials in the rows of $N$, the rows of $Y$ and $X$. The verifier sees the column $W(x)$, but about $Y(x)$ it can only make linear claims. So $\Phi$ comes with a rule that maps $(W(x),x,\theta)$ to linear equations in $Y(x)$, where $\theta$ is a tuple of values sent by the prover. To check $O_0O_1=L$, for example, the prover sends $\theta=O_0(x)$, and the product becomes linear in $O_1(x)$. We call $\Phi$ *admissible* if two conditions hold.

- (Degree.) $`\deg\Phi(N,Y,X)<\alpha_1n_1`$ for all $N$ and $Y$ of the stated row lengths.
- (Linearization.) For all $x$ and all columns $\xi,y$, we have $\Phi(\xi,y,x)=0$ if and only if some $\theta$ makes $y$ satisfy the equations for $(\xi,x,\theta)$.

**Operations.** In the table, $L,R$ are the rows of $N$ that are *wired* to the operation, $W_L,W_R$ are the matching rows of $W$, and $O,O_0,O_1$ are rows of $Y$. The statement holds the multiset $E$ and the constants $a\ne 0$, $c_0=0$ and $c_1$, where $\mathrm{Tr}(c_1)=1$ and $\mathrm{Tr}$ is the field trace onto $`\{0,1\}`$. A partition is meant to send each element $e$ to $O_b$ with $b=\mathrm{Tr}(ae)$, and Section F explains its two identities.

| Operation | Identity | Equations at $x$, or check |
| --- | --- | --- |
| Base | $O=f_E$, $`\vert E\vert<k`$ | own relation |
| Union | $O=LR$ | $O(x)=W_L(x)W_R(x)$ |
| Difference | $RO=L$ | $`W_R(x)\,O(x)=W_L(x)`$ |
| Insert; Copy if $E$ is empty | $O=Lf_E$, $\vert E\vert\le k$ | $O(x)=W_L(x)f_E(x)$ |
| Equal | $L=R$ | $0=W_L(x)-W_R(x)$ |
| Certify | $L=R$ or $O=R$, with $R$ a pinned digest | as Equal, or $O(x)=W_R(x)$ |
| Split | $O_0O_1=L$ (or $LR$) | $O_0(x)=\theta$, $`\theta\,O_1(x)=W_L(x)`$ (or $W_L(x)W_R(x)$) |
| Two-hint partition | Split, and $I_b^2+I_b+aX+c_b=J_bO_b$ for $b=0,1$ | own relation, HINT rows $I_b,J_b$ |
| One-hint partition | Split, and $`O_b=P_b^2+P_bP'_b+(aX+c_b){P'_b}^2`$ for $b=0,1$ | own relation, halved HINT row $`(P_b,P'_b)`$ |
| Evaluate | $`L(x^{*})=y^{*}`$ or $`O(x^{*})=y^{*}`$ | linear claim |

Every cross relation here is admissible: its degree is below $`2k<\alpha_1n_1`$, and linearization holds by inspection. Every own relation has $`d_{\Psi}\le 2k-2`$. A step may run several operations, whose relations are then concatenated.

An Evaluate is given by its *evaluation triple* (row, $`x^{*}`$, $`y^{*}`$). It shows membership of $`x^{*}`$ when $`y^{*}=0`$, and non-membership when $C$ checks that $`y^{*}\ne 0`$. To show that one carried set contains another, run Difference and type the output DEAD.

**Typing rule.** The identities say something about sets only if their inputs are set polynomials. With $L=R=0$, for example, Difference would accept any output. So types record where each row came from. Number the steps so that children come first. A *set input* of step $p$ is a row typed SET in the statement of a child step, a literal, or a pinned digest that some step $`p'<p`$ has certified.

- A row of $Y$ has type SET only as an output $O$, $O_0$ or $O_1$ of a Base, Union, Difference, Insert, Copy, Split or partition whose wired rows are all set inputs. Evaluate, Equal and Certify have no output.
- Certify compares a pinned digest with a set input $L$ or with a SET row $O$ of the same step. Only Certify may read a pinned digest that is not yet certified.
- A POLY row is a fresh row or a Copy of a POLY row, and only Evaluate, Copy and Equal may read it. Every other wired row is a set input.
- A parent cannot wire HINT rows, DEAD rows or the folded rows $g^0,g^1$ of Section B.

A POLY row is bound like any other and can be evaluated at points in the statement, but it gets no identity test at a random point.

A carried set is named by its *handle*: (accumulator instance, row index, type). The tree root alone would not do, since it is the instance's claim that picks one matrix from the list.

**The statement.** For the step itself, $\mathsf{x}$ holds the circuit identifier, the *header* (the application's public data), the step's depth in the recursion and the output code. For each child it holds the instance, with its code, row count, row types and bucket fields (Section E). It also holds the wiring, type and bucket fields of every row of $Y$, the relations $\Phi$ and $\Psi$, all constants, and the evaluation triples.

The *input claims* are the claims of the children's instances, each on its block of $N$, and the triples on rows of $N$. $\mathrm{Own}(Y)$ says that $\Psi(Y,X)=0$ in $F[X]$ and that the triples on rows of $Y$ hold. The relation $`R_{\mathrm{in}}`$ is what a step sets out to prove. It holds for $(T,N,Y)$ if

- the circuit accepts, $C(\mathsf{x},T)=1$;
- $N\in\Lambda_1(W)$ and the input claims hold for $N$; and
- $\Phi(N,Y,X)=0$ in $F[X]$, and $\mathrm{Own}(Y)$.

We count the output rows $Y$ as part of this witness, so that Theorem 1 can say that the rows in the new accumulator are the very rows that satisfy the identities.

## B. The step protocol

A step reduces $`R_{\mathrm{in}}`$ to one claim about one new word. The statement $\mathsf{x}$ is fixed before the first message, and there are five stages.

1. **Commit to the trace.** The prover sends the word $W_0$, honestly the encoding of $T$. The PIOP runs and outputs $\chi_0$ claims on $T$.
2. **Fold.** The verifier draws $\gamma$ and batches the claims on $T$, and separately the $\chi_1$ input claims on $N$. Two sumchecks then fold the rows of $T$ and of $N$, with shared challenges $r_1,\ldots,r_s$. A matrix that is down to one row sits out the remaining rounds. Two *residual claims* remain, on a row $g^0$ of length $k_0$ and a row $g^1$ of length $k_1$. We write $U_j^0$ and $U_j^1$ for the words $W_0$ and $W$ folded by $r_1,\ldots,r_j$.
3. **Commit to the output, and pin it.** Let $M$ consist of the length-$`k_2`$ blocks of $g^0$ and $g^1$, and the rows $Y$. The prover sends the word $W_2$, honestly the encoding of $M$. The verifier draws $\zeta\in F$. The prover sends the *pins*: the claimed value at $\zeta$ of every piece of $M$, DEAD rows included. The verifier rejects unless $\Psi$ vanishes on the pins and $\zeta$.
4. **Open the inputs.** The verifier draws $t_0$ points of $D_0$ and $t_1$ points of $D_1$, uniformly and independently. It reads $W_0$ at the first and all of $W$ at the second. The prover sends $\theta_x$ for each drawn $x\in D_1$.
5. **Reduce to one claim.** The verifier draws $\gamma'$ and batches the final claims below. A full sumcheck with challenges $u$ reduces the batch to a scalar claim $(\omega,\sigma)$. The prover sends $v$, and the verifier rejects unless $\omega v=\sigma$. The output is $(W_2;u,v)$.

The *final claims*, $\chi_2$ in number, are all linear claims on $M$:

- the residual claims, the pins and the triples on $Y$;
- at each drawn $x\in D_0$, the fold test $g^0(x)=U_s^0(x)$;
- at each drawn $x\in D_1$, both the fold test $g^1(x)=U_s^1(x)$ and the equations of $\Phi$ for $(W(x),x,\theta_x)$.

The last line is where the two tests share their points. Notice that the verifier never reads $W_2$. That is left to the next step, so an accepted step proves nothing until its output is shown to have a witness.

Two special cases begin and end a computation. A *base step* has no children, and omits every item with index 1. A *tail step* has no trace, one child step, no $Y$ and $`k_2<k_1`$, and omits every item with index 0. Tail steps close a proof: they shrink the witness until it can be sent, as in Ligerito ([Novakovic and Angeris](https://eprint.iacr.org/2025/1187)) and WHIR ([Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586)).

**Lemma 3 (completeness).** Let $\Phi$ be admissible, and let the PIOP be as in A.2. If $`(T,N,Y)\in R_{\mathrm{in}}`$ and $W$ is the exact encoding of $N$, then the honest prover is accepted with probability 1, $W_2$ is the exact encoding of $M$, and $\tilde{M}(u)=v$. This holds even if elements of the sets lie in the domains.

*Proof.* True claims batch to a true claim, and true round polynomials keep it true. Folding commutes with evaluation, so $g^i(x)=U_s^i(x)$ everywhere. The identities $\Phi=0$ and $\Psi=0$ hold at every point, so linearization supplies $\theta_x$. No check divides, so a root in the domain does no harm. ∎

**Taking over an open proof.** Lemma 3 needs exact encodings, so a party who receives an open proof from a stranger checks it before building on it. It checks that the circuit identifier and shape (D.1) are allowed, runs the step verifier, and runs check (V5) of D.2 on any literals still pending (D.3). It then re-encodes $M$, recomputes the root, and checks that $\tilde{M}(u)=v$ and that each SET row is the monic $f_S$ of the elements it was given. After that the proof cannot make a later honest step fail, except that a result with $k$ or more elements has no witness.

## C. One step: knowledge and binding

We want two things from a step. *Knowledge* means that a witness for its output yields a witness for its input. *Binding* means that its output has at most one witness, so that every parent reads the same sets. We get both by listing the ways in which a challenge can be unlucky, and showing that without them the argument is pure algebra.

First we name the points at which the tests pass. The cross relation holds on

```math
\mathrm{Rel}(Y)=\{x\in D_1:\Phi(W(x),Y(x),x)=0\},
```

which always refers to the unfolded word $W$. After $j$ folds, a candidate witness is $w=(G^0,G^1,Y)$, with $G^i$ shaped like $U_j^i$. Its two sets of passing points are

```math
A_j^0(w)=\mathrm{Ag}(U_j^0,G^0),\qquad A_j^1(w)=\mathrm{Ag}(U_j^1,G^1)\cap\mathrm{Rel}(Y).
```

$`\mathrm{Close}_j(w)`$ says that $|A_j^i(w)|\ge\alpha_in_i$ for $i=0,1$. For $j=s$ we identify $w=(g^0,g^1,Y)$ with the matrix $M$. Padding causes no trouble: the virtual rows of a list member vanish on more points than their degree, so they are zero.

The points of stage 4 test $`\mathrm{Close}_s`$, and Fact 2 will carry it back through the folds to $`\mathrm{Close}_0`$. There the identity follows.

**Lemma 4 (pointwise implies identically).** Let $\Phi$ be admissible. If $|\mathrm{Ag}(W,N)\cap\mathrm{Rel}(Y)|\ge\alpha_1n_1$, then $N\in\Lambda_1(W)$ and $\Phi(N,Y,X)=0$ in $F[X]$.

*Proof.* On the intersection $W(x)=N(x)$, so each component of $\Phi(N,Y,X)$ has at least $\alpha_1n_1$ roots, which is more than its degree. ∎

**Bad challenges.** Whether a challenge is *bad* depends only on the statement, the words and the transcript up to that challenge. The others are *good*.

- A PIOP challenge is bad if it turns $\mathrm{st}(\cdot,T)$ from 0 to 1 for some $T\in\Lambda_0(W_0)$.
- $\gamma$ is bad if some member of $\Lambda_0(W_0)$ or $\Lambda_1(W)$ violates one of its claims and satisfies their batch.
- $r_j$ is bad if it is splitting for a pair of rows folded together in $`U_{j-1}^0`$ or $`U_{j-1}^1`$. It is also bad if some $`G\in\Lambda_i(U_{j-1}^i)`$ has $h_G\ne h_j^i$ and $h_G(r_j)=h_j^i(r_j)$, where $h_j^i$ is the polynomial sent.
- $\zeta$ is bad if two members of $\Lambda_2(W_2)$ agree at $\zeta$ on every piece, or if for some member $\Psi(Y,X)$ is nonzero but vanishes at $\zeta$.
- The tuple of points is bad if exactly one $`M^{*}\in\Lambda_2(W_2)`$ meets the pins, $`\mathrm{Close}_s(M^{*})`$ fails, and yet every drawn point of $D_i$ lies in $`A_s^i(M^{*})`$ for $i=0,1$.
- $\gamma'$ is bad if some member of $\Lambda_2(W_2)$ violates a final claim and satisfies the batch.
- $u_j$ is bad if, for some $M\in\Lambda_2(W_2)$, the round polynomial of $M$ folded by $`u_1,\ldots,u_{j-1}`$ differs from the polynomial sent and agrees with it at $u_j$.

**The extractor.** Extraction works backward from a witness for the output, one challenge at a time. Given a transcript that ends in a challenge, and a witness $w$, the map $\mathcal{E}$ is the identity unless the challenge is some $r_j$. In that case it undoes the fold. It computes $A_j^i(w)$, interpolates each row of $`U_{j-1}^i`$ from the first $k_i$ points of that set, and keeps $Y$. A matrix that sat out the round is kept too. $`\mathcal{E}^{*}`$ applies $\mathcal{E}$ from the last challenge to the first. Since the witness shows which points to trust, this needs only encoding and interpolation, and takes time quasi-linear in the words.

**Theorem 1 (one step).** Let $\Phi$ be admissible, and let the PIOP be as in A.2. Suppose that Fact 2 applies to codes 0 and 1, as it does when $k_0,k_1\ge 2^7$, and let $\varepsilon_i^{\mathrm{mca}}$ be its bound for code $i$.

(a) After any transcript prefix, the next challenge is bad with probability at most the following. Let $\varepsilon$ be the largest of these errors.

| Challenge | Error |
| --- | --- |
| In the PIOP | $\ell_0\varepsilon^{\mathrm{piop}}$ |
| $\gamma$ | $(\ell_0\chi_0+\ell_1\chi_1)/q$ |
| $r_j$ | $\lceil m_0/2\rceil\varepsilon_0^{\mathrm{mca}}+\lceil m_1/2\rceil\varepsilon_1^{\mathrm{mca}}+2(\ell_0+\ell_1)/q$ |
| $\zeta$ | $`(\binom{\ell_2}{2}(k_2-1)+\ell_2d_{\Psi})/q`$ |
| The points | $\max(\alpha_0^{t_0},\alpha_1^{t_1})$ |
| $\gamma'$ | $\ell_2\chi_2/q$ |
| $u_j$ | $2\ell_2/q$ |

(b) (Knowledge.) If an accepted transcript has no bad challenge and $M=(g^0,g^1,Y)$ is a witness for its output, then $`\mathcal{E}^{*}`$ returns $`(T,N,Y)\in R_{\mathrm{in}}`$ with the same $Y$.

(c) (Binding.) If an accepted transcript has no bad challenge, its output has at most one witness.

(d) The protocol is a reduction from $`R_{\mathrm{in}}`$ to $`R_{\mathrm{acc}}`$, and also from the empty relation to pairs of distinct witnesses of $`R_{\mathrm{acc}}`$. Both have round-by-round knowledge errors as in (a), in the sense of Definitions 4.1 and 4.2 of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

*Proof of (a).* Every list in the definition of a bad challenge is fixed before that challenge, so we take a union bound with Lemma 1. For a member that violates a claim, the batch error $\sum_i\gamma^{i-1}(\langle\Omega_i,G\rangle-\sigma_i)$ is a nonzero polynomial in $\gamma$ of degree below the number of claims. In a sumcheck round, two different polynomials of degree at most 2 agree on at most 2 points. In a fold, Fact 2 applies to each of at most $\lceil m_i/2\rceil$ pairs that hold a real row, and a pair of virtual rows is never split. For $\zeta$, two list members differ in some piece, which is a polynomial of degree below $k_2$, and a nonzero component of $\Psi(Y,X)$ has at most $`d_{\Psi}`$ roots. For the points, $`M^{*}`$ and both of its sets are fixed in advance, some $`A_s^i(M^{*})`$ has density below $\alpha_i$, and all $t_i$ points must fall in it. ∎

*Proof of (b).* We define a predicate $\mathrm{Core}(\mathsf{tr},w)$, which says that $w$ meets all that has been asked of it so far. At the end it says that $M$ is a witness for the output, and at the start that $`w\in R_{\mathrm{in}}`$. We then show that it passes backward over every message and every good challenge. $\mathrm{Core}$ is false once the verifier has rejected, and otherwise it is as follows.

- (S0) Empty transcript: $`w\in R_{\mathrm{in}}`$.
- (S1) From $W_0$ until $\gamma$: $`\mathrm{Close}_0`$, $\mathrm{Own}(Y)$, the input claims for $N$, and $\mathrm{st}(\mathsf{tr},T)=1$.
- (S2) After $\gamma$ ($j=0$) or $r_j$: $`\mathrm{Close}_j`$, $\mathrm{Own}(Y)$, and both running claims hold for $G^0,G^1$.
- (S2′) After the next round message: the same, and each polynomial sent equals $`h_{G^i}`$.
- (S3) After $W_2$: (S2) with $j=s$, and $M\in\Lambda_2(W_2)$.
- (S4) After $\zeta$: (S3) with "$`\Psi(Y,X)=0`$" weakened to "$`\Psi(Y,X)`$ vanishes at $\zeta$".
- (S4′) After the pins: $M\in\Lambda_2(W_2)$, $`\mathrm{Close}_s`$, and the residual claims, the triples on $Y$ and the pins hold.
- (S5) After the points: (S4′) with $`\mathrm{Close}_s`$ replaced by "every drawn point of $D_i$ lies in $A_s^i(M)$".
- (S5′) After the $\theta_x$: $M\in\Lambda_2(W_2)$ and all final claims hold.
- (S6) After $\gamma'$ or $u_j$: $M\in\Lambda_2(W_2)$ and the running claim holds for the folded $M$.
- (S6′) After the next round message: the same, and the polynomial sent is the round polynomial of the folded $M$.
- (S7) Full transcript: $M\in\Lambda_2(W_2)$ and $\tilde{M}(u)=v$.

*Claim P.* For a prover message $\pi$, $\mathrm{Core}(\mathsf{tr}\Vert\pi,w)$ implies $\mathrm{Core}(\mathsf{tr},w)$.

For $W_0$, Lemma 4 and the first property of $\mathrm{st}$ give $`w\in R_{\mathrm{in}}`$. PIOP messages use its second property. (S2′), (S3) and (S6′) only add conditions. When the pins hold for $M$, the verifier's check on them says that $\Psi(Y,X)$ vanishes at $\zeta$. At the $\theta_x$, the claims $g^i(x)=U_s^i(x)$ put each drawn $x$ in its agreement set, and linearization puts those from $D_1$ in $\mathrm{Rel}(Y)$. At $v$, the equation $\omega\tilde{M}(u)=\omega v=\sigma$ is the running claim.

*Claim V.* For a challenge $\rho$, if no challenge of $\mathsf{tr}\Vert\rho$ is bad, then $\mathrm{Core}(\mathsf{tr}\Vert\rho,w)$ implies $\mathrm{Core}(\mathsf{tr},\mathcal{E}(w))$.

For PIOP challenges and $\gamma$, $`\mathrm{Close}_0`$ puts $T$ and $N$ in their lists, so a good challenge carries the state bit or the claims back. The claims on $T$ give $\mathrm{st}=1$ by the fourth property. The other conditions do not change.

The case of $r_j$ is the heart of the proof. Let $A=A_j^i(w)$, which has at least $\alpha_in_i>k_i$ points. Each row of $U_j^i$ equals a codeword on $A$. That $r_j$ is not splitting is a statement about every large set, so it applies to $A$ even though $A$ depends on $w$. Hence each row of $`U_{j-1}^i`$ equals a codeword on this same $A$, and the interpolated matrix $G'$ consists of these codewords. So $`A\subseteq\mathrm{Ag}(U_{j-1}^i,G')`$, and no point has been lost. This gives $`\mathrm{Close}_{j-1}`$ with the same $Y$, and $`G'\in\Lambda_i(U_{j-1}^i)`$.

It remains to carry the running claim back over $r_j$. We have $`\mathrm{fold}_{r_j}G'=G^i`$, since both agree with $U_j^i$ on $A$. The running claim for $G^i$ therefore reads $`h_{G'}(r_j)=h_j^i(r_j)`$. As $r_j$ is good, $`h_j^i=h_{G'}`$, and the verifier's check gives the previous running claim. This is (S2′).

A good $\zeta$ turns vanishing at $\zeta$ into $\Psi(Y,X)=0$. For the points, $M$ meets the pins and $\zeta$ is good, so $M$ is the only list member that does. All the points lie in its sets, so if they are good then $`\mathrm{Close}_s(M)`$ holds. For $\gamma'$ and $u_j$ the argument is the one for $\gamma$ and for the round polynomials, with $M$ unchanged.

Applying the two claims from (S7) back to (S0) proves (b). ∎

*Proof of (c).* Let $M,M'$ be witnesses. $\mathcal{E}$ is the identity from (S7) back to (S5′), so both meet the pins, and they agree at $\zeta$ on every piece. As $\zeta$ is good, $M=M'$. ∎

*Proof of (d).* The cited definitions ask for a state function. On a transcript that is not full, let the state be "some challenge is bad, or Core holds", and on a full transcript let it be (S7) with acceptance. The empty state is $`R_{\mathrm{in}}`$. Claim P shows that prover messages keep state 0. By Claim V, a challenge that moves state 0 for $\mathcal{E}(w)$ to state 1 for $w$ is bad. For pairs, let the state be "some challenge is bad" before the end and "accepted with two distinct witnesses" at the end, where (c) covers the last prover message. Our relations contain the proximity condition, so the radius parameter of the cited definitions is fixed. ∎

Part (d) puts the result in a standard form, but it only says that some $Y$ exists, and so says nothing about the output rows. To compose steps we use (a) to (c).

## D. Many steps in the random-oracle model

### D.1 Compilation

We replace words by Merkle trees and challenges by hashes. Let $H$ be a random oracle with $\kappa$-bit answers, used under four tags. A word is committed by a binary tree of fixed depth $\log_2n$, in which a leaf is $H(\mathsf{leaf},\text{column})$ and an inner node is $H(\mathsf{node},y_0,y_1)$. The other two tags, $\mathsf{com}$ and $\mathsf{list}$, serve the export below. The *shape* of a tree is its code and its number of real rows.

Challenge number $i$ is $H_i(\mathsf{x},\pi_1,\rho_1,\ldots,\pi_i)$, where $H_i$ is an independent random oracle onto the challenge space, and the $\pi_j$ and $\rho_j$ are the messages and challenges so far. Words are replaced by their roots, also in the statement that $C$ reads. Every pin, every $\theta_x$ and every round polynomial counts as a message, and so is hashed. A *step proof* holds the messages and the authentication paths of stage 4. An implementation would chain the transcript hash, a standard step that the theorems do not model.

**Export.** In the end a carried set has to be tied to elements that everyone can see. We compare the row with $f_S$ at one point, which is drawn after both are fixed. To tie row $i$ of step $p$, with output root $\mathsf{rt}$, to a public multiset $S$ with $`|S|<k`$, set

```math
c=H(\mathsf{com},\mathsf{rt},\text{shape},i,\mathsf{salt}),\qquad d=H(\mathsf{list},\text{sorted }S),\qquad z=H_z(c,d),\qquad y=f_S(z).
```

Here $H_z$ is an independent random oracle onto $F$. A parent of $p$, usually the first tail step, lists the evaluation triple (row $i$ of $p$, $z$, $y$) in its statement. The *set hash* $d$ is canonical, in that it depends on $S$ alone. The salt will hide the root in D.4.

**Digest trees.** For $`|S|<k`$, let $\mathsf{D}(S)$ be the root of the one-row tree over the encoding of $f_S$ in code 1. It depends only on $S$ and the code. A literal is named by its root and shape. A pinned digest is named by $`(\mathsf{rt},\text{shape},y_{\circ})`$, and its point is $`z_{\circ}=H_{\circ}(\mathsf{rt},\text{shape})`$, where $`H_{\circ}`$ is another independent random oracle onto $F$.

An honest builder certifies monic rows with $\mathsf{rt}=\mathsf{D}(S)$ and $`y_{\circ}=f_S(z_{\circ})`$, so any holder of $S$ can rebuild the tree. A malicious builder can certify a different root, whose word is only close to the encoding. That is still sound, but the name is then not canonical, and others may be unable to open it. A holder of $S$ detects this by recomputing the tree.

### D.2 The game

Recursion would verify each step proof inside the next circuit. Our game hands the verifier the whole graph of steps instead, so that no circuit has to call the oracle. D.3 returns to the difference.

The adversary writes the statements, so it must not be free to pick weak parameters. We fix in advance the *allowed* circuits and shapes, the number of points drawn for each allowed code, and the allowed number of claims in a batch.

The adversary queries the oracles and outputs nodes $p=1,\ldots,K$. A node is either a step, with a statement, a step proof and child indices below $p$, or a digest with at least one parent. A step without a parent is a *sink*. The adversary also outputs a matrix $M_p$ for every sink, a multiset $S_p$ for every literal, and exports $(p,i,S,\mathsf{salt})$. The verifier makes five checks, all outside any circuit.

- (V1) Each step proof is accepted, with output $`\mathsf{acc}_p`$.
- (V2) The circuit, shapes and claim counts of each step are allowed. Its statement lists its children's instances, shapes, row types and bucket fields. It uses operations from the table of A.3, and obeys the typing rule and bucket rules 2 to 4 of Section E.
- (V3) For each sink, the tree of the encoding of $M_p$ has the root in $`\mathsf{acc}_p`$, and $`\tilde{M}_p(u)=v`$.
- (V4) For each export, row $i$ of $p$ has type SET, $`|S|<k`$, and a parent of $p$ lists the triple above.
- (V5) Each literal has $`|S_p|<k`$ and root $\mathsf{D}(S_p)$ in the code of its one-row shape. Each pinned digest has $`z_{\circ}=H_{\circ}(\mathsf{rt},\text{shape})`$.

A *straight-line* extractor reads the adversary's output and the log of oracle queries, with no rewinding. It returns a matrix $M_p$ for every node and a trace $T_p$ for every step that has one. The adversary *wins* if the verifier accepts and one of the following fails.

- (W1) $`C(\mathsf{x}_p,T_p)=1`$, and $M_p$ is the only witness for the instance of node $p$, with the word extracted as below.
- (W2) With $N$ the stack of the children's matrices and $Y$ read from $M_p$, the identities $\Phi=0$ and $\Psi=0$ and all triples of step $p$ hold.
- (W3) Every SET row and every set input is $`c'f_{S'}`$ with $c'\ne 0$ and $`|S'|<k`$, and these multisets satisfy the statements of Lemma 6, which translates each identity into a fact about multisets.
- (W4) Every exported row equals $f_S$, and every literal equals $`f_{S_p}`$.

**Theorem 2 (any graph of steps).** Let the PIOP be as in A.2, and suppose that Fact 2 applies to every code allowed for a trace or a child. Let $Q$ bound the number of distinct classical oracle queries of the adversary and the verifier together. Let $\varepsilon$ be the largest error of Theorem 1(a) over the allowed circuits, shapes and claim counts, and at least $\binom{\ell}{2}(k-1)/q$ for the list bound $\ell$ of every allowed code with row length $k$. There is a straight-line extractor, quasi-linear per step, against which the adversary wins with probability at most

```math
Q\varepsilon+\frac{3Q^2}{2^{\kappa}},
```

for any depth and any reuse of nodes.

H.1 chooses parameters for [profile P1](../../conventions.md#security-bounds), which asks for an error of $2^{-128}$ per round and $\kappa=256$. With them we can take $\varepsilon=\max(\alpha_0^{t_0},\alpha_1^{t_1},41\varepsilon^{\mathrm{piop}},2^{-200})$, where the first two terms are below $2^{-128}$. So the profile is met if $41\varepsilon^{\mathrm{piop}}\le 2^{-128}$.

The proof reads a word out of the query log for each root, which turns each step proof into a run of the interactive protocol. Witnesses then pass from the sinks down to their children by Theorem 1(b), and Theorem 1(c) makes all parents of a node agree. Finally, the property of being a set polynomial passes back up from the Base rows and the literals.

**Extracted words.** Given a log $\mathcal{L}$, a root and a shape, we label the tree from the top, starting with the root. If an inner position has label $y$ and $\mathcal{L}$ has a node query with answer $y$, we label its children by the inputs of the first such query. If a leaf position has label $y$ and $\mathcal{L}$ has a leaf query on a column of the right width with answer $y$, the word takes the first such column there. Everywhere else it is zero.

This word should not change once a root has been used. The *designated fields* of a query are the places where it uses a hash value: the two children of a node query, the root in a $\mathsf{com}$ or $`H_{\circ}`$ query, the at most six roots in a well-formed challenge query, and $c,d$ in an $H_z$ query. $\mathrm{Hit}$ is the event that a fresh answer of $H$ equals an earlier answer of $H$, or a designated field of an earlier query.

**Lemma 5 (roots fix their words).** $`\Pr[\mathrm{Hit}]<3Q^2/2^{\kappa}`$. Outside $\mathrm{Hit}$, let a root be a designated field of query $j$. Then for each shape and any $j'\ge j$, the word extracted from the first $j'$ queries equals the word extracted from the final log, and every path that the verifier accepts opens to that word.

*Proof.* Each query adds at most six strings to the set that later answers must avoid, so the probability is at most $`\sum_{j\le Q}6(j-1)/2^{\kappa}`$. Every label assigned from the first $j$ queries is a designated field of one of them, so no later query has it as its answer. By induction from the top, every longer log assigns the same labels and columns. The queries along an accepted path are in the final log, and answers have unique preimages, so the labeling follows the path. ∎

*Proof of Theorem 2.* We first rule out bad oracle answers, of which there are three kinds.

- A fresh challenge query contains a statement and a transcript prefix. If they are malformed, or use a circuit, shape, claim count or operation that is not allowed, no answer is bad. Otherwise replace its roots by the words extracted from the log so far. The answer is uniform and independent of the log, so by Theorem 1(a) it is bad with probability at most $\varepsilon$.
- For a fresh answer $z=H_z(c,d)$, suppose that the log has first preimages $(\mathsf{rt},\text{shape},i,\mathsf{salt})$ of $c$ and $S$ of $d$, with an allowed shape of row length $k$ and $`|S|<k`$. Call $z$ bad if, for some member of the list of the word of $\mathsf{rt}$, row $i$ differs from $f_S$ but agrees with it at $z$. This has probability at most $\ell(k-1)/q$.
- Call a fresh answer $`z_{\circ}=H_{\circ}(\mathsf{rt},\text{shape})`$ bad if the shape is an allowed one-row shape and two members of the list of the word of $\mathsf{rt}$ agree at $`z_{\circ}`$. This has probability at most $\binom{\ell}{2}(k-1)/q$.

Each is at most $\varepsilon$, since $\ell\ge 20$, so with Lemma 5 these events account for the whole bound. Assume from now on that there is no $\mathrm{Hit}$ and no bad answer.

*Each node has at most one witness.* By Lemma 5, each pair (root, shape) in the output has one word, the same at every query that names it. By (V2) every step is an allowed one. So each accepted step proof is an accepted transcript of the protocol of Section B on these words, with the same output and no bad challenge. By Theorem 1(c), each $`\mathsf{acc}_p`$ has at most one witness. So has each pinned digest, because $`z_{\circ}`$ is good. For a literal, (V5) puts every path of the tree of $`f_{S_p}`$ in the final log, so its word is the encoding of $`f_{S_p}`$. Any other row agrees with that word on fewer than $`k<\alpha_1n_1`$ points, so the list is $`\{f_{S_p}\}`$.

*Each node has a witness.* Process $p=K,\ldots,1$. For a sink, (V3) and Lemma 5 show that the word is the encoding of $M_p$, so $M_p$ is a witness. Any other node has a parent that has been processed, and that has returned a stack $N$ which lies in its list and meets the input claims. By (V2), the block of $N$ for $p$ is a witness for the instance of $p$. All parents return the same block, by uniqueness. If $p$ is a step, Theorem 1(b) applied to $M_p$ gives $T_p$ and the children's blocks, with the rows $Y$ of $M_p$ unchanged. This gives (W1), (W2) and the second half of (W4).

*The rows are sets.* For (W3), use induction on the step $p$, for its set inputs and SET rows together. A SET row of a child is covered by induction, and a literal by the above. A pinned digest certified by $`p'<p`$ has one witness, which by (W2) for $p'$ equals a set input or SET row of $p'$. Each SET row of $p$ is an output of an operation on set inputs, so Lemma 6 applies.

*Exports are right.* The verifier's own queries for $c$ and $d$ are in the final log. Outside $\mathrm{Hit}$, these inputs are the unique preimages, and they were first queried before $H_z(c,d)$ was. $M_p$ is in the list, and by (W2) for the parent its row $i$ takes the value $f_S(z)$ at $z$. As $z$ is good, the row equals $f_S$. ∎

### D.3 Recursion

The verifier of D.2 reads every step. In recursion, each step's circuit verifies its children's proofs instead, with a concrete hash in place of the oracles, and the final verifier sees only the end of the computation. We first settle who runs each check of the game. The passage from there to Theorem 2 is a heuristic.

Let $\mathrm{Ver}(p)$ check that the circuit identifier, shapes and claim counts of step $p$ are allowed, and run (V1) for $p$. A tail step has no circuit to do the rest. So for a tail step $\mathrm{Ver}$ also runs (V2), checks that the depth is the child's plus one and that the header equals the child's, and then runs $\mathrm{Ver}$ on the child. Four rules place the other checks.

1. **Steps.** The circuit $C$ of a step $p$ with a trace runs (V2) for $p$ itself, and $\mathrm{Ver}(p')$ for each child step $p'$. It may also verify a closed proof, by running $\mathrm{Ver}(p')$ and (V3) for some step $p'$. That gives it a header and no rows. The depth of $p$ is one more than the largest depth of all these $p'$, or 0 if there are none. If the depth were a free choice, a sender could stop anyone from building on a proof by giving it the largest value.
2. **The end.** The final verifier runs $\mathrm{Ver}$ and (V3) on the last step, (V4) for each export, and (V5) for each literal that the last header lists as pending (rule 3). The parent named in an export must be a step whose statement this verifier reads.
3. **Digests.** $C$ recomputes $`z_{\circ}`$ for each pinned child. For a literal child it has two options. It can open the root from a hash chain whose entries the validators computed as $\mathsf{D}(S)$, all in one fixed shape, and check that the child has that shape. Or it can list (root, shape) in its header as *pending*. Every $C$ forwards the pending literals of all the proofs that it verifies, closed ones included.
4. **Evidence.** A step that reads a pinned digest needs evidence that it was certified. An *evidence leaf* holds the digest's name, together with its bucket fields (Section E) or the mark "no bucket". The leaf enters a header only through the circuit of a step that certifies the digest, which copies the fields from the row it compared. The reader's circuit opens the leaf from the header of a proof that it verifies, and takes the fields from the leaf.

**Proposition 1 (coverage).** Call a step *reached* if $\mathrm{Ver}$ runs on it in the final verifier, or in $`C(\mathsf{x}_p,T_p)`$ for a reached $p$. Suppose that the allowed circuits and the final verifier follow rules 1 to 4, that the final verifier accepts, and that $`C(\mathsf{x}_p,T_p)=1`$ for every reached step with a trace. Then:

- the reached steps form a finite acyclic graph, closed under child steps;
- each of them passes (V1) and has (V2) run on it, and each one without a parent passes (V3);
- each export passes (V4); and
- each pinned digest, and each literal not opened from the chain, passes (V5).

*Proof.* Depth falls along every call of $\mathrm{Ver}$, and each step makes a bounded number of calls. $\mathrm{Ver}$ runs (V1). For a tail step it also runs (V2) and reaches the child, and rule 1 does both for a step with a trace. A step that is reached other than as a child is the last step or a closed proof, and (V3) is run on both. Rule 2 gives (V4). Only steps with a trace have digests as children, and rule 3 recomputes $`z_{\circ}`$. A pending literal is forwarded along the calls, through tail steps by equality of headers, until it arrives in the header that rule 2 checks. ∎

**The heuristic.** From an accepted proof, extract the trace, read out the proofs that it verified, and repeat. Identify nodes with equal instances, and order them by depth. Follow each hash path of rules 3 and 4 back to the validators' computation or to the certifying step, which is then a reached step of smaller depth. We assume that the result is an output of the game of D.2, all of whose hash calls were made as oracle queries. The assumption supplies the graph and the query log. Theorem 2 then adds, with its bound unchanged, that the rows are sets and obey the identities claimed for them.

The assumption is not a theorem in the random-oracle model: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments for computations that call the oracle do not exist there. Recursion on closed proofs assumes extraction for the same reason ([Chapter 7](../../07-recursion.md)). Ours has to cover binding as well, the uniqueness in (W1), because a root has a list only by way of the query log.

Our circuits compute the hash that draws their own challenges. That is the setting of the attack on Fiat–Shamir by [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), which [Fenzi](https://eprint.iacr.org/2026/1838) extends to circuits generated by a program that computes the hash. So we assume the heuristic only when the whole trace is committed before the challenges, the circuit's index is hashed into them, and the set of step circuits is fixed.

One could assume less, and apply the heuristic to one step at a time. There is then one extraction per node, and a union bound multiplies the error by the number of nodes $K$. More points would lower the term $KQ\varepsilon$, but not the term $3KQ^2/2^{\kappa}$. Theorem 1 of [the page on twins of a proof cycle](../recursion/proof-cycle-twins.md) and Theorem 4 of [the page on low-degree oracles](../recursion/low-degree-oracle-pcd.md) have no such factor, each in its own idealized model.

**Quantum queries.** [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) analyze reductions of the form in Theorem 1(d) against attackers who query the oracle in superposition. From their work we would expect a bound of $O(Q^2\varepsilon+Q^3/2^{\kappa})$. Proving it for our game is an open problem. It needs a relation that ties $Y$ to the output witness, and a way to compose such reductions over a graph.

### D.4 Hiding at release

An open proof hides nothing, since $g^0$ is a fold of the trace and the statement names the children. Suppose that its holder wants to *release* it: to show strangers a set $S$, with a proof that does not reveal how $S$ was built. The holder exports the row as in D.1, closes the proof with tail steps, and proves in zero knowledge that the result verifies.

The release is thus one closed zero-knowledge proof, with public input (header, $d,c,y$). Its circuit runs $\mathrm{Ver}$ and (V3) on the last tail step, computes $c$ and $z$, and checks the type and the triple of (V4). The circuit must be padded to one shape, and must keep the circuit identifier and the depth in its witness. The verifier checks that $`|S|<k`$ and recomputes $d$, $z$ and $y$ from $S$ and $c$. It also runs (V5) on the pending literals, which are public.

The public value $c$ is a hash of the step's root, and so depends on the whole history of the set. A long salt makes it almost uniform, even to someone who knows all of $H$.

**Proposition 2 (hiding at release).** Let the salt be uniform of $2\kappa$ bits, and let (shape, $i$) take at most $2^{64}$ values. Except with probability $2^{\kappa+64}\exp(-2^{\kappa+1})$ over $H$, for every prefix $(\mathsf{rt},\text{shape},i)$ the value $c$ is within statistical distance $1.5\cdot 2^{-\kappa/2}$ of uniform. So if the closed proof can be simulated from its public input within distance $\delta$, the release can be simulated from (header, $S$) within $\delta+1.5\cdot 2^{-\kappa/2}$.

*Proof.* Fix a prefix. Let $\Delta$ be the distance of $c$ from uniform and $\mathrm{CP}$ its collision probability, so that $`\Delta\le\frac{1}{2}\sqrt{2^{\kappa}\,\mathrm{CP}-1}`$. The expectation of $\mathrm{CP}$ over $H$ is at most $2^{-2\kappa}+2^{-\kappa}$, and Jensen's inequality gives $\mathbb{E}\Delta\le\frac{1}{2}2^{-\kappa/2}$. Changing one of the $2^{2\kappa}$ independent answers of $H$ moves $\Delta$ by at most $2^{-2\kappa}$. So by McDiarmid's inequality,

```math
\Pr[\Delta>\mathbb{E}\Delta+2^{-\kappa/2}]\le\exp(-2\cdot 2^{-\kappa}\cdot 2^{2\kappa}).
```

Take a union bound over the prefixes. For the second part, replace the proof by its simulation, and then $c$ by a uniform string. The values $d,z,y$ are functions of $(c,S)$. ∎

The simulator for the closed proof is a hypothesis, and for a proof whose circuit evaluates the same hash it is again heuristic. For a chained hash with a $\kappa$-bit state, such as BLAKE3, the proposition models $c$ only if the whole salt enters the last compression.

## E. From identities to multisets

The protocol proves identities between polynomials, and an application wants facts about sets. Nobody checks directly that an output row is a product of linear factors, or *split*. It inherits that property from its inputs, because products and divisors of nonzero split polynomials are split. This is the fact on which the typing rule rests.

**Lemma 6 (operations on multisets).** Let $`L=c_Lf_{S_L}`$ and $`R=c_Rf_{S_R}`$ with $c_L,c_R\ne 0$, except that nothing is assumed of the pinned digest in a Certify, and let the identity of an operation hold for outputs of degree below $k$. Then each output $O$, $O_0$, $O_1$ is a nonzero constant times $f_S$ for its root multiset $S$, with $`|S|<k`$. The following hold, where $+$ is the multiset sum.

- Base: $S_O=E$. Union: $S_O=S_L+S_R$. Insert: $S_O=S_L+E$. Difference: $S_O+S_R=S_L$.
- Equal and Certify: the two sides are the same polynomial. If one is a nonzero constant times $f_S$, so is the other.
- Split: $`S_{O_0}+S_{O_1}=S_L`$ (or $S_L+S_R$).
- Evaluate, on $L$ or on such an output: $`y^{*}=0`$ if and only if $`x^{*}`$ is in the multiset of the row evaluated.
- Two-hint partition: as Split, and $`S_{O_b}`$ is exactly the part of the input with $\mathrm{Tr}(ae)=b$.
- One-hint partition: as Split, and every $e$ with $\mathrm{Tr}(ae)\ne b$ has even multiplicity in $`S_{O_b}`$. If the input has no repeated element, the partition is exact.

Base outputs are monic, and so are the outputs of Union, Insert and Difference on monic rows. After a Split or a partition the constant is the prover's choice, so the set determines a value $`y^{*}`$ only up to that constant.

*Proof.* A product of nonzero split polynomials is nonzero and split, and the roots add. By unique factorization, a divisor of a nonzero split polynomial is nonzero and split, and the roots of two cofactors sum to the roots of their product. The degree equals the number of roots. Leading coefficients multiply, while $`(c'f_A)(f_{A'}/c')=f_{A+A'}`$ for any $c'\ne 0$.

For the partitions we use Section F. As $\mathrm{Tr}(ae+c_b)=\mathrm{Tr}(ae)+b$, Lemma 8 puts every root of $O_b$ on side $b$, and the two sides sum to the input. Lemma 9 gives the statement about parity, and without repeats an even multiplicity is zero. ∎

**Buckets.** Tachyon divides the chain into *epochs*, fixed runs of blocks. To spend an old note, a hidden coin, its owner proves that the note's *nullifier* for each past epoch, the value that a spend would have published, is absent from that epoch. An epoch can hold far more values than fit in one row, and we would like to evaluate only one.

Tachyon's answer is to sort the values into buckets by quadratic residuosity. We do the same, using a few bits of each value instead. Take two rows that hold adjacent ranges of the chain. Their union may not fit in a row, but a partition of their product by one bit gives two rows of about their average size, if the bit is balanced. Each covers both ranges, and holds only the values with its own bit. Repeating this with a new bit each time is *routing*. After $\delta'$ rounds, $2^{\delta'}$ rows that were separated by time have become $2^{\delta'}$ rows separated by value, and a nullifier's bits point to the only one that could hold it.

Formally, a *bucket* is a set input or SET row with two *bucket fields*. The first is a range of the chain inside one epoch, whose published values form the multiset $`S^{*}`$. The second is a *filter*, a sequence of pairs $(a,b)$, and $e$ *matches* it if $\mathrm{Tr}(ae)=b$ for every pair. Two buckets are *joinable* if their filters are equal and their ranges are disjoint, adjacent and in the same epoch. The joined range has the multiset $`S_L^{*}+S_R^{*}`$. Only four rules produce a bucket.

1. A Base row or literal whose multiset is the $`S^{*}`$ of its range, with the empty filter.
2. A Copy of a bucket, or a pinned digest certified against one, with the same fields.
3. A Union of two joinable buckets, with the joined range and their common filter.
4. Output $O_b$ of a partition whose input is one bucket $L$, or $LR$ for two joinable buckets. It takes the range of the input and appends $(a,b)$ to the filter.

Check (V2) enforces rules 2 to 4, and the application must check rule 1 against the chain. A *consumer* is a step that proves $`x^{*}\notin S^{*}`$ from a bucket. It runs Evaluate, and its circuit checks both that $`y^{*}\ne 0`$ and that $`x^{*}`$ matches the filter.

**Corollary 1 (buckets).** Suppose that (W1) to (W4) hold, and that every bucket comes from the four rules. If the $`S^{*}`$ of a bucket has no repeats, then the bucket's multiset is exactly the set of $`e\in S^{*}`$ that match its filter, with either kind of hint. So an accepted consumer of that bucket has $`x^{*}\notin S^{*}`$.

*Proof.* Use induction on the rules, noting that a part of a range without repeats has none. Rules 1 and 2 are immediate. For joinable buckets, the roots of $LR$ are the matching elements of $`S_L^{*}+S_R^{*}`$, which covers rule 3. So the input of rule 4 has no repeats, and Lemma 6 makes the partition exact. Finally, if $`x^{*}\in S^{*}`$ matches the filter, it is a root and $`y^{*}=0`$. ∎

To use the corollary, consensus must reject repeated values within an epoch. The other operations cannot serve as rules. Difference and Split could drop a member. Insert, a Union of arbitrary buckets or a partition of $L\cdot L$ could repeat one, and a one-hint partition can put a repeated member on the wrong side. For example, $f_S^2$ passes as $O_0=f_S^2$ and $O_1=1$, with hints $`(P_0,P'_0)=(f_S,0)`$ and $`(P_1,P'_1)=(1,0)`$. Every member that belongs on side 1 would then appear absent.

## F. The Artin–Schreier split

Routing needs a bit of each element that can be certified for all the roots of a polynomial at once. Tachyon, which works in odd characteristic, asks whether $u^2=y$ has a solution. In a binary field that equation always has one. Its place is taken by the *Artin–Schreier equation* $u^2+u=y$, which is solvable for exactly half of all $y$. The *field trace* tells which half. For $q=2^{\tau}$ it is the additive map

```math
\mathrm{Tr}(y)=\sum_{i<\tau}y^{2^i}\in\{0,1\}.
```

**Lemma 7 (the field trace).** $u^2+u=y$ is solvable in $F$ if and only if $\mathrm{Tr}(y)=0$. Every additive map $`F\to\{0,1\}`$ is $e\mapsto\mathrm{Tr}(a'e)$ for exactly one $a'\in F$.

*Proof.* The map $u\mapsto u^2+u$ is additive with kernel $`\{0,1\}`$, so its image has $q/2$ elements. The image lies in the kernel of $\mathrm{Tr}$, because $\mathrm{Tr}(u^2)=\mathrm{Tr}(u)$. That kernel has at most $q/2$ elements, the degree of $\mathrm{Tr}$ as a polynomial, so the two are equal. Since $\mathrm{Tr}\ne 0$, the additive map $`a'\mapsto\mathrm{Tr}(a'\,\cdot)`$ is injective, and both sides have $q$ elements. ∎

So by choosing $a$ we can route on any one bit of $e$, or on any XOR of its bits. Fix $a\ne 0$ and $c\in F$, and put $\lambda=aX+c$. We want to certify that every root $e$ of a polynomial $O$ has $\mathrm{Tr}(ae+c)=0$. The constants $c_0$ and $c_1$ of A.3 then give the two sides of a partition.

For one root, the certificate is a solution $u$ of $u^2+u=ae+c$. For many distinct roots, interpolate their solutions by one polynomial $I$. Then $I^2+I+\lambda$ vanishes at every root, so it is a multiple $JO$ of $O$. This single identity, checked on the pins, speaks for all the elements.

**Lemma 8 (two hints).** Let $O\ne 0$ be split, with $`\deg O<k`$ and $k\ge 2$. Then $I^2+I+\lambda=JO$ is solvable in $F[X]$ if and only if every root $e$ of $O$ has $\mathrm{Tr}(ae+c)=0$. In that case there is a solution with $`\deg I,\deg J<k`$.

*Proof.* At a root, $u=I(e)$ solves $u^2+u=ae+c$. For the converse we must allow for repeated roots, so we solve the equation modulo higher and higher powers of $X-e$. Fix a root $e$ and a solution $u$, and set $`I_{(1)}=u`$. If $`I_{(j)}^2+I_{(j)}+\lambda=(X-e)^jG`$, set $`I_{(j+1)}=I_{(j)}+G(e)(X-e)^j`$. Then

```math
I_{(j+1)}^2+I_{(j+1)}+\lambda=(X-e)^j(G+G(e))+G(e)^2(X-e)^{2j},
```

which $(X-e)^{j+1}$ divides. The Chinese remainder theorem combines the roots, and gives $I$ with $`\deg I<\deg O`$, or $I=0$ if $O$ is constant. Then $\deg J\le\max(1,\deg O-2)$. ∎

Every hint is another row in the leaves, and we can manage with one. The idea is the same as for sums of two squares: they are closed under products, and a prime that is not such a sum divides one only to an even power. Here the form $P^2+PP'+\lambda P^{\prime 2}$, in two independent polynomials $P$ and $P'$, plays the part of the sum of squares. The factors $X-e$ that it represents are those on the correct side. A root on the wrong side can appear only in pairs, and a set without repeats has no pairs.

**Lemma 9 (one hint, norm form).** Let $\mathcal{N}(P,P')=P^2+PP'+\lambda P^{\prime 2}$, and let $O\ne 0$ be split. Then $O=\mathcal{N}(P,P')$ is solvable in $F[X]$ if and only if every root $e$ with $\mathrm{Tr}(ae+c)=1$ has even multiplicity. In any solution $\deg P,\deg P'\le\frac{1}{2}\deg O$, so for $`\deg O<k`$ both fit in half rows.

*Proof.* Take a solution, and a root $e$ with $\mathrm{Tr}(ae+c)=1$. If $P'(e)\ne 0$, then $u=P(e)/P'(e)$ solves $u^2+u=ae+c$, against Lemma 7. So $P'(e)=0=P(e)$, and $O=(X-e)^2\mathcal{N}(P/(X-e),P'/(X-e))$. Induction on the multiplicity shows that it is even.

For the converse, work in the ring $F[X][y]/(y^2+y+\lambda)$, which is free over $F[X]$ on $1,y$. The map $y\mapsto y+1$ is a ring automorphism, and $(P+P'y)(P+P'(y+1))=\mathcal{N}(P,P')$. So the values of $\mathcal{N}$ are closed under products, and it is enough to represent each factor of $O$. Constants and $(X-e)^2$ are squares, hence values with $P'=0$. If $u^2+u=ae+c$, then $\mathcal{N}(u,1)=a(X-e)$. The prover computes $(P,P')$ by a product tree over these factors.

For the degrees, the case $P'=0$ is clear, so let $P'\ne 0$. If $\deg P\le\deg P'$, the term $\lambda P^{\prime 2}$ has strictly the largest degree, $2\deg P'+1$. Otherwise $P^2$ does, with degree $2\deg P\ge 2\deg P'+2$. ∎

**Keeping buckets balanced.** A row has a fixed length, so a bucket that overflows stops the routing, though soundness is unaffected. The rows need room even with no attacker. With $k=2^{13}$ and uniform values, a partition of two full rows [overflows](../../code/sets/row-carry-set-polynomials/prices.out) with probability 0.99, while after many rounds a bucket of mean load 7,500 or 7,000 does so with probability about $2^{-49}$ or $2^{-144}$.

If the constants $a$ of our routing are public, an attacker can search for values that all match one filter. Overflowing a bucket that is made in round $j$ and holds $s$ other values takes about $(k-s)\cdot 2^j$ hashes, plus the fees to publish the values inside its range. The early rounds are the cheapest to attack. So whoever builds the buckets keeps the constants secret until the epoch closes. Open proofs expose the constants, so they cannot carry buckets to strangers before then.

One uniform secret $a\ne 0$ suffices for pairwise balance. In round $j$ use $a_j=ab_j$, for public $`b_1,\ldots,b_{\delta'}`$ that are linearly independent over the two-element field. For any fixed $e\ne e'$, the value $a(e-e')$ is uniform and nonzero, and by Lemma 7 the map $`y\mapsto(\mathrm{Tr}(b_jy))_j`$ is onto. So $e$ and $e'$ land in the same bucket with probability below $2^{-\delta'}$.

Pairwise balance bounds overflow only for small epochs. Take $2^{\delta'}\bar{s}$ distinct values fixed independently of $a$. The squared deviations of the final loads from their mean $\bar{s}$ then sum to less than $2^{\delta'}\bar{s}$ in expectation, so by Markov's inequality some final bucket overflows with probability at most $2^{\delta'}\bar{s}/(k-\bar{s})^2$. For half-full rows with $k=2^{13}$ this is $2^{\delta'-12}$, which says nothing from $2^{24}$ values on. At 100 payments per second, an epoch at our [working values](../../conventions.md#working-values) has $2.8\cdot 10^8$ values and needs $\delta'=16$. At that size we rely on modeling the values as uniform and independent.

## G. Why each condition is needed

Each item below drops or changes one condition of our protocol and gives the attack that results. Here $t=t_1$ is the number of points drawn in the children's domain. Items 1, 4 and 8 use the half-and-half word from the opening, which equals $f_S$ on half of the domain and $`f_{S'}`$ on the other half. A step that commits to such a word is accepted, because its own verifier never reads it.

1. *Independent points for the fold and the relation.* A child commits to the half-and-half word, and its parent folds $f_S$ but copies $`f_{S'}`$. This passes when the points for the fold fall in one half and those for the relation in the other, which has probability $4^{-t}$. The attacker does better with two sets of $k-1$ elements that have $k-2$ in common, all taken from the domain and divided evenly between its halves. Both polynomials vanish at a common element, so it passes both tests, and the probability rises to about $((1+2^{-\beta})/2)^{2t}$. For the $t=44$, $53$ and $67$ that H.1 uses at rates 1/64, 1/32 and 1/16, that is $2^{-86}$, $2^{-101}$ and $2^{-122}$, against a target of $2^{-128}$.
2. *Sent values that are not hashed.* Suppose that Difference were checked as $O(x)=\theta$ and $\theta W_R(x)=W_L(x)$, with $\theta$ left out of the transcript hash, so that it can be chosen after $\gamma'$. The second equation seems to fix $\theta$. But a child can plant $W_L(x)=W_R(x)=0$ on a tenth of the domain. With probability $1-0.9^t$ some $\theta$ is then free, and can cancel the error of the whole batch.
3. *Untyped rows.* A parent that may wire a hint or a folded row as $L$ reads an arbitrary set, and $L=R=0$ lets Difference output anything.
4. *Naming a set by its root.* Two valid steps can interleave their output words half and half under one root. For $\beta\ge 3$ both matrices are in the list, both proofs are accepted, and a parent can read either one with probability $2^{-t}$. The two instances differ, so handles are unaffected. The price of handles is that a Copy changes the name, so equality across steps needs an Equal, or the original name carried along.
5. *Elements chosen after $z$.* If the set hash $d$ is not hashed into $z$, one free element of $S$ is enough to solve $f_S(z)=y$, and a row can be exported as the wrong set.
6. *Omitting (V3).* Nothing then tests the last claim. The prover adjusts each round polynomial to pass its check and sends $v=\sigma/\omega$, so a false Union with a false export passes (V1).
7. *Evaluate as a source of sets.* An Evaluate on an output row has no wired input. If it could give that row the type SET, it would do so for the zero row, and item 3 would apply.
8. *A certified root without a pin.* The half-and-half word can be certified as one set and read as the other, each with probability $2^{-t}$.

## H. Parameters and costs

A lower rate means fewer points to open, and so a cheaper circuit, but a larger tree for the prover to build. We price three rates for the children's code: 1/64, 1/32 and 1/16. Three figures written as 44 / 53 / 67 are for these rates in this order, that is, for $\beta=6,5,4$. The script [prices.py](../../code/sets/row-carry-set-polynomials/prices.py) computes the errors and the model's prices.

### H.1 Errors

For a target of $\Gamma$ bits we draw $t_i=\lceil\Gamma/(\beta_i/2-\log_21.05)\rceil$ points, which makes $\alpha_i^{t_i}\le 2^{-\Gamma}$. We use no grinding (proof of work before a challenge).

For profile P1, with $\Gamma=128$ and $\kappa=256$, we take $q=2^{256}$ and $k=2^{13}$. The trace has $k_0=2^{14}$ and $\beta_0=4$, so $t_0=67$, which gives 129.2 bits. We allow $m_0,m_1\le 32$ and at most $2^{10}$ claims in a batch. The stronger [profile P2](../../conventions.md#security-bounds) has $\Gamma=256$ and $\kappa=384$. For it we take $q=2^{384}$, $\beta=7$, $t_0=133$ (256.6 bits) and $m_0\le 64$, and keep the other values.

The last five columns of the table give the error terms of Theorems 1 and 2 in bits, rounded down. The column for the points is the term $\alpha_1^{t_1}$ alone.

| Profile, $\beta$ | $t=t_1$ | List bound $\ell$ | Points | Fold $r_j$ | Pins $\zeta$, $`z_{\circ}`$ | Batch $\gamma$, $\gamma'$ | Export $z$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| P1, 6 | 44 | 82 | 128.9 | 206 | 231 | 239 | 236 |
| P1, 5 | 53 | 57 | 128.7 | 209 | 232 | 239 | 237 |
| P1, 4 | 67 | 41 | 129.2 | 210 | 233 | 239 | 237 |
| P2, 7 | 75 | 115 | 257.2 | 332 | 358 | 366 | 364 |

The field is large enough that the points dominate these terms. Tail steps choose their own $t_1$ by the same rule. At P1 we allow tail shapes with $k_1\ge 2^7$, $n_1\le 2^{19}$, $\beta_1\le 10$ and $m_1\le 32$, whose fold term is below $2^{-200}$.

### H.2 The price of an operation in a circuit

An operation is paid for by the circuit that verifies its step. A unit is one BLAKE3 compression in a binary-field prover. In [our prover](../short-proofs/blake3-leaf-proof.md) a compression fills 196 words of 64 bits, or up to 208 in the shapes that verify other proofs. That is 13,300 bits, and we take 14,000 committed bits. A multiplication in $F$ costs $\mu$ units. [Timed in that prover](../../code/short-proofs/blake3-leaf-proof/rates/rates.out), whose field has 192 bits, a product in its own field takes 0.01 to 0.02 units, and a product in $F$, made from products of 64-bit words, takes 0.04 to 0.09. We use $\mu=0.04$, the low end of that range. With 0.09, the steps of H.3 and their baseline would all be about 7% larger. With 0.02, which a prover that works in $F$ itself might reach, they would be about 3% smaller.

The basic cost is that of one more row in a tree whose paths are already paid for. A row adds 32 bytes, half of a 64-byte block, to each of the $t$ opened leaves, and one multiplication to the fold of each. That is $t(\frac{1}{2}+\mu)$ units, or about 24 at rate 1/64, where the paths themselves cost 635.

We call such a count the *direct* price. A larger circuit also has a larger trace, whose leaves the next circuit must open, so each added unit grows to 1.32 in a recursion (H.3). The *grown* price includes this factor. Both are prices for one verified proof.

| Operation | Count | Direct | Grown |
| --- | --- | --- | --- |
| Union, Difference | two rows, $2t$ products, one pin: $t(1+4\mu)+1$ | 52 / 62 / 79 | 69 / 82 / 104 |
| Evaluate (membership or absence) | one row plus 3: $t(\frac{1}{2}+\mu)+3$ | 27 / 32 / 39 | 35 / 42 / 52 |
| Insert one element | $t(\frac{1}{2}+3\mu)+1$ | 28 / 34 / 43 | 37 / 45 / 56 |
| Carry an idle set through a step | $t(\frac{1}{2}+2\mu)$ | 26 / 31 / 39 | 34 / 41 / 51 |
| One-hint partition, both outputs read | four rows opened twice, and the $\theta_x$: $t(4.5+11\mu)+3$ | 220 / 265 / 334 | 291 / 349 / 440 |
| Two-hint partition, both outputs read | six rows opened twice, and the $\theta_x$: $t(6.5+15\mu)+3$ | 315 / 379 / 479 | 416 / 500 / 631 |
| Open a digest tree | paths of 635 / 699 / 797, plus $t(1+\mu)$ | 681 / 754 / 867 | 898 / 994 / 1,143 |

[Counting operations](../../code/sets/row-carry-set-polynomials/prover/counts.out) in the verifier of our prototype (H.6) confirms the first line to within two units. Two Unions add 92 / 110 / 138 compressions and 286 / 340 / 424 multiplications, which is 52 / 62 / 77 units each.

We price a partition with its two outputs going to different parents. Each of them opens the whole leaf, with the hints and the other output in it. The table counts those rows, and not the input row. The second parent also pays again for the paths and for the three rows that hold the folds (two blocks of $g^0$, and $g^1$), which comes to 706 / 785 / 906 units.

Bringing a set in is far dearer than operating on it. A Base with a full set in its statement costs its verifier 4,097 compressions and 8,196 multiplications, or 4,425 units. If the step's own circuit also hashes the elements, to compare them with a hash on the chain, the total is 8,521.

### H.3 The recursive step

These prices assume that proofs are left open anyway. But a recursion without sets could close its proofs, so we also need the cost of leaving them open. We model a step whose circuit verifies two earlier steps, each with $\varsigma$ sets that are outputs of Unions.

To check $t$ paths in a tree of depth $h$, a verifier hashes the top $j$ levels once, the *cap*, and each path only up to it. That takes $\mathrm{cap}(t,h)=\min_j(2^j-1+t(h-j))$ hash calls. Let $k_0=2^{\kappa_0}$, let $m=k_0/k+1+\varsigma$ be the number of real rows of $M$, and let $`\phi\in\{1,2\}`$ be the number of child trees that each verified proof opens. The step's size $\Sigma$, in units, is

```math
\begin{aligned}\Sigma=2\Big(&\mathrm{cap}(t_0,\kappa_0+\beta_0)+t_0\big(\tfrac{m_0}{2}+\mu(m_0+\kappa_0+1)\big)\\&+\phi\big(\mathrm{cap}(t,13+\beta)+tm(\tfrac{1}{2}+\mu)\big)\\&+101+\tfrac{m}{2}+\mu t(14+2\varsigma)\Big)+500.\end{aligned}
```

The first line opens the trace tree, the second opens the child trees, and the third hashes the transcript and evaluates the final claims. The 500 is an allowance, of 200 for each PIOP verifier and 100 for the application.

The verified steps are as large as this one, and a unit fills 54.7 field elements of trace, so $`m_0=54.7\,\Sigma/k_0`$ and the size is a fixed point. This feedback gives the growth factor of H.2, $1/(1-2t_0(\frac{1}{2}+\mu)54.7/k_0)=1.32$. With $m_0\le 32$ a step holds at most 9,587 units.

An *inner* step verifies two merges, so it has $\phi=2$. If all steps are *padded* to one circuit, they all pay that much. Our baseline is a step on closed proofs with no sets, under the best WHIR or Ligerito schedule that [a search in the same model](../../code/sets/row-carry-set-polynomials/closed_step.py) finds. It takes 6,543 units. The table compares open steps with it, for $\varsigma=2$, $\beta_0=4$ and $\kappa_0=14$.

| Units | $\beta=6$ | $\beta=5$ | $\beta=4$ |
| --- | --- | --- | --- |
| Average over a tree of merges ($\phi=1$) | 5,388 (−18%) | 5,638 (−14%) | 6,022 (−8%) |
| Inner or padded step ($\phi=2$) | 7,375 (+13%) | 7,858 (+20%) | 8,601 (+31%) |
| One Union *slot* in it: a Union in both verified proofs | 136 | 163 | 206 |
| Inner step with leaves rounded up to whole blocks, as in the baseline | 7,559 (+16%) | 8,087 (+24%) | 8,825 (+35%) |
| Its *premium*, or excess over the baseline, per slot | 508 | 772 | 1,141 |

A slot is only about 2% of an inner step. But if the sets are the only reason to leave proofs open, the two slots should bear the whole premium, so the last line is the price of a union that we use in H.4. With one set in each proof ($\varsigma=1$), as when stamps are merged, the fourth line is 7,365 / 7,716 / 8,530, and a single slot bears a premium of 822 / 1,173 / 1,987. A one-hint partition needs four application rows in every tree. The fourth line then [becomes](../../code/sets/row-carry-set-polynomials/prices.out) 7,769 / 8,339 / 9,280, a premium of 1,230 / 1,800 / 2,740 for the whole step, not counting the $\theta_x$. A full Base, at 4,425 units, would take an inner step past the limit of 9,587.

The first line is below the baseline because about half of the proofs in a tree of merges have no child trees to open. That gain is hard to collect. It needs several verifier shapes for each step circuit, each with its own index, for which the line charges nothing, and it is halved if the proofs at the bottom, which wallets make, are closed.

**The trace code.** The premium also depends on the code for the trace. At $\beta=5$, raising its rate to 1/8 or 1/4 turns the 20% of the second line into 23% or 41%, each against a baseline at the same rate. At 1/4 the step also outgrows the limit of 9,587 units.

Longer trace rows help. With $k_0=2^{15}$, the length that the baseline's search picks, the fourth line becomes 6,879 / 7,441 / 8,099. That leaves from a third of the premium at $\beta=6$ to two thirds at $\beta=4$, and would lower the break-even sizes of H.4 in proportion. But $g^0$ then has two more blocks, which add about 0.5 MB to every open proof. All our other figures keep the prototype's $k_0=2^{14}$.

**What the model leaves out.** A point drawn uniformly must select its entry of the cap, which we compute at 28,000 to 51,000 products by bits in an inner step. A product inside a sum of eight [takes](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) 0.002 to 0.007 units, so we estimate 0.01 for a digest of two field elements, or 300 to 500 units in all. The allowance of 200 for a PIOP verifier is an assumption, and a low one. The ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504), in its textbook form, hashes 256 field elements and makes about $2\cdot 256$ products for each of 19 variables, which alone is 540 units. That would make the second line 8,270 / 8,760 / 9,500, or 8,640 / 9,160 / 10,170 with the selection as well, and the work on the index (A.2) comes on top. The baseline needs all of these too. With both, the step exceeds the limit of 9,587 units at $\beta=4$, and comes close to it at $\beta=5$. Allowing $m_0\le 64$ doubles the limit, and lowers the fold column of H.1 by at most one bit. Trace rows of $2^{15}$ also double it.

**Two cross-checks.** With a synthetic trace of 16 rows at $\beta=6$, the prototype's verifier spends 2,974 units on a step with two children and two Unions, against 2,616 to 2,820 on a closed proof of the same trace.

A [tuned prover for closed proofs](../short-proofs/blake3-leaf-proof.md) does much better than our baseline. With a 192-bit field, ternary trees and grinding, it verifies two of its own proofs in 2,945 compressions, not counting field products, and proves that, at rate 1/50, in about 0.4 s. Our baseline is 2.2 times that count, and the paths of four binary child trees alone take 2,540 units at $\beta=6$. So the premium may be larger against that prover than it is in the model.

**Profile P2.** BLAKE3's 256-bit chaining value is too short for $\kappa=384$, so we price TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)). It takes 1.65 units for a 136-byte block: Section 6.1 of [the page on our hiding proof system](../zero-knowledge/hiding-binary-iop.md) counts 324 committed 64-bit words per call, against BLAKE3's 196. Field elements have 48 bytes. We estimate $\mu=0.06$, double the allowance to 1,000, and leave the term $101+m/2$ unscaled. An inner step then takes 24,400 units, and a Union takes 107 direct or 346 as a slot.

### H.4 Alternatives on closed proofs

A recursion on closed proofs has several other ways to handle a large set. It can *rehash*: hash the elements of the inputs against their set hashes, and check the product at one point, for 0.6 units per input element. It can keep each set in a digest tree, and open three trees for a union. Or it can use [stored polynomials](../short-proofs/stored-polynomial-oracle.md), which pass a vector from one proof to another, with two loads and one store for a union. We take that page's figure, which prices multiplications and committed bits a little lower than we do here.

The table gives estimates in units. Its first three lines have direct prices on both sides. In the last two, row carry pays its premium, while the alternatives are still charged no growth or padding, and stored polynomials no proof of their own.

| Task | Row carry | Alternative |
| --- | --- | --- |
| Membership or absence | 27 / 32 / 39, if a child already carries the row | a sorted tree of $2^{13}$ leaves, each a pair of neighbors, with a canonical root: 13 to 15 |
| An idle set, per step | 26 / 31 / 39 | a root in the header: under 1 |
| Merging a full block, 910 stamps of 9 elements | 56,000 / 65,000 / 80,000, for 909 Unions and 8,521 to bring the elements in | a hash of the merge history: 6,200; rehashing: 48,000 |
| Union or Difference of full size | 508 / 772 / 1,141 | stored polynomials: 1,482; digest trees: 2,080 / 2,310 / 2,660; rehashing: 4,900 or more |
| Partition of a full set | 1,230 / 1,800 / 2,740, with one hint | one pass over the elements: 4,900 or more |

With rows of fixed length, a Union costs the same for nine elements as for eight thousand, so row carry wins only on bulk operations over large sets. For a full union it is cheaper than stored polynomials by a factor of 2.9 / 1.9 / 1.3, and cheaper than rehashing by 9.7 / 6.4 / 4.3. It breaks even with rehashing at 850 / 1,300 / 1,900 input elements per slot. A step with a single slot (H.3) breaks even at 1,400 / 2,000 / 3,300, and at $\beta=4$ it is dearer than stored polynomials.

For merging alone, it is hard to beat a hash of the merge history. Each merge hashes the names of its two inputs, for 1 unit, and one export of 5,300 units at the end checks the whole history against the elements. That is cheaper than row carry's premium above about 10 / 7 / 5 merges per export, or 6 / 5 / 3 with a single slot, but it allows only whole subtrees to be removed.

### H.5 Time and bytes

Outside the circuit, a lower rate makes proving slower, because the prover encodes and hashes $2^{\beta}k$ values per row. Below are [times](../../code/sets/row-carry-set-polynomials/prover/times.out) and [sizes](../../code/sets/row-carry-set-polynomials/prover/counts.out) measured on the prototype, using a synthetic trace at $\beta_0=\beta-2$. Every time reported is the minimum over five runs on one core of a Xeon 8488C, with memory allocated in advance.

| Prototype | $\beta=6$ | $\beta=5$ | $\beta=4$ |
| --- | --- | --- | --- |
| Proving one more Union | 18 ms | 9.0 ms | 4.8 ms |
| Proving a step with two Unions, after the trace commitment | 94 ms | 50 ms | 28 ms |
| The same for a one-hint partition | 126 ms | 68 ms | 41 ms |
| Taking over an open proof with two full sets | 89 ms | 46 ms | 27 ms |
| Step proof, with two Unions | 120 kB | 144 kB | 188 kB |
| Open proof, with two full sets | 1.43 MB | 1.46 MB | 1.50 MB |

The step verifier takes under 1 ms without the PIOP. Taking over is much slower because it rebuilds the tree. It also rebuilds each set polynomial from its elements, by a product tree that takes 2.5 ms. Most of an open proof is the matrix: 786 kB for the folded rows $g^0,g^1$, and 262 kB for each full set.

Proving the circuit would take longer than all of this. At our trace's rate of 1/16, the prover of H.2 [takes](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) 50 µs for a unit in a proof of $2^{12}$ calls, and 65 µs in one of $2^{15}$. A little under half of that time goes to work on field elements, which in a 256-bit field are 4/3 as long and take 1.7 times as long to multiply. Scaling that part by either factor gives 57 to 85 µs. We apply this to the fourth line of the table in H.3, and add the time above for a step with two Unions. That gives 0.5 to 0.8 s for a whole inner step, or 0.6 to 0.9 s if it also takes over two proofs from strangers.

**Release.** An export adds about 4 units for each set. We compute 5,400 / 5,700 / 6,300 units for the circuit of D.4 before zero knowledge, paid once for each release. A [zero-knowledge proof of 4,031 compressions](../zero-knowledge/hiding-binary-iop.md) takes 98 kB, so we estimate over 100 kB for a release, before any wrapping in a smaller proof.

**Restoring a set.** Closed proofs, which include every proof in a mined block, carry no rows. The set of such a proof can be recovered via a Base or a digest, at the costs given in H.2. Building a digest tree takes 26 / 13 / 6 ms regardless of set size. Every validator that computes the tree pays that time, and so does every prover that opens it.

A saved open proof can come back only as a verified child, for 3,640 / 3,880 / 4,250 units with the allowance for its PIOP verifier. It also needs its producer's folded rows, which cannot be recovered from the chain.

**What a curve commitment adds.** Every step of Tachyon opens a fixed number of committed polynomials, so an operation that fits within that number is free at the margin. With curve commitments a circuit can also, inside one step, obtain a challenge, use private elements that were fixed before that challenge, and get a digest of its output set. Row carry offers none of these. Its trace is committed before any challenge is drawn and before the output tree is built, and a Base or an Insert takes its elements from the statement.

### H.6 What the prototype covers

The [prototype](../../code/sets/row-carry-set-polynomials/) runs at full size, with a 256-bit field, BLAKE3 and $k=2^{13}$. It has the prover, the verifier, taking over, tail steps and export, with typed rows and both kinds of partition. Its [tests](../../code/sets/row-carry-set-polynomials/prover/tests/complete.rs) run random graphs of steps, one of them with 110 steps at full size. At small parameters they reproduce attacks 1 to 5 of Section G, and find that the cheats tried against the full protocol pass at rates below the bounds.

It is built to count and time the set operations, and it differs from the protocol that we analyze.

- There is no circuit. The trace is a synthetic matrix with three linear claims, and a loop stands in for recursion.
- Rows fold as $G_0+rG_1$, and the transcript hash is chained.
- The points are stratified, each drawn from its own part of the domain, which Theorem 1 does not cover.
- Steps take no digests and no bucket filters.
- The export hash $c$ omits the shape and the row index. It also spreads the salt over two blocks, so Proposition 2 does not model it.

A [toy model](../../code/sets/row-carry-set-polynomials/protocol_model.py) runs Section B as stated, over a 16-bit field with ideal oracles. It reproduces attacks 6 to 8, and the partition of a repeated input from Section E.
