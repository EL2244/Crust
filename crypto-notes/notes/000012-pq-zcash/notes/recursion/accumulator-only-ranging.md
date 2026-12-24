# Lattice commitments to sets, with range checks only on the accumulator

Tachyon, Zcash's proposed next protocol, stores a multiset as the polynomial with those roots, under one 32-byte Pedersen commitment. A union is then a product, a removal is a quotient, and membership is one evaluation. Its recursive proofs check such facts as they merge and split sets ([Chapter 5](../../05-sets.md)). What does it cost to do the same with lattices?

The natural replacement is the [Ajtai](https://doi.org/10.1145/237814.237838) commitment $C=As\bmod q$, where $A$ is a public random matrix over a ring. It is linear too, but it binds only short vectors $s$, since linear algebra finds long solutions at will. So it seems that every set needs a *range check*, a proof that each of its digits is small, and a set of 8,192 elements has hundreds of thousands of digits. We give two constructions that never range-check a set, and estimate that each set adds a few milliseconds to a recursive proof. We then try two ways of dropping the remaining range checks as well, and show how false claims get through.

## Binding without shortness

The coefficients of a set's polynomial can be read from $s$ modulo $q$. So we do not care whether $s$ is short. We care only that the prover cannot change it.

Take two commitments, $C_1$ and $C_2$. The verifier picks short random ring elements $c_1,c_2$, and the prover shows a short $z$ with $Az=c_1C_1+c_2C_2$. Suppose that it could also have answered $`c'_1,c_2`$, with $z'$. Subtracting gives

```math
A(z-z')=(c_1-c'_1)\,C_1,
```

so the fraction $`(z-z')/(c_1-c'_1)`$, taken modulo $q$, opens $C_1$. This vector may look uniformly random and fail every range check. But its numerator and denominator are short, and a prover can know only one such fraction for a commitment. Two different ones, $\bar{z}/\bar{c}$ and $\bar{z}'/\bar{c}'$, would give the short nonzero vector $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ in the kernel of $A$, which solves Module-SIS.

We call the fraction the commitment's *view*. One norm test, on $z$, has given a view to every commitment in the sum. Each view determines a polynomial, and the verifier can test identities among these polynomials at a random point.

This much is standard in lattice proofs. The difficulty comes with recursion, where $z$ is an *accumulator* that enters the next step's sum. From that step we learn only a view of $z$. The sets inside it become fractions of fractions, and the bounds on their numerators and denominators grow at every level, until the argument for binding fails.

## Two constructions

**The fold** (Section C) stops the growth by range-checking the accumulator at every step, so that it is again a vector of small integers. It also checks a little bookkeeping, such as the digits from which a set's 32-byte *name* is hashed. The sets go unchecked, and so do the protocol's own bulky messages. Theorem 1 extracts the witnesses from one interactive step, under Module-SIS. For a tree of steps we assume extraction, and Proposition 7 shows that the extracted sets are then the right ones.

**Log-and-seal** (Section D) never folds an accumulator a second time. A step merely logs its set operation under a hash. Later a prover that holds the sets *seals* the log, opening up to 56 of them with one short $z$. The seal's challenges are checked at the very end, outside any circuit, so a reduction can rewind each seal by itself. Theorem 2 gives soundness for any graph of operations, with a bound in which the depth does not appear. It rests on Module-SIS, SIS, a collision-resistant hash and a random oracle. It also assumes an extractor that does not rewind for the *outer proof system*, the recursive proof system that proves each step.

Could we keep folding, and test a norm only at the end? Sections E and F try two such kinds of design and, under the hypotheses of Theorems 3 and 4, forge both. The prover hides a false claim behind a long kernel vector, and uses later folds to shrink what that vector leaves in the accumulator. These forgeries of our own designs never find a short kernel vector, so Module-SIS is untouched. Theorem 5 adds that a sound linear fold with no checks and no fresh commitments has a norm that grows exponentially with its height.

All proofs here are against classical attackers, and the reductions run in expected time.

## What they cost

We count work inside a proof in *units*. A unit is the cost of proving one BLAKE3 hash call, which we equate with committing to 14 kbit.

We set ourselves a target. A multiset of $2^{13}$ elements of 256 bits should have exactly one name. Union, difference, evaluation and partition should cost at most 50 units and 2.5 ms per name, even when the sets pass between *strangers*, who share no secret or session. Any acyclic graph of operations should be sound, with no heuristic beyond that of the outer proof system. Provers should be able to drop sets, and a proof released to strangers should hide them.

| Per name, estimated | Target | The fold | Log-and-seal |
| --- | --- | --- | --- |
| Units | 50 | 31 | 30–41 |
| Time, one holder | | 3.2–3.6 ms | 2.5–5.4 ms |
| Time, between strangers | 2.5 ms | 8.7–9.2 ms | 3.7–6.6 ms |

[A script](../../code/recursion/accumulator-only-ranging/prices.py) computes these from the counts of Section G, and from measured times for the lattice work and for a hash call in a circuit. The fold's figures are marginal costs, for at most three sets on a step that runs anyway. The lattice part of such a step takes 72 ms in our prototype, or 85 ms with exact arithmetic. The seal is a design on paper, priced from its kernels. Its figures are for batches of 224 to 112 names, verified inside a step that runs anyway.

The cost between strangers is higher, since the recipient of a set has to check it against its name. The fold's figure includes one exact recomputation of the commitment. The seal's figure spot-checks the commitment at each of six hand-offs, as in a tree of merges, and omits the recipient's check of the log.

In both constructions the final verifier must recompute the names of the initial sets, and so must any stranger who takes over the proof and does not already know them. Both columns leave out this work. They also leave out the commitment to a newly created set, which takes 3 to 6 ms more. In the fold it counts as 169 units, and brings a union to 87 units per name. A partition creates six polynomials, and needs a larger step of the fold than the one we price.

On these terms both come within a factor of four of the price for union, difference and evaluation, but neither meets the target. A malicious prover can give one set several names. We prove no hiding for the fold, and for seals only in a single release of at most two names. Rewinding is also costly: with the 256-bit hash that we price, Theorem 2(a) guarantees only 62–63 bits, counted to where its bound reaches 1. Whether the target can be met is open.

## Related work

[Boneh and Chen](https://eprint.iacr.org/2024/257) introduced lattice folding with LatticeFold, which splits its inputs into digits and range-checks them by a sumcheck. Their [LatticeFold+](https://eprint.iacr.org/2025/247) adds commitments to commitments, and [Nguyen and Setty](https://eprint.iacr.org/2025/294) move the sumcheck to small fields in Neo. Our fold follows this line. Cyclo, by [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359), makes the converse choice to ours: it range-checks the fresh inputs and leaves the accumulator unchecked, for a bounded number of folds. [Osadnik](https://eprint.iacr.org/2026/1809)'s PikkuFold continues that approach with random projections. In LaBinius, [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) read an extracted fraction modulo 2 and so avoid checking that bits are bits. The fold treats its binary data in the same way, over the same ring.

The seal is a batched opening, as in [Boneh, Drake, Fisch and Gabizon](https://eprint.iacr.org/2020/1536). Fractional openings and two levels of commitment appear in LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341), and in Greyhound, by [Nguyen and Seiler](https://eprint.iacr.org/2024/1293). As Osadnik and Seiler note, Greyhound and RoKoko, by [Klooß et al.](https://eprint.iacr.org/2026/575), skip norm control at their first levels when the extracted witness need not be short. We carry this idea through a fold and through a log. [Hwang, Seo and Song](https://eprint.iacr.org/2024/306) commit to polynomials over a large prime field with the encoding that we use in Section D.1.

Our extractors change one challenge at a time, following [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), and [Aardal et al.](https://eprint.iacr.org/2024/311) analyze such extraction for non-interactive LaBRADOR. [Chen](https://eprint.iacr.org/2025/1905)'s one-shot fold keeps the challenge hash out of the circuit, and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) spare a circuit the hashing of a long statement. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when circuits may call the oracle and the extractor does not rewind. [Albrecht and Lai](https://eprint.iacr.org/2021/202) show how a prime ideal of small norm limits what a choice of challenges can do about denominators. Such an ideal drives the forgery of Section E.

## Notation

Norms of ring elements and vectors are norms of their coefficient vectors, and $\Vert\cdot\Vert$ is Euclidean. For a point $r$ over a ring and $`a\in\{0,1\}^{\nu}`$, put $\mathrm{eq}(r,a)=\prod_i(r_ia_i+(1-r_i)(1-a_i))$. The multilinear extension of a table $f$ is $\tilde{f}(r)=\sum_a\mathrm{eq}(r,a)f(a)$. Letters are local to their section, except that $E,\iota,n,g_S,a,H$ and $\mathrm{id}$ keep their meanings from Section A unless a passage sets them anew.

## A. Sets as polynomials

A view may be any polynomial at all, so how do we know that it stands for a set? It inherits that property. If the inputs of an operation are set polynomials and the operation's identities hold, then unique factorization leaves only the right outputs. Both constructions rely on this.

Let $E$ be a finite field of odd characteristic, and $\iota$ an injective map from elements to $`E^{*}`$. For a multiset $S$ put

```math
g_S=\prod_{x\in S}(1-\iota(x)Y)=1+Yh_S.
```

The prover commits to a polynomial $h\in E[Y]$ of degree below $n$, where $n\ge 3$. Its *reading* as a *set* is $g=1+Yh$, so the constant term is 1 whatever was committed. Its *raw* reading is $h$ itself. We use raw readings for *hints*, the auxiliary polynomials of an identity.

**Splitting a set.** A partition needs a rule that identities can check, and ours asks whether $\iota(x)+a$ is a square, for a public scalar $a\in E$. Fix $e_0=1$ and a non-square $e_1\in E$. Call $a$ *admissible* if $-a\notin\operatorname{im}\iota$. Then exactly one of the two values $e_b(\iota(x)+a)$ is a square. Let $S^{(b)}$ be the part of $S$ on which it is the one with index $b$, so that $S=S^{(0)}+S^{(1)}$.

Put $\omega_b=e_bY(1+aY)$. At the root $1/\iota(x)$, this is $e_b(\iota(x)+a)$ divided by a square. So the prover can show that a whole part belongs on side $b$ by giving a square root of $\omega_b$ modulo the part's polynomial.

For example, take $`E=\mathbb{F}_7`$, whose nonzero squares are 1, 2 and 4, with $a=0$, $\iota(x)=x$ and $`S=\{1,3\}`$. Then $\omega_0=Y$. Side 0 should get $1-Y$, and indeed $1^2\equiv Y$ modulo $1-Y$. To put 3 on that side, a prover would need a hint $u$ with $u(5)^2=5$, since the root of $1-3Y$ is 5. No such hint exists.

**Records.** A *record* is one set operation. It refers to its inputs, outputs and raw hints by *labels*, and asserts identities among their polynomials.

- $\mathrm{List}(S;g)$ asserts $g=g_S$ for an explicit list $S$. Every verifier below checks $|S|\le n$ on explicit lists.
- $\mathrm{Un}(g_1,g_2;g)$, the union, asserts $g_1g_2=g$. The difference $\mathrm{Quot}(g,g_2;g_1)$ asserts the same identity, with $g_1$ as its output.
- $`\mathrm{Part}_a(g;g_0,g_1)`$ asserts $g_0g_1=g$ and, for $b=0,1$, that $u_b^2-\omega_b=g_bw_b$, with hints $u_b,w_b$.
- $\mathrm{Ev}(g,z,v)$ asserts $g(z)=v$. Membership of $x$ is the case $z\iota(x)=1$, $v=0$. Non-membership is $z\iota(x)=1$, $v\ne 0$.

For a set without repeats, Part has a *repeat-free form* whose hints need only half the degree. Its second identity is $g_b=\alpha_b^2-\omega_b\beta_b^2$ or $g_b=(1+aY)\beta_b^2-(Y/e_b)\alpha_b^2$, as chosen by a bit that the record holds for each side. All the identities have degree at most $2n$.

A construction may also track *sizes*. A set's label then carries an integer $s\in[0,n]$, which is $|S|$ at List and satisfies $s_1+s_2=s$ at Un and Quot. Part asks for $s_0+s_1=s$, and for the *tail identities* $`\sum_{j\ge s_b}h_{b,j}Y^j=0`$, which say that neither output is larger than it claims.

**What the records mean.** Starting from the explicit lists, we can work out which multiset each label ought to hold. We say that it *derives* that multiset. Formally, this is the least relation with four rules. The output of $\mathrm{List}(S)$ derives $S$. If the inputs of Un derive $S_1,S_2$, its output derives $S_1+S_2$. If the inputs of Quot derive $S,S_2$, its output derives the truncated difference $S-S_2$. If the input of Part derives $S$, its output $b$ derives $S^{(b)}$.

A collection of records is *true* if no label derives two multisets, every derived $S$ has $|S|\le n$ and its stated size, every Quot has $S_2\le S$, and every Ev holds for $g_S$.

**Lemma 1 (identities suffice).**

(a) The map $S\mapsto g_S$ is injective, $\deg g_S=|S|$, and $g_S(1/\iota(x))=0$ exactly if $x\in S$.

(b) Let the inputs of a record be polynomials $g_S$ with true sizes, and let its identities hold in $E[Y]$. Let $a$ be admissible, let the sizes obey the rules above, and let the repeat-free form be used only on a repeat-free $S$. Then each output is the polynomial of the multiset that it derives, with true size, and Quot has $S_2\le S$.

(c) For true statements, hints of degree below $n$ exist, provided that in the repeat-free form a part of even size takes the first of the two choices and a part of odd size takes the second.

(d) Give each label of a collection one polynomial, and let all identities and Ev records hold for these. Let every $a$ be admissible, the sizes obey the rules, and the inputs of repeat-free forms derive repeat-free multisets. If every input of every record derives some multiset, then the collection is true.

*Proof.* (a) The roots of $g_S$ are the $1/\iota(x)$, with multiplicity.

(b) The union is clear. By unique factorization, a divisor of $g_S$ with constant term 1 is $`g_{S'}`$ for some $S'\le S$. This settles Quot, and for Part it gives $`g_b=g_{S_b}`$ with $S_0+S_1=S$. It remains to see that each element is on its proper side.

Let $x\in S_b$, $i=\iota(x)$ and $y=1/i$. Then $\omega_b(y)=e_b(i+a)/i^2\ne 0$. The general form gives $u_b(y)^2=\omega_b(y)$, so $e_b(i+a)$ is a square. The two repeat-free forms give $\alpha(y)^2=\omega_b(y)\beta(y)^2$ and $\alpha(y)^2=e_b(i+a)\beta(y)^2$. The same conclusion follows unless $\beta(y)=0$. But then $\alpha(y)=0$ too, and $y$ is a double root of $g_b$, which we excluded. So $S_b=S^{(b)}$. The tails give $|S_b|\le s_b$, and $|S_0|+|S_1|=s_0+s_1$ forces equality.

(c) At each root of $g_b$, the value of $\omega_b$ is a nonzero square. Hensel's lemma lifts a square root modulo each prime power in $g_b$, and the Chinese remainder theorem gives $u_b$ of degree below $\deg g_b$. Then $\deg w_b\le\max(n-2,2)$.

For the repeat-free forms, let $i_1,\ldots,i_m$ be the images of the part's elements, and put $e=e_b$ and $r_j^2=e(i_j+a)$. Write $\prod(T-r_j)=P_0(T^2)+TP_1(T^2)$. Multiplying by the value at $-T$ gives $P_0(T^2)^2-T^2P_1(T^2)^2=\prod(r_j^2-T^2)$. Now substitute $T^2=e(1/Y+a)$, write $P_0,P_1$ for the results, and multiply by $Y^m$:

```math
Y^mP_0^2-e(1+aY)Y^{m-1}P_1^2=(-e)^mg_b.
```

For $m=2j$, this is the first form with $\alpha=Y^jP_0/e^j$ and $\beta=Y^{j-1}P_1/e^j$. For $m=2j+1$, it is the second with $\alpha=Y^jP_0/e^j$ and $\beta=Y^jP_1/e^j$. These are polynomials of degree at most $m/2$.

(d) By (b) and induction on derivations, a label that derives $S$ has $g=g_S$. Now apply (a) and $\deg g\le n$. ∎

Lean proves (a) (`g_injective`, `g_natDegree`, `mem_iff`), (b) along any derivation (`sem_sound`, with `quot` for the containment) and (d) (`sem_consequences`), with or without sizes. Part (c) is on paper.

**Names.** A commitment takes kilobytes, and a name takes 32 bytes. We shrink the commitment in stages, each of which cuts a value into digits and commits to the digits, and we hash only the last stage.

Let $C$ be a tuple of commitments, $H$ a hash function, and $B_1,\ldots,B_j$ uniform public matrices, for SIS or Module-SIS. A *preimage* of the name $d$ is a chain $`(\mathsf{w}_0,\ldots,\mathsf{w}_j)`$ of vectors, each within its range of digits, with

```math
C=\mathrm{val}(\mathsf{w}_0),\qquad B_i\mathsf{w}_{i-1}=\mathrm{val}(\mathsf{w}_i),\qquad d=H(\mathrm{id},\mathsf{w}_j).
```

Here $\mathrm{val}$ recomposes digits, and $\mathrm{id}$ encodes all parameters, the seeds of the matrices and the set's format. The honest preimage uses canonical digits. Throughout, inputs of $H$ are tagged by their use and injectively encoded, and the empty value nil is distinct from every digest.

Our proofs take all matrices as uniform. They may be a reference string, or be expanded from the seeds by an oracle that serves nothing else and that no circuit calls. The seeds are fixed in advance, and a verifier accepts no others. So a reduction sets that oracle's outputs at the seeds before any query, and loses nothing.

**Lemma 2 (names bind).** Two preimages of one name with different $(\mathrm{id},C)$ give a collision of $H$, or a nonzero kernel vector of some $B_i$ whose entries are differences of two digits.

*Proof.* If the pairs $`(\mathrm{id},\mathsf{w}_j)`$ differ, they collide. Otherwise $`\mathsf{w}_0\ne\mathsf{w}'_0`$, so there is a largest $i$ with $`\mathsf{w}_{i-1}\ne\mathsf{w}'_{i-1}`$. Their difference lies in the kernel of $B_i$. ∎

We call either outcome a *name collision*. Barring one, equal names prove equal commitments. Unequal names prove nothing.

## B. Three lemmas on rewinding

To find a view, an extractor needs two accepting runs that differ in one challenge. The first lemma says that the second run costs at most one try on average. A prover that rarely succeeds makes the search long, but the search then rarely starts. Think of $\mathcal{C}$ as the challenges, and of $\mathcal{S}$ as those that the prover answers.

**Lemma 3 (finding a partner).** Let $\mathcal{S}'\subseteq\mathcal{S}\subseteq\mathcal{C}$ be finite, and let $c\in\mathcal{C}$ be uniform. If $c\in\mathcal{S}$, draw other points without replacement until one lies in $\mathcal{S}$ (the *partner*) or none is left. The expected number of draws is at most 1. The search starts and fails with probability at most $1/|\mathcal{C}|$, and it returns a partner in $\mathcal{S}'$ with probability at most $|\mathcal{S}'|/|\mathcal{C}|$.

*Proof.* Let $a=|\mathcal{S}|$ and $M=|\mathcal{C}|$. The search starts with probability $a/M$. For $a\ge 2$, the first of $a-1$ marked points among $M-1$ has expected position $M/a$. For $a=1$ there are $M-1$ draws, and only this case fails. For $a\ge 2$, each point of $\mathcal{S}$ is the partner with probability $(a-1)\cdot\frac{1}{M}\cdot\frac{1}{a-1}$. ∎

Lean counts the failures, for a search in each of $k$ coordinates (`star_count`). The expected number of draws is on paper.

A test at a random point is sound only for a polynomial that was fixed before the point, and a view is extracted afterward. The second lemma closes this gap. When a run yields views that cheat, we start again with fresh challenges until another run does. If the two runs have different views, we have broken binding. And they have the same views no more often than one fixed choice of views can cheat. In the lemma, the *key* stands for the views.

**Lemma 4 (repeating a trial).** Let $Z_0,Z_1,\ldots$ be independent and identically distributed *trials*, each of which shows nothing or shows a *key* in a countable set. If $Z_0$ shows a key, read $Z_1,\ldots,Z_J$ up to the first that shows one. Otherwise put $J=0$.

(a) For any function $X\ge 0$, $`\mathbb{E}\sum_{1\le i\le J}X(Z_i)\le\mathbb{E}X(Z_0)`$.

(b) The probability that $J\ge 1$ and that $Z_0$ and $Z_J$ show the same key is at most $`\max_{\varsigma}\Pr[Z_0\text{ shows }\varsigma]`$.

*Proof.* Let $\delta>0$ be the probability of showing a key. (a) The event $J\ge i$ has probability $\delta(1-\delta)^{i-1}$ and is independent of $Z_i$. Sum over $i$. (b) If $`p_{\varsigma}`$ is the probability of showing $\varsigma$, the event has probability $`\sum p_{\varsigma}\cdot p_{\varsigma}/\delta\le\max p_{\varsigma}`$. ∎

These searches are short only on average. The third lemma converts an assumption about strict time into one about expected time.

**Lemma 5 (truncation).** Suppose that strict time $t$ solves a problem with probability at most $t/\mathcal{W}$, for every $t$. Then expected time $t$ solves it with probability at most $2\sqrt{t/\mathcal{W}}$.

*Proof.* Stop the algorithm at time $x=\sqrt{t\mathcal{W}}$. By Markov's inequality this loses at most $t/x$, and the stopped algorithm succeeds with probability at most $x/\mathcal{W}$. ∎

We also use two standard facts about a finite field $K$. A nonzero polynomial of total degree $D$ vanishes at a uniform point with probability at most $D/|K|$. And in a sumcheck of $\nu$ rounds and degree $D$ for a fixed polynomial, a false sum ends in a true final value with probability at most $D\nu/|K|$.

## C. The fold

A folding scheme replaces claims about several committed vectors by one claim about a random combination of them, the accumulator. Only the last accumulator is examined directly, by an algorithm called the *decider*.

A step of our fold has two children, each with an accumulator, and some set operations of its own. The prover cuts each child's accumulator into five vectors of base-4 digits, and commits to these beside its sets. By sumcheck it shows that the digits are in range, that they recompose to valid accumulators, and that the sets take claimed values at a random point. The verifier tests the identities of Section A on those values. The new accumulator is a random combination of all the vectors. Their entries are so small that it normally falls back into the range where the old accumulators lay.

### C.1 Algebra

We work in $R=\mathbb{Z}[X]/\Phi$ with $\Phi=X^{162}+X^{81}+1$, and with the prime $q=2^{36}-347$. Both $q$ and 2 have order 162 modulo 243, so $R_q=R/qR$ and $F=R/2R$ are both fields. One commitment scheme can therefore hold sets, read modulo $q$, and the bits of a hash circuit, read modulo 2.

The sets live over $`E=\mathbb{F}_q[w]/(w^8-2)`$. This is a field because $q\equiv 5\bmod 8$, which makes 2 a non-square and $q\equiv 1\bmod 4$. The norm of $w$ to $`\mathbb{F}_q`$ is the non-square $-2$, so we can take $e_1=w$. An element $x$ with 32-bit limbs $x_0,\ldots,x_7$ is encoded as $\iota(x)=2^{32}+\sum x_jw^j$. Hence $a$ is admissible if limb 0 of $-a$ lies outside $[2^{32},2^{33})$. The main sumcheck runs over the subfield $`K=\mathbb{F}_q[w^2]`$ of $q^4$ elements, for which $E=K\oplus wK$. We write $R_K=K[X]/\Phi$.

The matrix $A\in R_q^{\mathsf{k}\times m}$ is uniform, with rank $\mathsf{k}$ and width $m=2^{\nu}$, where $\nu=11$. A *column* is a vector in $R^m$ or $R_q^m$, and its coefficients are its *cells*. Put $`\mathrm{ev}_r(s)=\sum_j\mathrm{eq}(r,j)s[j]`$, which lies in $R_K$ for $r\in K^{\nu}$ and in $F$ for $r\in F^{\nu}$. A step folds $k\le 64$ columns, in three fixed classes.

- Class $\mathcal{Q}$ is range-checked. Its cells must lie in $`\mathrm{Dg}=\{-1,0,1,2\}`$, the roots of $\mathrm{Rng}(y)=u(u-2)$ with $u=y(y-1)$. Cells marked by a fixed 0–1 selector $\mathrm{sel}$ must be bits.
- Class $\mathcal{B}$ is unchecked and read modulo 2.
- Class $\mathcal{U}$ is unchecked and read modulo $q$.

In our prototype, $\mathsf{k}=8$ and $k=42$, and only 13 columns are in $\mathcal{Q}$.

Each column has its own *folding challenge*. Differences of challenges will be our denominators, so a column that is ever read modulo 2 needs differences that are invertible there too. For $\mathcal{Q}\cup\mathcal{B}$ the challenge is $`\sum_{p<140}b_p\sigma_pX^p`$, with uniform bits $b_p$ and signs $\sigma_p$. A *wide difference* is a nonzero $c-c'$ for two such challenges with equal signs $\sigma_p$. For $\mathcal{U}$ the challenge is sparser: it is uniform among the more than $2^{144}$ ternary elements of weight 32. A *light difference* is a nonzero $c-c'$ for two of those, or 1.

An *opening* of $C\in R_q^{\mathsf{k}}$ is a pair $(\bar{z},\bar{c})$ with $\bar{z}\in R^m$, $`\Vert\bar{z}\Vert_{\infty}\le 1023`$ and $A\bar{z}=\bar{c}C$, where $\bar{c}$ is a difference. The opening is wide or light as $\bar{c}$ is. Its *view* is $s=\bar{z}/\bar{c}\in R_q^m$. A wide opening also has a *parity*, $\bar{z}/\bar{c}\in F^m$.

We measure solutions in the norm that suits this ring. Since $X^{81}$ is a primitive cube root of unity, the cells of an element come in pairs $`(a_j,a_{j+81})`$, each a point of the hexagonal lattice. Put $`\Vert x\Vert_{\bullet}^2=\sum(a_j^2-a_ja_{j+81}+a_{j+81}^2)`$, summed over the pairs of all entries of $x$. For an element of $R$ this is the mean of $|\varphi(x)|^2$ over the 162 complex embeddings $\varphi$, and $`\Vert x\Vert^2/2\le\Vert x\Vert_{\bullet}^2\le 3\Vert x\Vert^2/2`$. A *solution* of Module-SIS is a nonzero $x\in R^m$ with $Ax=0$ and $`\Vert x\Vert_{\bullet}\le\beta=2^{27.4}`$. Its Euclidean norm is below $2^{28}$.

**Lemma 6 (one view per commitment).**

(a) Differences are units of $R_q$, and wide ones are also units of $F$. They satisfy $\Vert\bar{c}x\Vert\le 1.6181\Vert\bar{c}\Vert_1\Vert x\Vert$ and $`\Vert\bar{c}x\Vert_{\infty}\le 2\Vert\bar{c}\Vert_1\Vert x\Vert_{\infty}`$. Also $`\Vert\bar{c}x\Vert_{\bullet}\le W\Vert x\Vert_{\bullet}`$, with $W=121.7$ for wide differences and $W=64$ for light ones.

(b) Two openings of one $C$ have the same view and, if both are wide, the same parity, or else they give a solution. If both are light, that solution has $`\Vert x\Vert_{\bullet}\le 2^{26.5}`$.

(c) If all cells of a wide opening's view lie in $\mathrm{Dg}$, then its parity is the view modulo 2.

*Proof.* (a) Differences are nonzero with coefficients in $[-2,2]$, and wide ones are ternary, so they are nonzero in the fields. For the norms, group the coefficients in pairs $`(a_j,a_{j+81})`$. Multiplication by $X$ moves each pair to the next, and maps the last by $(a,a')\mapsto(-a',a-a')$. This map has order 3. Its powers have spectral norm at most the golden ratio, and absolute row sums at most 2.

For the last bound it suffices to show $|\varphi(\bar{c})|\le W$ at every embedding. In the light case, $|\varphi(\bar{c})|\le\Vert\bar{c}\Vert_1\le 64$. In the wide case, let $\varphi(X)=\exp(2\pi\mathrm{i}j/243)$ with $3\nmid j$, and let $\theta$ be the argument of $\varphi(\bar{c})$. Then $`|\varphi(\bar{c})|\le\sum_{p<140}|\cos(2\pi jp/243-\theta)|`$. Modulo $\pi$, the angles $2\pi jp/243$ are distinct multiples of $\pi/243$. So the sum is at most that over the 140 multiples nearest to $\theta$, which are consecutive, and this is at most $`\sin(140\pi/486)/\sin(\pi/486)<121.7`$.

(b) The vector $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'$ has $Ax=0$. A pair of cells of size at most 1023 adds at most $3\cdot 1023^2$ to $`\Vert\bar{z}\Vert_{\bullet}^2`$. So $`\Vert x\Vert_{\bullet}\le 2\cdot 121.7\cdot 1023\sqrt{3\cdot 81m}<2^{27.4}`$, with 64 in place of 121.7 in the light case. If $x=0$ in $R^m$, reduce modulo $q$ and modulo 2.

(c) The vector $\bar{z}-\bar{c}s$ vanishes modulo $q$, and its coefficients are at most $`1023+560<q`$ in size. So it is 0 in $R^m$. ∎

Lean proves (b) over any commutative ring and for any norm, given the bound on multiplication by differences and that they are units: the views agree, or $x$ is a nonzero kernel vector within the bound (`bind_single`). The view is taken through any ring map, and reduction modulo $q$ and modulo 2 together gives the view and the parity. The bounds of (a), the numbers in (b) and part (c) are on paper.

### C.2 The accumulator's relation

**Pages.** The verifier of a fold would normally be sent each column's commitment $C_i$ and an evaluation $V_i$. In our prototype the commitments alone take 245 kB, which a recursive verifier would have to hash in its circuit. So the prover packs these messages into a few more columns, called *pages*, and sends only the pages' commitments $D_i$ under the same $A$. Any check that needs the messages is left to the parent step, which folds the pages as columns of its own. It reads them only modulo $q$, so they need no range check either.

There are $`\mathsf{p}_1+\mathsf{p}_2`$ pages $G_i$, read by two fixed $`\mathbb{F}_q`$-linear maps. The first gives commitments in $R_q^{\mathsf{k}}$, namely $`\mathrm{val}_1(G_1,\ldots,G_{\mathsf{p}_1})=(C_1,\ldots,C_k,O_1,\ldots,O_{k_O})`$. The $O_j$ commit to columns that this step does not fold. The second, $`\mathrm{val}_2`$, takes the other pages to $(V_1,\ldots,V_k)$ over $R_K$. *Canonical* pages hold short digits.

**Sources.** A *format* says how a polynomial is stored. It fixes a number of columns, an $`\mathbb{F}_q`$-linear map $\mathrm{dec}$ from their cells to polynomials of degree below $n$, and a canonical short encoding. The standard format has two columns. Each ring element holds 16 limbs of ten base-13 digits ($13^{10}>2q$) and two spare cells, so $n=8192$.

A step can hold a polynomial in two ways, and we call both *sources*. A *slot* is a fixed tuple of $\mathcal{U}$ columns, folded now. A *pending commitment* (a "handle" in the code) is a fixed tuple of the $O_j$, committed now and folded by a later step. For instance, a union may fold its two inputs and leave its output pending until some step uses it.

A source is *dead*, meaning unused, or it is *live* and has a *type*: set or raw, a format, a size and a repeat-free bit. A live pending commitment also carries a list of *claims* that are still to be checked. Each claim fixes the value in $E$ of its reading, or of a tail, at a point, and so amounts to two $K$-affine equations in its cells. Last, it has an *erasable* bit, which says whether it may be dropped with those claims unchecked.

**Instances and witnesses.** An *instance* is the public part of a step's output. Most of it is left over from the protocol of Section C.3. It holds:

- the page commitments $D_i$ and the folding challenges $c_i$;
- the points $r\in K^{\nu}$, $r'\in K^{14}$ and $\rho\in F^{\nu}$ at which the sumchecks ended, and values $`y^{*},v_{\mathcal{Q}},v_{\mathcal{U}}`$;
- the left sides $T_l$ of its *ties*, which are equations on commitments, with challenges $\xi,\alpha$ over $K$ and values $`\tau_{\gamma}`$. Each $T_l$ is an $`\mathbb{F}_q`$-combination of the $C_i$ and $O_j$, and they are sorted into groups $\gamma$;
- a description of each source, with its type and any claims and erasable bit;
- two lists of pairs (name, type): a *header* of names that the step vouches for, and an *import log* of names that it takes on trust, for the final verifier to recompute from their lists;
- the system identifier and shape index of rule T5 below.

The relation has a parameter, the *mask* $M$, which is the set of pending commitments that the prover has dropped. A witness of $\mathrm{Acc}[M]$ has three parts: an accumulator $z\in R^m$ with cells in $[-512,511]$, a light opening of each $D_i$, and light openings of each live pending commitment outside $M$, whose view meets its claims. With $C,O,V$ read from the views of the pages, it must satisfy:

1. $Az=\sum c_iC_i$, $`\mathrm{ev}_r(z)=\sum c_iV_i`$ and $`\mathrm{ev}_{\rho}(z\bmod 2)=y^{*}`$.
2. $`v_{\mathcal{Q}}=\sum_{i\in\mathcal{Q},\,u<162}\mathrm{eq}(r',(i,u))V_{i,u}`$, where $`V_{i,u}`$ is coefficient $u$ of $V_i$, and likewise for $`v_{\mathcal{U}}`$.
3. $`\tau_{\gamma}=\sum_{l\in\gamma}\sum_{j\le\mathsf{k}}\alpha^{(l,j)}T_{l,j}(\xi)`$ for each group, within which the $\alpha^{(l,j)}$ are distinct monomials of degree at most 20 in the challenges $\alpha$.

Condition 1 is the folded claim. Conditions 2 and 3 are the checks that the verifier would have made, had it seen inside the pages.

The decider checks a stricter relation, $`\mathrm{Acc}_0`$. It also asks that every opening has $\bar{c}=1$, that pages and pending commitments are canonical, and that everything in $M$ is erasable. The *base* instance, which stands for an empty history, has all values zero, all sources dead and both lists empty. Zero is a witness for it.

### C.3 The protocol

The inputs are two public child instances, indexed by $I$, and a *statement*. The statement describes the step's sources and how they connect to the children's. It lists records of Section A on sources and explicit lists, with all their scalars, and the names that the step uses.

It also gives the step's binary circuit, as an efficiently decidable relation $`\mathcal{L}_{\Pi}`$ on the parities of the $\mathcal{Q}\cup\mathcal{B}$ columns. This relation includes $`d=H(\mathrm{id},\mathsf{w}_2)`$ for each name, whose chain $`(\mathsf{w}_0,\mathsf{w}_1,\mathsf{w}_2)`$ consists of base-4 digits in $\mathrm{Dg}$, then bits, then bits. We leave the proof of the circuit to any complete public-coin protocol $\Pi$ that ends in $F$-linear claims on the entries of the parities. For a fixed parity vector outside $`\mathcal{L}_{\Pi}`$, one of those claims must be false, except with probability $`\varepsilon_{\Pi}`$.

**The columns.** Each child's accumulator is cut into five columns $`s_{I,t}\in\mathcal{Q}`$, with

```math
z^I=\sum_{t<5}4^ts_{I,t}-171\cdot\mathbf{1},
```

where $\mathbf{1}$ has all cells 1. The children's pages and the step's slots are columns in $\mathcal{U}$. The rest are fresh columns: in $\mathcal{B}$ for the circuit, and in $\mathcal{Q}$ for name chains and quotients. A name chain does need its range check, because it binds only digits.

**What must hold of them.** Write $C^I,O^I,V^I$ for the values read from the page columns of child $I$. We test an equation in the ring as an equation of polynomials in $X$, so the prover supplies its quotient by $\Phi$. Below, $\mathrm{quo}$ stands for such a quotient. It has degree at most 160, over $`\mathbb{F}_q`$ or $K$, and is recomposed from fresh $\mathcal{Q}$ cells.

A *tie* $`T_l=T'_l`$ is an equation in $`\mathbb{F}_q[X]^{\mathsf{k}}`$. Its left side combines this step's commitments, and its right side is affine in the cells of the $\mathcal{Q}\cup\mathcal{U}$ columns.

- **(t1)** The digits recompose to the child's folded commitment: $`\sum_t4^tC_{I,t}=171A\mathbf{1}+\sum c_i^IC_i^I-\Phi\,\mathrm{quo}`$.
- **(t2)** The commitment of page column $i$ of child $I$ is $D_i^I$.
- **(t3)** A source is what it claims to be. A *link* equates all commitments of a slot, in order, with those of one source of a child. A *forward* does the same for a new pending commitment. A *naming* equates a slot's commitments with $`\mathrm{val}(\mathsf{w}_0)`$ in a name's chain.

A *constraint* is an equation in $K[X]$ that is affine in the same cells.

- **(c1)** The child's folded evaluation is right: $`\sum c_i^IV_i^I-\Phi\,\mathrm{quo}=\mathrm{ev}_{r^I}(z^I)`$.
- **(c2)** Conditions 2 and 3 hold for each child.
- **(c3)** Each slot meets its Ev records, and the claims of a pending commitment that it links. Each name meets the equations of its chain. The statement may add further constraints.

All ties and constraints have degree at most 322 in $X$.

**The messages.** The protocol has five phases.

0. *Commit.* The prover computes the $C_i=As_i$ and the $O_j$, and sends the commitments of the first $`\mathsf{p}_1`$ pages. The verifier draws $\xi,\alpha$ over $K$, and $\zeta\in E$.
1. *Evaluate.* The prover sends the $`\tau_{\gamma}`$, and the value at $\zeta$ of every reading and tail that occurs in an identity. The verifier tests each identity on these values, evaluating explicit lists itself. A value on a slot becomes a further constraint, **(c4)**. A value on a pending commitment joins its claims. The parties run $\Pi$.
2. *Sum.* The parties run the two sumchecks described below, which end at the points $(r,r')$ and $\rho$.
3. *Finish the sums.* The prover sends $`v_{\mathcal{Q}}`$, $`v_{\mathcal{U}}`$ and every $`y_i=\mathrm{ev}_{\rho}(s_i\bmod 2)`$. It packs every $`V_i=\mathrm{ev}_r(s_i)`$ into the remaining pages, and sends their commitments. The verifier makes the first sumcheck's final check with $`v_{\mathcal{Q}},v_{\mathcal{U}}`$, and the second's with the $y_i$ for $i\notin\mathcal{U}$. It computes all public factors of these checks itself, including those that involve the name matrices $B_i$.
4. *Fold.* The verifier draws the folding challenges $c_1,\ldots,c_k$. The output has $`y^{*}=\sum c_iy_i`$, and the new accumulator is $z=\sum c_is_i$.

The first sumcheck covers the ranges, ties and constraints together. At $X=\xi$, each constraint becomes an equation $\langle\Lambda_l,s\rangle=\theta_l$ over $K$ in the cells $s$. So does each group of ties, in the form $`\sum\alpha^{(l,j)}T'_{l,j}(\xi)=\tau_{\gamma}`$. The verifier draws weights $\mu_l,p_0,p_1\in K$ and a point $\vartheta\in K^{25}$. Let $`s_{\mathcal{Q}}`$ and $`s_{\mathcal{U}}`$ be the tables of cells on $`\{0,1\}^{25}`$, each zero outside its class, and split $\sum\mu_l\Lambda_l$ into $`(\Lambda_{\mathcal{Q}},\Lambda_{\mathcal{U}})`$ to match. The sumcheck has degree 5, and shows that

```math
\sum_{x\in\{0,1\}^{25}}\Big[\mathrm{eq}(\vartheta,x)\big(p_0\mathrm{Rng}(\tilde{s}_{\mathcal{Q}})+p_1\widetilde{\mathrm{sel}}\cdot\tilde{s}_{\mathcal{Q}}(\tilde{s}_{\mathcal{Q}}-1)\big)+\tilde{\Lambda}_{\mathcal{Q}}\tilde{s}_{\mathcal{Q}}+\tilde{\Lambda}_{\mathcal{U}}\tilde{s}_{\mathcal{U}}\Big]=\sum_l\mu_l\theta_l.
```

This is the saving: sets and pages enter only the last term, which is linear in their cells.

The second sumcheck, of degree 2 over $F$, covers the claims of $\Pi$ and each child's *parity claim*, $`\mathrm{ev}_{\rho^I}(s_{I,0}+\mathbf{1})=y^{*I}`$. The verifier draws a weight in $F$ for each claim, and the sumcheck shows their weighted sum.

**Typing rules.** So far the protocol proves identities among views. Lemma 1 turns these into facts about sets only if every input descends from a list, and no claim is lost on the way. Eight rules see to that. The verifier can enforce all but T1 from the instances and the statement.

- **T1.** A child without history is the base instance. One step cannot check this, so it is a hypothesis on the tree in Section C.5.
- **T2.** Links and forwards address live sources and keep the type. A live slot is linked, cites a name (T7), or is an output or hint of exactly one record. A live pending commitment is either a forward or such an output or hint, and never both. The inputs of records are explicit lists, or set slots that are linked or cite a name. The input of Ev is a slot. Outputs are sets, hints are raw, and sizes obey Section A.
- **T3.** Every column gets a random folding challenge in phase 4.
- **T4.** A link carries all claims of the pending commitment into (c3). A forward copies the source's whole description, and a forward of a child's slot has no claim. Only outputs of Un and List, forwards of slots, and forwards of erasable pending commitments are erasable. Every other live pending commitment of a child must be linked or forwarded.
- **T5.** The instances and the statement are fixed before phase 0. Under Fiat–Shamir they are all hashed, with $\mathrm{id}$, and all matrices are expanded from the seeds in it. Every $\mathrm{id}$ has the same seed for $A$, and contains a *system identifier*, which lists all formats and all *shapes* of step. A shape fixes $k$, the classes, $\mathrm{sel}$, the $\mathrm{val}$ maps, the sources, the groups of ties and $\Pi$. All shapes share $A$, $\beta$ and the challenge sets of Section C.1. The verifier writes the identifier and its shape's index into the instance that it outputs. A parent checks the identifier, and reads the child and its relation $\mathrm{Acc}$ by that shape.
- **T6.** The format is part of $\mathrm{id}$, and a naming uses the $\mathrm{id}$ of its slot's format. The honest format is a function of $|S|$.
- **T7.** A slot *cites* a name if it has a naming for it, and the pair (name, its own type) is in a child's header or enters the import log. Any other live set slot may have a naming too, which is how a step creates a name. A pair in the header is copied from a child's header, or is the name and type of a live set slot with a naming. The import log contains both children's logs. The repeat-free bit passes along links, forwards and citations. Otherwise it is set only on explicit or imported lists without repeats, on the outputs of a Part whose input has it, and on a quotient whose dividend has it. The repeat-free form needs the bit on its input.
- **T8.** The scalar $a$ is admissible, Part carries its tail identities, and the side conditions of membership and non-membership hold.

Without T1 or T2, a forger links an arbitrary polynomial as a set. Without T3, a column whose challenge is 0 drops out of the fold and can claim any value. Without T4, it erases a hint and so passes any partition, or links a pending commitment without its claim and so makes any polynomial a set. The output of a union is safe to erase because nothing is concluded from it until it is used, whereas a quotient already asserts that one set contains another.

Without T5, the forger picks an element after seeing $\zeta$, and fits any view in about $2^{32}$ tries. Or it has a child read by the wrong shape, so that an untyped column is linked as a set. Without T6, one commitment can be decoded in two formats. Without T7, it declares $`\{x,x\}`$ repeat-free, and the hints $\alpha=1-\iota(x)Y$, $\beta=0$ pass on either side of a partition. Without T8, a lone element with $\iota(x)=-a$ passes on either side with $u=0$.

Rule T4 also constrains honest provers. A shape must fold at least as many sources as its children may leave non-erasable, or else steps with a single child must clear the backlog.

### C.4 Extraction from one step

A prover *succeeds* if the verifier accepts, and the prover outputs a mask $M$ and a witness of $\mathrm{Acc}[M]$ for the output instance. From that witness we want a *good extraction*. This is an opening of every $C_i$, light on $\mathcal{U}$ and wide elsewhere, with three properties. The views satisfy all ranges, ties and constraints. The parities lie in $`\mathcal{L}_{\Pi}`$ and meet the children's parity claims. And every identity whose pending commitments lie outside $M$ holds in $E[Y]$ for the views.

A mask passes down to the children. Let $M_I$ be the set of live pending commitments of child $I$ that are neither linked nor forwarded to a pending commitment outside $M$.

**Theorem 1 (one step of the fold).** Consider one interactive step with $k$ columns, public children, and a statement that obeys the typing rules and has $`N_{\mathrm{id}}`$ identities.

(a) Let the statement be true, with any repeat-free identities chosen as in Lemma 1(c). Let the prover hold witnesses of $`\mathrm{Acc}_0`$ for the children, and hold its slots and pending commitments in canonical form. Then the verifier accepts, and the output is in $`\mathrm{Acc}_0`$ whenever $z$ is in range.

(b) A good extraction, with the output witness, contains witnesses of $\mathrm{Acc}[M_I]$ for both children and a preimage of each name.

(c) For every prover there are an extractor and a reduction $\mathsf{R}$ whose expected numbers of runs are at most $k+1$ and $`(N_{\mathrm{id}}+2)(k+1)`$. The probability that the first run succeeds and the extractor finds no good extraction is at most

```math
k2^{-140}+\frac{493}{|K|}+\frac{23}{|F|}+\varepsilon_{\Pi}+\frac{2nN_{\mathrm{id}}}{|E|}+\Pr[\mathsf{R}\text{ outputs a solution}].
```

At $k=42$ the first three terms come to $2^{-133.8}$, and each identity adds about $2^{-274}$. The last term has a weaker bound, because $\mathsf{R}$ runs in expected time. Suppose that strict time $t$ finds a solution with probability at most $t/2^{186}$ (Section G.1), and that a run with its checks takes time $\mathsf{T}$. Then Lemma 5 bounds the term by $`2\sqrt{(N_{\mathrm{id}}+2)(k+1)\mathsf{T}/2^{186}}`$. For up to three identities this is below $2^{-88}\sqrt{\mathsf{T}}$, which reaches 1 at $\mathsf{T}=2^{176}$.

What matters most is that the children's relation is the same as the output's, with the same range and the same $\beta$. Every opening is either a difference of two accumulators of one step, both within the range, or is passed on unchanged. So fractions never compound.

If $z$ falls out of range in (a), the honest prover must try again with new folding challenges. We have no bound on the number of tries, but our prototype needs few (Section G.2).

*Proof.* (a) Every integer in $[-512,511]$ is $`\sum_{t<5}4^td_t-171`$ with $d_t\in\mathrm{Dg}$, and it equals $d_0+1$ modulo 2. Every residue modulo $q$ has 18 digits in $\mathrm{Dg}$, since $4^{18}>q$, so the quotients and name chains can be written down. All ties, constraints and identities hold, by Lemma 1(c), and conditions 1 to 3 follow by linearity.

(b) The views of the digit columns lie in $\mathrm{Dg}$, so $z^I$ is an integer vector in range. A view satisfies $As_i=C_i$, so (t1) modulo $\Phi$ gives $Az^I=\sum c_i^IC_i^I$, the first equation of condition 1. The second is (c1), and the third follows from the parity claim and Lemma 6(c). Conditions 2 and 3 are (c2).

By (t2), the light openings of the page columns open the $D_i^I$. A linked pending commitment is opened by its slot's columns (t3), and its claims are true by (c3). One that is forwarded outside $M$ is opened by the output witness, which meets the copied claims. For a name, the ranges, (t3), (c3), Lemma 6(c) on the bit cells, and $`\mathcal{L}_{\Pi}`$ together give a preimage.

(c) Fix $A$ and the prover's randomness. This fixes everything up to the message of phase 0.

*Opening the columns.* After a success, apply Lemma 3 to each folding challenge $c_i$ in turn. Keep all other challenges, and the signs of $c_i$ if it is wide, and let $\mathcal{S}$ be the successes. This costs at most $k$ expected runs, and fails with probability at most $k2^{-140}$.

A run and its partner share all the $D$ and $y$. Their pages have the same views, or else Lemma 6(b) gives a solution. So they agree on $C$ and $V$. Subtracting condition 1, with $\bar{z}=z-z'$ and $`\bar{c}=c_i-c'_i`$, gives

```math
A\bar{z}=\bar{c}C_i,\qquad\mathrm{ev}_r(\bar{z})=\bar{c}V_i,\qquad\mathrm{ev}_{\rho}(\bar{z})=\bar{c}y_i.
```

Hence $(\bar{z},\bar{c})$ opens $C_i$, its view has $`\mathrm{ev}_r(s_i)=V_i`$, and for $i\notin\mathcal{U}$ its parity evaluates to $y_i$. For $i\in\mathcal{U}$ the value $y_i$ may be false, but it cancels in every other difference and enters no check. We take the mask and the openings of pending commitments from the first run.

*Fixing the views.* A trial, for Lemma 4, is a run from the prover's first message onward, together with the searches above. Suppose that it succeeds, opens every column and meets no solution, and yet its extraction is not good. It is in *case 0* if a range, tie, constraint or parity condition fails, and its key is then $C$, $O$, the views and the parities. Otherwise it is in *case* $t\ge 1$, where identity $t$ is the first false one whose pending commitments lie outside $M$. The key then includes the views of those commitments too.

The case can be decided efficiently. The reduction $\mathsf{R}$ makes one trial and, if that falls in some case, repeats until the same case returns. By Lemma 4(a), each of the $`N_{\mathrm{id}}+1`$ cases costs at most $k+1$ expected runs. Suppose that the two keys differ. Then either $(C,O)$ differ, so that one of the first $`\mathsf{p}_1`$ pages has two views, or some commitment has two views or two parities. Either way Lemma 6(b) gives a solution. By Lemma 4(b), it remains to bound the probability of each case with a fixed key.

*Case 0.* By the openings and condition 2, $`v_{\mathcal{Q}}=\tilde{s}_{\mathcal{Q}}(r,r')`$ and $`v_{\mathcal{U}}=\tilde{s}_{\mathcal{U}}(r,r')`$, and the $y_i$ that the verifier reads are true. So both sumchecks end in true values. By condition 3, each $`\tau_{\gamma}`$ is the true function of the fixed $(C,O)$.

Suppose that a range, tie or constraint fails. If the first false item among the ties and (c1) to (c3) is a tie, then $`\sum\alpha^{(l,j)}(T_{l,j}-T'_{l,j})(\xi)`$ over its group is a fixed nonzero polynomial of degree at most 342. If it is a constraint, the degree is at most 322. Outside the zeros of that polynomial, and at once for a false range or a false (c4), the true sum minus the claimed sum is a nonzero polynomial in $(p_0,p_1,\vartheta,\mu)$. It has degree at most 26, and is fixed before those challenges. The sumcheck adds $5\cdot 25$, for a total of $493/|K|$.

Otherwise a parity condition fails. Then some claim over $F$ is false, except with probability $`\varepsilon_{\Pi}`$. The weights cancel it with probability $1/|F|$, and the sumcheck adds $22/|F|$.

*Case $t$.* The values sent for slots are true by (c4), and those for pending commitments are true by the output witness. So a fixed nonzero polynomial of degree at most $2n$ vanishes at $\zeta$. ∎

Lean proves the algebra of opening the columns: two runs read the same values from their pages unless the two openings of a page give a solution (`common_pages`), and their difference opens $C_i$ with the claimed evaluation (`subtract`). The protocol, the extractor and the bound are on paper.

### C.5 Trees of steps

Theorem 1 does not extend by itself to a recursive proof. There the children's instances are hidden in cells, and their challenges are hashes computed in a circuit. Even a formal count of the extractor's runs grows too fast. Each level of Fiat–Shamir takes that count from $T$ to $(k+1)T^2$, which passes $2^{128}$ at depth 2, 3 or 4, from $T=2^{40}$, $2^{20}$ or $2^8$. ([Extraction from a tree of folds](release-then-fold-extraction.md) works at bounded depth, for another fold and with challenges derived outside the circuit.) So we assume that a whole tree has been extracted, and prove that the typing rules then give its sets their meaning.

An *extracted tree* is a tree of accepted steps that obey the typing rules, with base instances as its leaves. The root has a witness of $\mathrm{Acc}[M]$ with everything in $M$ erasable. Each step has a good extraction from its witness, and each child's witness is the one from Theorem 1(b). Each pair in the root's import log comes with a list $S$ that has the stated type, and whose honest name $\mathsf{D}(S)$ is the stated name.

A graph is unrolled into a tree, because two parents may extract different witnesses for one child. If it reuses steps, a graph of height $h$ can unroll to $2^h$ leaves, and both the assumed extraction and the computation in Proposition 7 grow with the tree.

The labels of Section A are now sources and names. An imported name derives its list, and links, forwards, namings and citations pass derived multisets on. Call a source *open* if it is a live slot, or a live pending commitment outside its step's mask.

**Proposition 7 (an extracted tree holds the right sets).** From an extracted tree one can compute a solution or a name collision, or else the following hold. Every open set source reads as $g_S$ for the multiset $S$ that it derives, with true size and repeat-free bit. Every Quot, Part and Ev is true, and no name derives two multisets.

*Proof.* Compare all openings of equal commitments and all preimages of equal names, including the honest ones of the imported lists, which have $\bar{c}=1$. If this gives no solution and no name collision, then each commitment has one view, and each name has one format and one $C$. By T5, a parent reads each child by the shape that made it, with the same $A$ and $\beta$. By T4 and induction from the root down, every mask is erasable.

Now induct on height. A linked slot, or a forward outside the mask, has the commitments and type of a child's source, which is open by the definition of $M_I$. A slot that cites a name has the $C$ and type of an imported list, which reaches the root by T7, or of the lower slot that put the pair in a header. So the inputs of the step's records are correct.

The outputs and hints of Quot and Part are never masked, and the only pending commitment of Un or List is its output. So the identities behind an open output hold, and Lemma 1(b) applies, by T7 and T8. The repeat-free bits stay true because part of a repeat-free list is repeat-free. The Ev records hold by (c3). ∎

Lean proves the first step for commitments, with one set of differences and one bound: in any family of openings, two openings of one commitment give a solution, or the view depends only on the commitment (`one_view`). The names, the typing rules and the induction over them are on paper.

**Names are not unique.** The protocol tests only the decoded polynomial, and nothing forces a slot to use the canonical encoding. Setting a spare cell to 1 leaves the decoded polynomial as it was, so all checks pass, but it changes $C$ and the name. Someone who holds only the list may then be unable to open a name that was correctly proved. So a name must be recomputed before any lasting state depends on it.

**Deferring the name matrices.** In Theorem 1 the verifier computes $`\tilde{\Lambda}_{\mathcal{Q}}(r,r')`$ itself, which means reading the matrices $B_i$. A recursive verifier would rather defer that work. It would be sent the part that depends on the matrices, as a value $\mathsf{v}$, and would merge its children's deferred claims into a second value $\mathsf{v}'$. Both enter a final check, as $`\mathsf{v}\,\mathsf{a}+\mathsf{v}'\mathsf{a}'`$ with known $\mathsf{a},\mathsf{a}'$.

It is tempting to keep only a combination $\mathsf{v}+\mathsf{w}\mathsf{v}'$ for the decider. If the weight $\mathsf{w}$ is known before the values, this makes our fold forgeable. The pair $(\mathsf{v}-\mathsf{w}e,\mathsf{v}'+e)$ has the same combination, but it moves the final check by $e(\mathsf{a}'-\mathsf{wa})$, which can absorb any false claim. Keeping the two values apart is not yet enough. If further factors are deferred and the first value is $`\tilde{\Lambda}_{\mathcal{Q}}+\mathsf{w}\tilde{\Lambda}_{\mathcal{U}}`$, the same shift works inside it. The checks over $F$ read public tables too, so we need one more rule in each field.

- **T9.** Each final check has one value $\mathsf{v}$, which is its whole deferred part, so that $\mathsf{a}=1$. This value is a linear functional of the tables. The verifier computes the functional's coefficients from the recorded challenges, points and end values ($`v_{\mathcal{Q}},v_{\mathcal{U}}`$ or the $y_i$), and it computes $\mathsf{a}'$ from the children's instances. The values $\mathsf{v}$ and $\mathsf{v}'$ are sent before the folding challenges, and are separate conditions of $\mathrm{Acc}$. They are never erased, are zeroed only for a base child, and are checked by the decider. Claims are added together only under a challenge drawn after their values.

Under T9, every sent term of a final check is true in the output relation, so case 0 is argued as before. A child's false claim would have to survive its weight, then $\log_2|B|\le 25$ sumcheck rounds of degree 2 on the table $B$ of all deferred matrices, and then one late challenge. That has probability at most $52/|K|$, or $52/|F|$, which moves the $2^{-133.8}$ of Theorem 1 to about $2^{-133.7}$. Theorem 1′ of [the companion page](../sets/inherited-multiset-names.md#deferring-the-matrices) gives the proof in full, for its form of the same step. Each round sends two field elements, which fit in one hash call, so the merge adds at most 25 calls in each field. The prices in Section G do not include it.

## D. Log and seal

The fold checks every set operation when it happens. Log-and-seal waits. An ordinary step draws no challenge and tests no identity. It only hashes a record, such as "$`d_3`$ names the union of $d_1$ and $d_2$", together with its children's logs. We call the resulting log its *bag*. Meanwhile the sets travel with the proof.

When enough records have gathered, a prover that holds the sets makes a *seal*. It evaluates each polynomial at one random point, where the identities can be tested, and proves all the values with one short combination $z=\sum c_is_i$. The sets may then be dropped. A *discharge* is a step that verifies seals in its circuit and removes their records from the bag. Whatever is left at the end is settled by the *root*, the final verifier, which runs outside any circuit.

Two things keep the depth out of the security proof. First, $z$ is tested and never folded again, so fractions cannot compound. Second, no circuit derives a seal's challenges. A discharge takes them as given and logs where they came from, and the root checks them against a random oracle. The price is that the root's work grows with the number of seals.

### D.1 Algebra

Unless they solve Module-SIS, two openings of a commitment agree as fractions over the ring itself, and not only modulo $q$. So a view can be read modulo anything that keeps the denominators invertible. Here we choose an ideal whose quotient holds 256-bit elements directly.

Let $R=\mathbb{Z}[X]/(X^{64}+1)$, $b=332$ and $I=(X^2-b)$. The number $p=b^{32}+1$ is prime, and $X^{64}+1\equiv p$ modulo $X^2-b$, so $`R/I=\mathbb{F}_p[X]/(X^2-b)`$. We write $\mathrm{rd}$ for reduction modulo $I$, and $y=y_0+y_1X$ for an element of $R/I$. Concretely, $\mathrm{rd}$ reads the coefficients of the even powers of $X$ as the base-$`b`$ digits of $y_0$, and those of the odd powers as the digits of $y_1$.

The sets live over $`E=\mathbb{F}_p`$. An element $x$ with bytes $x_j$ is encoded as $`\iota(x)=\sum_{j<32}(x_j+1)b^j\in[1,p)`$. Take $m=4096$ and $n=2m$. A vector $\sigma\in(R/I)^m$ stands for the polynomial $`h=\sum_j(\sigma_{j,0}+\sigma_{j,1}Y)Y^{2j}`$. If $`\mathrm{ev}_{\zeta}(\sigma)=\sum_j\zeta^{2j}\sigma_j`$ equals $y$, then $h(\zeta)=y_0+\zeta y_1$. Every class modulo $p$ has 32 base-$`b`$ digits in $[-166,166]$, and a fixed choice of them gives the *canonical* $s\in R^m$ with $\mathrm{rd}(s)=\sigma$.

The challenge set $\mathcal{C}$ holds the $2^{133.28}$ elements that have 30 coefficients $\pm 1$, 13 coefficients $\pm 2$ and the rest 0. So $\Vert c\Vert^2=82$, and $\Vert cx\Vert\le T\Vert x\Vert$ with $T=56$. A difference of two challenges has squared norm at most 328, just below $b$, and that is what will make it invertible.

The commitment has two levels, with uniform matrices $A$ modulo $q$ and $A'$ modulo $q'$. The first is $C=As$. Let $\mathrm{nib}(C)$ be the vector of its base-16 digits in $[-8,7]$, and let $\Gamma$ recompose them. The second, shorter commitment is $C'=A'\mathrm{nib}(C)$, and the set's name is that of Section A for $C'$. The root accepts one $\mathrm{id}$, fixed before the attacker starts, which holds the seeds of $A$ and $A'$ beside those of the name's stages.

A seal will test a combination of the vectors $s$ against a norm bound $B$, and the same combination of the digit vectors against $B'$, where $`8TB<q`$ and $`8TB'<q'`$. So an *opening* of $C'$ is a triple $(\bar{t},\bar{z},\bar{c})$ with

```math
A'\bar{t}=\bar{c}C',\qquad A\bar{z}=\Gamma\bar{t},\qquad\Vert\bar{t}\Vert\le 2B',\qquad\Vert\bar{z}\Vert\le 2B,
```

where $\bar{c}$ is a nonzero difference of two challenges, or is 1 for an *exact* opening. Its *view* is $\mathrm{rd}(\bar{z})/\mathrm{rd}(\bar{c})$. Our reduction looks for a *win*, which is any of four things: a nonzero kernel vector of $A$ of norm at most $8TB$, one of $A'$ of norm at most $8TB'$, a name collision, or a collision of $H$.

**Lemma 8 (one view through two levels).**

(a) For every opening, $\mathrm{rd}(\bar{c})$ is a unit.

(b) Two openings of one $C'$ with different views give a win.

(c) Say that challenges $c_i$ pass the *filter* if $\sum_i|\varphi(c_i)|^2\le\eta^2$ at every complex embedding $\varphi$ of $R$. If they do, then $\Vert\sum c_is_i\Vert^2\le\eta^2\sum\Vert s_i\Vert^2$ for all vectors $s_i$.

*Proof.* For $x\in R$, $\Vert x\Vert^2$ is the mean of $|\varphi(x)|^2$ over the embeddings.

(a) A non-unit lies in a prime ideal that contains $I$, and such an ideal has norm at least $p$. By the inequality of arithmetic and geometric means, we would have $`332^{32}<p\le|\mathrm{N}(\bar{c})|\le\Vert\bar{c}\Vert^{64}\le 328^{32}`$, which is false.

(b) The vector $\bar{c}'\bar{t}-\bar{c}\bar{t}'$ is in the kernel of $A'$, and has norm at most $8TB'$. If it is 0 over $R$, then $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is in the kernel of $A$, with norm at most $8TB$. If that too is 0 over $R$, reduce modulo $I$ to see that the views agree.

(c) Apply Cauchy–Schwarz at each embedding and entry, and average. ∎

Lean proves that $p$ is prime (`p_prime`), the bound $\Vert cx\Vert\le\Vert c\Vert_1\Vert x\Vert$ (`op_le`), and parts (a) and (b) in this ring with these challenges (`denom_unit`, `seal_bind`). Part (c) is on paper.

### D.2 Protocol

Labels are now names, and we use neither sizes nor the repeat-free form. Each polynomial fills one *column*, a vector $s\in R^m$, so a set has at most $n$ elements.

Circuits compute the hash $H$, but they never call the random oracle $G$. We think of $G$ as a table of independent entries, indexed by one, two or three digests. The entries $\gamma=G(u_0)$ and $\zeta=G(u_0,u_1)$ are uniform in $`\mathbb{F}_p`$. The entry $G(u_0,u_1,u_2)$ holds $k$ uniform folding challenges $c_i\in\mathcal{C}$ and $\mathsf{g}$ uniform *work bits*, which a sealer must make zero by trial.

**Bags.** A *node* is a triple (item, $\beta_L,\beta_R$), where $\beta_L$ and $\beta_R$ are hashes of other nodes, or nil. A *bag* is everything below one node, and is known by that node's hash $\beta$. Each step publishes a *header*, made of a set of names and a bag.

An ordinary step, which we call *operate*, puts one node above its children's bags. It checks that the inputs of the node's record lie in the children's name sets, and that each of its own names is a child's name or an output. A record's hints get their names only later, when it is sealed or decided by the root.

An item is nil, a record of Section A, or a *carried item*, which no seal can settle. There are four kinds.

- An *import* is a name that the root will recompute from a list on the ledger. It counts as a List record.
- A *receipt* says which challenges a seal used.
- A *verifier record* is the unfinished part of verifying an outer proof.
- A *table claim* is a claim about a public table, such as the matrix $A$.

**Seals.** The sealer describes the part of the bag that it will settle by a *traversal* $\tau$. This lists nodes in order. For each child hash, it either points to a listed node or marks a *cut*, where the seal stops. It numbers the Ev records $1,\ldots,\nu$, and maps every label and hint of a listed record to one of $k-1$ columns. Column $i$ takes its name $d_i$ from a listed record or from a list of hint names. Unused columns take the name of $s=0$.

The Ev records $`g_{(j)}(z_j)=v_j`$ concern many different points, and we want to open the columns at only one. So the last column holds the usual combination of quotients, each of which is a polynomial exactly if its record is true. With fresh salts, the sealer does three things.

1. It fixes the statement, as $`u_0=H(\mathrm{id},\beta,H(\tau),\text{hint names},\mathrm{salt}_0)`$, and gets $\gamma$. Column $k$ is the raw polynomial $`\mathrm{Qt}=\sum_{j\le\nu}\gamma^j(g_{(j)}-v_j)/(Y-z_j)`$.
2. It fixes that column, as $`u_1=H(d_k,\mathrm{salt}_1)`$, and gets $\zeta$. It computes the values $`y_i=\mathrm{ev}_{\zeta}(\mathrm{rd}(s_i))`$.
3. It fixes the values, as $`u_2=H((d_i,y_i)_{i\le k},\mathrm{salt}_2)`$, changing the salt until the work bits vanish. It answers the folding challenges with $z=\sum c_is_i$ and $`t=\sum c_i\,\mathrm{nib}(C_i)`$.

The seal's verifier $\mathrm{Ver}$ takes the challenges $(\gamma,\zeta,c)$ as given. It recomputes $u_0,u_1,u_2$ and makes five groups of checks.

- *The traversal.* The first listed node has hash $\beta$, and an earlier node points to each of the others. Every non-nil child hash of a listed node is a cut, or is the hash of the node that it points to (*closure*). Each listed Ev record has its own number, at most $\nu$, and unused numbers have no term in $\mathrm{Qt}$.
- *The names.* Those under $u_2$ agree with the traversal's map, with the fixed name of $s=0$ on unused columns, and with the $d_k$ under $u_1$. Each has a preimage, which gives its commitment $`C'_i`$.
- *The side conditions.* Each $a$ is admissible, and $\zeta$ is none of the $z_j$. A test of an element $x$ has $z_j\iota(x)=1$, with the bytes of $x$ range-checked, and non-membership has $v_j\ne 0$ in $`\mathbb{F}_p`$.
- *The identities.* Every identity, and the definition of $\mathrm{Qt}$, holds at $\zeta$ on the values $`y_{i,0}+\zeta y_{i,1}`$.
- *The combination.* The norms are $\Vert z\Vert\le B$ and $\Vert t\Vert\le B'$, and

```math
A't=\sum c_iC'_i,\qquad Az=\Gamma t,\qquad\mathrm{ev}_{\zeta}(\mathrm{rd}(z))=\sum\mathrm{rd}(c_i)y_i.
```

A seal is *valid* if it passes with the challenges that $G$ gives, and its work bits are zero. Its *content* is everything hashed into $u_0,u_1,u_2$, together with the $`C'_i`$.

The order matters. If the traversal were not under $u_0$, a forger could repeat and renumber false evaluations after seeing $\gamma$, to make their errors cancel. If $\zeta$ came before the names, it could commit to polynomials that fit only there. If the $c_i$ came before the $y_i$, it could balance one false value with another. And without closure, it could leave a false record out.

**Discharges.** A *discharge* is a step with one child. Its witness holds seals, with challenges on which they pass $\mathrm{Ver}$, and the first seal starts at the top of the child's bag. Each cut either starts another seal of this step or is *kept*. The step's name set lies within the child's.

The new bag is a chain of nodes that has every kept cut as a child. It holds a receipt $(u_0,u_1,u_2,H(\text{challenges}))$ for each seal, and every carried item that the seals list. The one exception is that the step may *run* a listed verifier record, and log the resulting table claims in its place.

Verifier records arise because the outer proof of a discharge has two parts, and the second needs the seals' challenges. A parent verifies only the first part. It must then log, in one more node, a verifier record with the circuit, its shape, the transcript states, the end claim and the values $H(\text{challenges})$. To run the record is to open those hashes and verify the second part with the challenges inside. The hashes ensure that these are the challenges of the receipts.

**The root** verifies both parts of the top proof. It may check further seals as a discharge does, and it opens the rest of its bag down to nil. It decides the remaining records exactly, side conditions included, from exact openings and preimages of their names. It checks imports against the honest names of the ledger's lists, and receipts against $G$, work bits included. Last, it runs the verifier records and checks all table claims.

One false item thus spoils every proof above it, and operate steps do not notice. So a prover that receives a bag must decide its pending items for itself before merging.

**The extraction assumption.** We assume that the outer proof system has a straight-line extractor, one that does not rewind. Run from the top, it returns a witness for the step of every proof that is verified by the root or inside an extracted witness. For a discharge it need do so only if the second part was accepted with true table claims, and the witness then has the record's hashes of challenges. It fails with probability at most $\kappa$ per distinct proof. For recursive hash-based proofs this is a heuristic ([Chapter 7](../../07-recursion.md)).

**Lemma 9 (no record is lost).** Suppose that the root accepts, no extraction fails, and no two nodes or lists of challenges seen in the run collide under $H$. Then all steps are extracted, every seal of a discharge is valid, and every record logged by a step is listed in a valid seal or decided by the root.

*Proof.* Let $\mathrm{Reach}(\beta)$ be the nodes seen in the bag $\beta$. An operate step keeps those of both children. At a discharge from $\beta$ to $\beta'$, every node of $\mathrm{Reach}(\beta)$ is listed or lies in $\mathrm{Reach}(\beta')$. This follows by induction on the distance from $\beta$, since by closure a child of a listed node is listed, starts another seal, or is kept. So along any path of extracted steps to the top, a record is listed in a seal or reaches the root, and a carried item is run or reaches the root.

Now induct downward. The parent of a discharge logs its verifier record. That record is therefore run among the steps already extracted, or by the root, and its table claims reach the root. Hence the discharge is extracted. Its receipts reach the root too, so its challenges are those of $G$, with zero work bits. ∎

**Rules for the outer proof (sketch).** A careless outer proof can make the extraction assumption plainly false. If it merges table claims, then $\kappa$ must cover the merge, which needs rule T9 of Section C.5. There are two more rules. The first is for a system that tests the equations of $\mathrm{Ver}$ at a random point modulo a prime $`P<p`$ of its own, with quotients that the prover supplies.

- **K1.** (i) Every equation over $`\mathbb{F}_p`$ is stated on digits in base $b$, as $`\mathrm{rd}\,\mathsf{E}=0`$, and an inequality by means of an inverse. An equation $`\mathrm{rd}\,\mathsf{E}=0`$ is written as $\mathsf{E}=(X^2-b)\mathsf{H}$ in $R$. The element $\mathsf{H}$, all quotients by $q$ and $q'$, and all digits are range-checked, and are fixed before the outer proof's challenges. (ii) Equations are batched by their monic modulus, and each batch has one unchecked quotient of fixed degree. Each equation, reduced by its modulus over $\mathbb{Z}$, stays below $P$ whenever its cells are in range. (iii) These batches and the batch of scalar equations are added under independent weights, which are drawn with the test point, after all quotients.
- **K2.** The parameters in $\mathrm{id}$ fix the circuit and shape of every verified proof and verifier record, along with $n$, the digit maps and the stages of a name. The parent checks this.

Under K1 each batch vanishes by itself modulo $P$. Then so does each equation, and being below $P$ it vanishes over $\mathbb{Z}$. An honest $\mathsf{H}$ is short, since $`b\Vert\mathsf{H}\Vert_{\infty}\le\Vert\mathsf{E}\Vert_{\infty}+\Vert\mathsf{H}\Vert_{\infty}`$. Let the weights within a batch be the values $\mathrm{eq}(r,j)$ at a random point $r$. Then the largest degree in any round of this test is 127, that of a product of two ring elements times its batch's weight, so the test adds $127/P$ to $\kappa$ for each oracle query, or $2^{-145}$ at $P\approx 2^{152}$. This is the chance of a lucky answer, and one union bound over all queries, those in extracted witnesses included, covers every proof. So Theorem 2 and Corollary 10 pay this part of $\kappa$ once, and not once per proof. Section G.4 counts the cells that the rule adds.

Without (i), an unchecked quotient by $X^2-b$ would test the equation modulo $P$ instead of $p$, and multiples of $p$ are too large to range-check. Without (iii), a forger can use the identity $X^{64}+1-(X^2-b)\mathsf{h}=p$, where $\mathsf{h}$ is integral of degree 62. It makes the two moduli coprime modulo $P$, so quotients sent after the weights absorb any defect that their degrees allow.

### D.3 Soundness

We treat the adversary, the root and the extractor as one machine, and rewind that machine by changing entries of $G$. A seal's challenges come straight from $G$, however deep the seal lies. So each seal is rewound by itself, and the costs add where nested rewinding would multiply them.

Call the machine $\mathsf{P}$. After running the three algorithms, it checks every seal that it has found against $G$, and outputs the valid ones. It makes at most $Q$ queries to $G$, these checks included, extracts at most $N$ proofs, and takes time $\mathsf{T}$. Let a seal have at most $\nu$ Ev records. Put $k'=k2^{-\mathsf{g}}$, since only one query in $2^{\mathsf{g}}$ can give a seal whose $k$ columns need opening.

**Theorem 2 (log-and-seal at any depth).** Make the extraction assumption.

(a) There is a reduction $\mathsf{R}$, of at most $1+(2+3k')Q$ expected runs of $\mathsf{P}$, with the following property. The probability that the root accepts while extraction fails or the logged records are not true is at most

```math
N\kappa+Q\left(\frac{k'}{|\mathcal{C}|}+\frac{2n+2\nu}{p}\right)+\Pr[\mathsf{R}\text{ wins}].
```

(b) Let $H$ be a random oracle of $\lambda$ bits, with $Q_H$ queries per run, all hash calls in extracted witnesses included. Let a seal open at most $\mathsf{s}$ digests. Then the wins of $\mathsf{R}$ used in (a) are collisions of $H$ with probability at most $((5+k')\mathsf{s}QQ_H+Q_H^2/2)/2^{\lambda}$.

At $\nu=2^{16}$, the middle term of (a) is below $Q(k'2^{-133.2}+2^{-250})$. The real loss is the factor $Q$ in the reduction's time, and Section G counts what it costs in bits.

*Proof.* (a) Fix all the randomness of $\mathsf{P}$ except $G$. A *prefix* is one of three kinds: $u_0$, $(u_0,u_1)$ or $u=(u_0,u_1,u_2)$. Its *block* is the set of entries of $G$ whose index begins with it, and it is *asked* if the run queries its block. Until the first such query, the run does not depend on the block. So whether a prefix is asked depends only on the other entries. The prefixes of a valid seal are asked, and a run asks at most $Q$ of each kind.

*Opening the columns.* If the output has a valid seal at $u$, the search $`\mathsf{X}_u`$ takes the first one and applies Lemma 3 to each folding challenge in $G(u)$. A rerun counts as a success if it too outputs a valid seal at $u$. Given the other entries, with $u$ asked, the work bits vanish with probability $2^{-\mathsf{g}}$. So all the $`\mathsf{X}_u`$ together cost at most $k'Q$ expected runs, and fail with probability at most $k'Q/|\mathcal{C}|$.

A partner with different content gives a win, by comparing hash preimages from the top and applying Lemma 2. Otherwise $\gamma,\zeta,C',y$ and the other $c_j$ agree. Subtraction then gives an opening of $`C'_i`$, whose view has $`\mathrm{ev}_{\zeta}=y_i`$ by Lemma 8(a). If this works for every column, call the seal *clean*. All its tests at $\zeta$ then hold for the polynomials of its views.

*Fixing the views.* We use Lemma 4 twice, once for $\gamma$ and once for $\zeta$. Let $\mathcal{Z}$ be the set of distinct $z_j$, and clear the denominators in the definition of $\mathrm{Qt}$ to get an identity of degree at most $n+\nu$:

```math
\mathrm{Qt}\prod_{x\in\mathcal{Z}}(Y-x)=\sum_j\gamma^j(g_{(j)}-v_j)\prod_{x\in\mathcal{Z}\setminus\{z_j\}}(Y-x).
```

A trial at a prefix redraws its block, runs $\mathsf{P}$, and runs $`\mathsf{X}_u`$ for the valid seals under the prefix. Given the other entries, the first run is itself a trial.

- A trial at $u_0$ shows a key if some clean seal has a false Ev on its views, although the cleared identity holds. The key is the first such seal's content under $u_0$, with the views of the columns below $k$. For a fixed key, take the first $x\in\mathcal{Z}$ with a false Ev and put $Y=x$. This leaves $`\sum_{z_j=x}\gamma^j(g_{(j)}(x)-v_j)=0`$, which at most $\nu$ values of $\gamma$ satisfy.
- A trial at $(u_0,u_1)$ shows a key if some clean seal has a false identity, the cleared one included. The key is the first such seal's content under $(u_0,u_1)$, with all the views. Here $\gamma$ lies outside the block. So a fixed key fixes the first false identity, which holds for at most $2n+\nu$ values of $\zeta$.

The reduction makes the first run and all its $`\mathsf{X}_u`$, and repeats each prefix that shows a key, as in Lemma 4. By Lemma 4(a), an asked prefix costs one run plus the expected cost of the $`\mathsf{X}_u`$ under it. So each of the two kinds costs $(1+k')Q$ runs. Different keys give a win, by different content or by Lemma 8(b). By Lemma 4(b), summed over the asked prefixes, some repeat returns the same key with probability at most $Q(2n+2\nu)/p$.

*Conclusion.* The reduction also compares all hash preimages, name preimages and openings of the first run, including the exact ones. Suppose that the root accepts, extraction succeeds, no search fails, no repeat returns the same key, and nothing wins. Then no prefix shows a key, every search ends in a clean seal, seals at one $u$ have one content, and each name has one view. By Lemma 9, all identities and Ev records hold for these views. By induction on height, every name in a header derives a multiset, and hence so does every input. Now apply Lemma 1(d). A rerun needs only a valid seal, which anyone can check, so $\kappa$ is paid in the first run alone.

(b) Keep the table of $H$ fixed in reruns. The first run has a collision with probability at most $Q_H^2/2^{\lambda+1}$, and we exclude this. Any other collision is between a seal of the first run and a seal of a partner or a final trial, at a common prefix. The two runs share their queries up to the first one in the block. Parse the content from those queries, from the top, so that at most $\mathsf{s}$ digests appear.

A seal whose preimages differ from this parse, or extend it, needs a *hit*: a later fresh query that is answered by one of these digests. So one of the two runs has a hit, and a run has one with probability at most $\mathsf{s}Q_H/2^{\lambda}$. For each of $Q$ asked prefixes, we count this three times for the first run (once per kind), $k'$ times for partners (Lemma 3, with $\mathcal{S}'$ the successes that have a hit), and twice for final trials (Lemma 4(a)). ∎

Three steps of (a) are proved in Lean. Subtraction yields an opening through both levels, with the claimed value (`subtract_tower`). For a fixed key, few values of $\gamma$ hide a false Ev (`pole`), and few values of $\zeta$ hide a false identity (`false_identity`). The protocol, the rewinding and part (b) are left to the written proof.

Part (a) treats $H$ as a concrete function. Part (b) gives a much better bound on collisions, but it has the outer proofs prove calls to a random oracle, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments cannot do that in general. So (b) and the corollary below are results about seals checked outside the circuit. Under a succinct outer proof they are heuristics.

**Imported sets need no rewinding.** If the reduction knows every set in a seal, it can compute the honest $z$ and subtract it from the prover's. The following variant arranges that, for seals that only relate and evaluate lists on the ledger.

- A name is $`H(\mathrm{id},\mathsf{e},\mathsf{w}_j)`$, where $\mathsf{e}$ is the Merkle root of the list, recomputed when the import is checked.
- In every seal under $A$, $\mathrm{Ver}$ checks that each column's name is an import listed in that seal, or the fixed name of $s=0$. So there is no Part and no $\mathrm{Qt}$. The root decides records only on imported names, from their lists.
- A sumcheck takes the place of $\mathrm{Qt}$. After $u_0$ comes $\zeta$. The sealer hashes the values at $\zeta$ and gets $\gamma$. In this variant $\nu$ bounds the number of all evaluation claims, the Ev records together with the values at $\zeta$. It runs 13 rounds of degree 2 on their combination by powers of $\gamma$, ending at $(r_0,r)$. Then $\sum_j\mathrm{eq}(r,j)\sigma_j$ replaces $`\mathrm{ev}_{\zeta}(\sigma)`$, and the final check uses the values $`(1-r_0)y_{i,0}+r_0y_{i,1}`$.
- Each challenge is $G$ of all the digests so far, and the root checks that the $c_i$ pass the filter of Lemma 8(c).

Let $B_0$ and $`B'_0`$ be $\eta\sqrt{k}$ times the largest norms of a canonical $s$ and of $\mathrm{nib}(C)$. By Lemma 8(c), they bound the honest $z$ and $t$ whenever the filter passes.

**Corollary 10 (imported sets, in one run).** In this variant, make the extraction assumption and let $H$ be a random oracle of $\lambda$ bits. Let there be $Q$ queries in all, counting the calls in extracted witnesses and those of the root, each with at most $\mathsf{f}$ fields that hold digests. Then the event of Theorem 2(a) has probability at most

```math
N\kappa+Q\left(\frac{2^{-\mathsf{g}}}{|\mathcal{C}|}+\frac{2n+\nu+26}{p}\right)+\frac{(\mathsf{f}+1)Q^2}{2^{\lambda}},
```

plus the probability that one run gives a name collision, or solves Module-SIS for $A$ at norm $B+B_0$ or for $A'$ at norm $`B'+B'_0`$.

*Proof.* Exclude the event that a fresh answer of $H$ equals an earlier answer or a digest in an earlier query, which accounts for the third term. Then in a valid seal, every preimage below one of its digests, down to the lists $S_i$, was asked before the query to $G$ that contains that digest. So the earlier queries fix a bad set of answers for each query to $G$.

For $\zeta$, these are the zeros of a false identity on the $`g_{S_i}`$, with mass $2n/p$. For $\gamma$, they are the zeros of the combined errors of the claims, with mass $\nu/p$. In each round, they are the points where a wrong polynomial meets the right one, with mass $2/p$. Last, let $\delta\ne 0$ be $y$ minus the true values. The bad folding challenges have $\sum\mathrm{rd}(c_i)\delta_i=0$. If $\delta_i\ne 0$, then by Lemma 8(a) the other challenges leave at most one bad $c_i$, so the mass is $2^{-\mathsf{g}}/|\mathcal{C}|$.

Barring a name collision, the $`C'_i`$ are honest. Let $z^0,t^0$ be the honest combinations. If $t\ne t^0$, or if $t=t^0$ and $z\ne z^0$, the difference is a kernel vector of the stated norm. Otherwise $\sum\mathrm{rd}(c_i)\delta_i=0$. So a false record in a valid seal puts some challenge in its bad set. ∎

Lean counts the bad folding challenges (`diff_unit_count`).

**Reusing names (sketch).** Theorem 2 extends to graphs that start from names which earlier roots accepted. The ledger keeps these names in a Merkle tree, and a step may add a name to its set by showing a path to it. The machine $\mathsf{P}$ runs all the roots in order, and a path to any other name is a collision. For this the tree's digest must be a carried item that the root checks, and its leaves must be tagged. Only roots with the same $\mathrm{id}$ may append leaves, since one with another circuit or challenge set could publish any name.

**Passing the norm tests, and hiding.** We size $B$ and $B'$ for $\mathsf{M}$ columns of random digits, whose standard deviations are 96 and 4.61, and allow 15% of slack:

```math
B^2=1.15^2\cdot 96^2\cdot 82\cdot\mathsf{M}\cdot 64m.
```

The formula for $B'$ has 4.61 in place of 96, and the number of coefficients of $t$ in place of $64m$. But a stranger may hand the sealer sets whose digits are all large. And a sealer that retries on failed norms leaks, since an observer can rule out any guess at the sets for which the published challenges would have failed. (There is no mask here, as there is in ML-DSA, to make the retries independent of the secret.) Both problems have an answer for small seals.

**Proposition 11 (completeness and hiding for small seals).**

(a) If at most $\mathsf{M}/6$ columns are nonzero, and these are any canonical vectors, then both norm tests pass with probability at least 0.24.

(b) Let a graph start from the ledger's names, reached by hidden paths, and end in one discharge of one fresh seal with a fixed $k$ and no cut. The statement is what the root reads of the graph: the header's names, and the carried items that the seal lists, such as digests of the ledger's tree. Let the discharge be proved in zero knowledge, with $u_0,u_1,u_2$ and the challenges public. Let $B_0\le B$ and $`B'_0\le B'`$, and let the sealer retry only on the work bits and the filter, with at most $J$ tries in all. Let $H(x,\mathrm{salt})$ be a pseudorandom string of $\lambda$ bits for every $x$. Then the release can be simulated efficiently from its statement, up to the zero-knowledge advantage, plus $J+2$ times the advantage against pseudorandomness, plus $\nu/p+Q/2^{\lambda}$.

*Proof.* (a) The signs in the challenges are independent and $\Vert X^jx\Vert=\Vert x\Vert$, so $\mathbb{E}\Vert z\Vert^2=82\sum\Vert s_i\Vert^2$, and likewise for $t$. By Markov's inequality, a test fails with probability at most $`166^2/(6\cdot 1.15^2\cdot 96^2)+8^2/(6\cdot 1.15^2\cdot 4.61^2)<0.757`$.

(b) By Lemma 8(c) the norm tests hold, so the seal passes unless $\zeta$ is some $z_j$. Simulate the proof. The salts are then used nowhere else, so we can replace each digest by a uniform string. What remains draws uniform $u_0$ and $u_1$, and then uniform $u_2$ until $G$ passes the two public tests, and it uses no witness. For a uniform $u_1$, the entry $\zeta$ is fresh except with probability $Q/2^{\lambda}$. ∎

The hiding does not cover the header's names, each of which can be tested against a guess at its set. Nor does it extend to a longer history. The receipts of all earlier seals reach the root, so two releases that descend from one seal show the same $u_0$, and a pending verifier record shows that there has been a discharge.

## E. Testing the norm only at the end

We might want the best of both constructions: an accumulator that absorbs commitments one at a time, and whose norm is tested only once, by the decider. Each commitment would be *admitted* once, by an argument that it has a short opening, and could then be *used* cheaply any number of times. The argument for admission ends in a linear claim, which is folded into the same accumulator. We call this design a *lazy sink*.

Its security argument is circular. The final norm test is supposed to enforce the claims because the inputs are short, and the inputs are supposed to be short because of the claims. A forger can exploit the circle with linear algebra alone.

Modulo $q$, every residue is a small fraction whose denominator is a power of 2. Modulo 13, for example, $6\equiv 5/16$. So the forger takes any long kernel vector $v$ of $A$, and regards it as a short vector of fractions. Adding a multiple of $v$ to an opening supports a false claim and leaves the commitment unchanged. The accumulator is then still short, and its only fault is that it is not integral.

Later folds can cure that. Suppose that an entry has fractional part $5/16$, and that challenges are odd. The forger folds a vector with $1/16$ in that entry. Whatever the challenge, the numerator becomes even, so the denominator falls to 8 or less. It goes on with $1/8$, $1/4$ and $1/2$ as needed. We call these vectors *tools*. They are the fractional parts of multiples of $v$, so one tool serves all entries at once. Each tool's commitment is admitted by another lie, and all the lies are multiples of the same $v$, so one pass through the tools clears them together.

**The class.** Let $R=\mathbb{Z}[X]/(X^d+1)$, with $d$ a power of 2. Here 2 is a unit times $\pi^d$, where $\pi=1-X$, so the forger clears its denominators by powers of $\pi$. We write $`\mathrm{ord}\,a`$ for the number of times that $\pi$ divides $a$. Let $q$ be an odd prime, $D=2^l\ge\max(q,d)$ and $A\in R_q^{\mathsf{k}\times m}$, and let $K$ have degree $e$ over $`\mathbb{F}_q`$.

A state of the sink has a public part, which defines a predicate $\mathrm{Val}$ on accumulators $Z\in R_q^m$. The decider accepts an integral $Z$ with $\mathrm{Val}(Z\bmod q)$ and $\Vert Z\Vert\le B$. A *fold* takes a commitment $u$ and a statement, runs some checks, and draws a challenge $c\in R$ with $\Vert c\Vert_1\le T$ and $\Vert c\Vert^2\le w$. The challenge comes from one oracle query, which the prover may retry for a fresh $c$. A use folds an admitted commitment. An admission of $u'$ folds either $u'$ or an admitted commitment of the prover's choice. We make four hypotheses.

- **H1.** For every fold and every $Z$ with $\mathrm{Val}$, an efficient strategy first arrives at an $`\mathbb{F}_q`$-linear map $\phi:R_q^m\to K$ and a value $\theta\in K$. Then, for every $x\in R_q^m$ with $Ax=u$ and $\phi(x)=\theta$, it passes all checks, and $\mathrm{Val}(Z+cx)$ holds in the new state for every $c$.
- **H2.** Some $v$ with $Av=0$, supported on $\mathsf{k}+1$ entries, makes $t\mapsto\phi(tv)$ onto $K$, for each $\phi$ met in admissions and in the false claim.
- **H3.** The statement of a use is $(\phi,\theta)$, and the prover may choose $\theta$.
- **H4.** For some $h\mid d$ with $`h<d`$, and all $a\in R$ with $`\mathrm{ord}\,a=0`$, we have $\Pr[\mathrm{ord}(a+c)=h]\ge\mu$.

H1 says that a fold's checks come down to one linear claim. This holds when an admission shows that $u'=APx$, for a public rearrangement $P$ of an admitted vector, by one batched claim. It holds even when an admission range-checks $u'$ by a sumcheck, since the forger can run the sumcheck on the zero table and end with $\theta=0$. In H2, linear algebra supplies the kernel vector, and only the surjectivity is assumed. H4 lets the forger gain $h$ factors of $\pi$ in one fold, by retrying.

**Theorem 3 (forging a lazy sink).** Assume H1 to H4, and put

```math
L=\frac{ld}{h},\qquad J=3L+\frac{d}{h}(1+\log_2d)+2,\qquad\eta=\left(\frac{1}{2}+\frac{e}{4}\right)\sqrt{(\mathsf{k}+1)d}.
```

Let a prover hold an integral $Z_0$ with $\mathrm{Val}$, and an integral $x_0$ for which $u_0=Ax_0$ is admitted. For any claim $(\phi,\theta)$ on $u_0$, it can pass at most $J$ folds, among them a use with that claim, and end with an integral $Z$ that satisfies $\mathrm{Val}$ and

```math
\Vert Z\Vert\le\Vert Z_0\Vert+JT(\Vert x_0\Vert+\eta).
```

If the distribution of $c$ is invariant under sign changes of single coefficients, then also $\mathbb{E}\Vert Z\Vert^2\le\Vert Z_0\Vert^2+Jw(\Vert x_0\Vert+\eta)^2$. The folds that it retries take at most $(2L+1)/\mu$ expected queries, and the commitments that it admits depend only on $A$ and $v$. If every $c$ has an odd sum of coefficients, it needs neither retries nor H4: at most $d(l+\log_2d)$ admissions, the claim and $2ld$ uses suffice, and their number replaces $J$.

So the false claim is accepted if $B$ covers the first bound, and with probability at least $1/2$ if $B^2$ is twice the second. An honest run that uses $x_0$ in $J$ folds has the same second bound without $\eta$, and $\eta$ is small because $v$ has so few nonzero entries.

*Proof.* Work in $R[1/2]$, which reduces modulo $q$. For $a$ over $R_q$, let $a'$ be the centered lift of $Da$, so that $a'/D\equiv a$ and $`\Vert a'/D\Vert_{\infty}\le 1/2`$. The prover keeps $Z\in R^m+\chi v'/D^2$ with $\mathrm{Val}$, for some $\chi\in R$. Folding a vector $x\in R^m+\chi_1v'/D^2$ replaces $\chi$ by $\chi+c\chi_1$. The aim is to reach $`\mathrm{ord}\,\chi\ge 2ld`$, for then $D^2$ divides $\chi$ and $Z$ is integral.

*The tools.* For $`j=\mathsf{a}d+\mathsf{b}<2ld`$ with $`0\le\mathsf{b}<d`$, let $w_j$ be $2^{\mathsf{a}}$ times the 0–1 lift of $\pi^{\mathsf{b}}\bmod 2$. Then $`\mathrm{ord}\,w_j=j`$ and $`\Vert w_jv'/D^2\Vert_{\infty}\le d2^{\mathsf{a}}/2D`$. If $d2^{\mathsf{a}}\le D$, put $T_j=w_jv'/D^2$. This is in the kernel modulo $q$, so tool $j$ is $x_0+T_j$, which opens $u_0$. Otherwise let $T_j$ be $w_jv'/D^2$ minus its rounding. Then tool $j$ is $T_j$, and $`u_{(j)}=AT_j`$ must be admitted. Either way $`\Vert T_j\Vert_{\infty}\le 1/2`$, on the support of $v$. The second case covers $l+\log_2d-1$ values of $\mathsf{a}$, and so at most $L+(d/h)\log_2d$ of the $j$ that are multiples of $h$.

*The lies.* To admit such a $`u_{(j)}`$, or to make the false claim, let $`x\in\{x_0,T_j\}`$ open the folded commitment. By H2 the values $\phi(X^iv)$ span $K$, so some $t$ with at most $e$ nonzero coefficients has $\phi(x+tv)=\theta$. Fold $x+t'v'/D^2$. The added term has coefficients of size at most $e/4$.

*The ladder.* From now on the prover only uses tools, and claims their true values, as H3 allows. If $`\mathrm{ord}\,\chi>0`$, it uses tool 0 and retries until $`\mathrm{ord}\,c=0`$, which has probability at least $\mu$ by H4 with $a=1$. Then for $j=0,h,\ldots,2ld-h$, given $`\mathrm{ord}\,\chi=j`$, it picks $a\in R$ with $a\equiv\chi/w_j$ modulo $\pi^{h+1}$. It uses tool $j$ and retries until $\mathrm{ord}(a+c)=h$, so that $\mathrm{ord}(\chi+cw_j)=j+h$. After these $2L$ uses, $Z$ is integral.

*The norm.* Each fold added some $cx$ with $\Vert x\Vert\le\Vert x_0\Vert+\eta$, which gives the first bound. The vector $x$ was fixed before $c$, and retries read $c$ only modulo $\pi^{h+1}$, which divides 2. So under the symmetry, the signs in the accepted $c$ are still uniform and independent. Cross terms vanish, and $\mathbb{E}\Vert Z+cx\Vert^2\le\Vert Z\Vert^2+w\Vert x\Vert^2$.

If every $c$ has an odd sum, admit the tools for all $j$, and always use $`j=\mathrm{ord}\,\chi`$. Both $\chi/w_j$ and $c$ are 1 modulo $\pi$, so $`\mathrm{ord}\,\chi`$ grows. ∎

Lean proves the deterministic core for one fixed linear check. Folds keep the invariant (`held_fold`, `held_lie`). The ladder's choice of $a$ has $`\mathrm{ord}\,a=0`$ at each use, and every accepted challenge raises $`\mathrm{ord}\,\chi`$ by $h$ (`ladder`). Once $D^2$ divides $\chi$, the accumulator is integral and within the first bound, given short tools (`sink_finish`). It also proves the climb without retries (`noretry`), and that $\pi$ has the properties used (`ring_instance`). The tools, the probabilities and the second bound are on paper.

The challenges of Section D.1 have 30 odd coefficients, so they are all divisible by $\pi$ and fail H4. This does not save the sink, because the theorem also holds under a shifted hypothesis.

- **H4′.** Every $c$ lies in $(\pi)^s$, where $h\mid d$ and $`s+h<d`$, and $\Pr[\mathrm{ord}(a\pi^s+c)=s+h]\ge\mu$ whenever $`\mathrm{ord}\,a=0`$.

Indeed, $\chi$ is a sum of multiples of challenges, so $`\mathrm{ord}\,\chi\ge s`$. The first use makes it $s$, and tool $j$, with $a\pi^s\equiv\chi/w_j$, takes it from $j+s$ to $j+s+h$. For those challenges $s=1$, and [we compute](../../code/recursion/accumulator-only-ranging/sizes.py) $\mu\approx 2^{-h-1}$ at $h=4$ and 8, and $\mu=\binom{30}{14}/\binom{64}{30}=2^{-33.4}$ at $h=32$, by counting the supports of the odd coefficients. With a 40-bit modulus, the forgery takes about a thousand folds and 330,000 queries at $h=8$, or 256 folds and about $2^{41}$ queries at $h=32$.

The forger never holds a short *integral* kernel vector, so none of this bears on Module-SIS. Nor does the proof apply if the accumulator is made exact between challenges, as in Section C, or if all folding challenges come from one query, as in Section D. LatticeFold, LatticeFold+, Neo, Cyclo and PikkuFold test that every fresh input is short in the step that folds it, so they have no uses in the sense of H3 and lie outside the class. So does a sink that holds only imported names and admits nothing.

We leave open whether a lazy sink is sound when it allows fewer folds than this forgery takes at the largest usable $h$, and whether the forgery extends to the ring of Section C, to claims with values in the ring, or to accumulators with several rows.

## F. Carrying a false claim through linear folds

Our second attempt is a fold with only linear checks. It is simpler than that of Section C, since it keeps one fixed linear claim and sends its commitments in the clear. We still cut each accumulator into digits and commit to them afresh, so that honest accumulators stay short. We check that the digits recompose, but not that they are in range. Only the decider tests a norm.

Again a forger supports a false claim at a leaf by adding a long kernel vector. It then cuts this excess into digits along with everything else. If $z=x+8x'$, for instance, it can put about an eighth of the excess into $x'$. The folding challenges enlarge it again, but it loses ground overall. An honest accumulator draws its variance from both children, whereas the excess comes from only one. So relative to the honest variance, the squared size of the excess at least halves at every level, on average. Eventually only rounding errors are left, in a few entries, and they fit within the decider's slack. The excess leaves the kernel when it is cut up and committed afresh, so this forger too finds no short kernel vector.

**The model.** Let $R$ have rank $d$ over $\mathbb{Z}$. Here a witness is a matrix $Z\in R^{t\times N}$, whose *rows* are the committed vectors and whose *columns* we read in $\mathbb{Z}^{td}$. Its instance is $(ZA^{\top},Za)$ modulo $q$, for $A\in R_q^{\mathsf{k}\times N}$ and a fixed claim vector $a$.

A step takes two witnesses $Z_1,Z_2$. In each round $r=1,\ldots,\mathsf{r}$, the prover sends the instance of some fresh rows $X_r$, and receives challenges that are independent of all messages. Write $\omega$ for all the challenges. They determine matrices over $R$ for the checks $`M_{\omega}(Z_1,Z_2,X)=0`$ and for the output $P_1Z_1+P_2Z_2+P_XX$, and the verifier applies both to the instances. At height $s$, the decider tests the instance and $\Vert Z\Vert\le\beta_s$.

The honest prover works column by column. It computes a column $x_r$ of $X_r$ from the matching columns $z_1,z_2$, the earlier challenges and its own randomness, and the checks vanish modulo $q$ on every honest triple $(z_1,z_2,x)$. Consider an honest column at height $j$ of a full binary tree with independent leaves and challenges. Let $`\mathcal{D}_j`$ be its distribution, which has finite support, and $\Sigma_j$ its covariance. Let $\Lambda^j$ be the lattice spanned by differences of its possible values. We measure the honest spread by $B_j^2=N\operatorname{tr}\Sigma_j$.

**How the forger cuts its excess.** Cutting into digits is not linear, so the forger applies the best linear approximation to it, and then rounds to a lattice on which the checks vanish.

Fix $j$ and $\omega$. Let $\Lambda_r$ be the lattice spanned by differences of honest prefixes $(z_1,z_2,x_1,\ldots,x_r)$. It depends only on the challenges before round $r$, it projects onto $`\Lambda_{r-1}`$, and $\Lambda_0=\Lambda^j\oplus\Lambda^j$. The linear approximation is given by the regression matrices $`L_{r,i}`$, with $`\operatorname{Cov}(x_r,z_i)=L_{r,i}\Sigma_j`$. For an excess $\delta\in\Lambda^j$ on side $i$, the *target* $\tau_r$ has $\delta$ on that side, 0 on the other, and then $`L_{1,i}\delta,\ldots,L_{r,i}\delta`$.

To round it one message at a time, fix a $\mathbb{Z}$-linear section $`S_r:\Lambda_{r-1}\to\Lambda_r`$ of the projection, and a basis of the projection's kernel. Let $\mathrm{rnd}$ round each coordinate in that basis up or down, without bias. Put

```math
\lambda_0=\tau_0,\qquad\lambda_r=S_r\lambda_{r-1}+\mathrm{rnd}(\tau_r-S_r\tau_{r-1}).
```

With $P=(P_1,P_2,P_X)$, the *rounding error* in the output is $`\epsilon=P(\lambda_{\mathsf{r}}-\tau_{\mathsf{r}})`$. In the theorem, $e$ measures this error, $\alpha$ the first excess and $\theta$ the decider's slack, each relative to the honest spread.

**Theorem 4 (carrying a false claim).** Assume the following.

- For all $j$ and $\delta$, $`\mathbb{E}[\epsilon\epsilon^{\top}\mid\delta]\preceq e^2\Sigma_{j+1}`$.
- The matrix $\Delta_0$ is random, symmetric in sign and independent of all else, with $\Delta_0A^{\top}=0$ and $\Delta_0a\ne 0$. It has at most $\mathsf{k}+1$ nonzero columns $\delta\in\Lambda^0$, and $\mathbb{E}\sum\delta\delta^{\top}\preceq\alpha^2\Sigma_0$.
- An honest *carrier* $W_j$, folded at each height on a random side with an honest sibling, always ends with $\Vert W_s\Vert^2\le\beta_s^2-\theta^2B_s^2$.

If $2^{-s}\alpha^2+2(\mathsf{k}+1)e^2\le\theta^2N/2$, then a non-uniform prover has the leaf instance $(W_0A^{\top},W_0a+\Delta_0a)$ accepted at height $s$ with probability at least $1/4$. Its claim is false for the short opening $W_0$. If each sibling is made by folding the previous one with itself, the prover takes at most $2s$ steps in all.

*Proof.* First we check that the rounding is well defined. The range of $\Sigma_j$ is the real span of $\Lambda^j$, so $\delta=\Sigma_jy$ for some $y$. As $z_1,z_2$ are independent, $\tau_r$ is the expectation of the centered prefix times $\langle z_i-\mathbb{E}z_i,y\rangle$. So $\tau_r$ lies in the real span of $\Lambda_r$, and $`\tau_r-S_r\tau_{r-1}`$ in that of the kernel. Hence $\lambda_r\in\Lambda_r$ extends $`\lambda_{r-1}`$, and $\mathbb{E}[\lambda_r\mid\delta,\omega]=\tau_r$.

The prover holds $W_j+\Delta_j$. For each nonzero column $\delta$ of $\Delta_j$, it adds the last block of $\lambda_r$ to the honest $x_r$, and it sends the true instances of these integral rows. The checks pass because they vanish on honest triples, and so on $`\Lambda_{\mathsf{r}}`$. (A sibling folded with itself still has columns in the honest support.) The new excess is

```math
\delta'=P\lambda_{\mathsf{r}}=G_i\delta+\epsilon\in\Lambda^{j+1},\qquad G_i=P_i+P_XL_i,
```

where $L_i$ stacks the $`L_{r,i}`$. Given $\omega$, the residual of the regression is uncorrelated with $z_1,z_2$. So $`\Sigma_{j+1}\succeq\mathsf{T}_1(\Sigma_j)+\mathsf{T}_2(\Sigma_j)`$, for the monotone maps $`\mathsf{T}_i(S)=\mathbb{E}\,G_iSG_i^{\top}`$. The excess passes through only one of these maps, chosen uniformly, and $\epsilon$ has conditional mean 0. Thus $\mathbb{E}\sum\delta\delta^{\top}\preceq\alpha_j^2\Sigma_j$ holds with

```math
\alpha_{j+1}^2=\alpha_j^2/2+(\mathsf{k}+1)e^2.
```

So $\mathbb{E}\Vert\Delta_s\Vert^2\le\theta^2B_s^2/2$, and $\Vert\Delta_s\Vert\le\theta B_s$ with probability at least $1/2$. Rounding respects sign in distribution, so $(W_s,\Delta_s)$ and $(W_s,-\Delta_s)$ are distributed alike. Hence $\langle W_s,\Delta_s\rangle\le 0$ on at least half of that event, and the norm test then passes. ∎

Take one row, with $\Sigma_0=\sigma^2\mathrm{Id}$ and $\Lambda^0=\mathbb{Z}^d$. A centered kernel vector with a random sign has $\alpha^2\le(\mathsf{k}+1)dq^2/(4\sigma^2)$. If $8(\mathsf{k}+1)e^2\le\theta^2N$, then height $\log_2(4\alpha^2/(\theta^2N))$ suffices. A bound of $1.15B_s$ over a carrier of norm $B_s$ gives $\theta=0.57$. At the dimensions of Sections C and D, with $\sigma=80$ and 96, [we then compute](../../code/recursion/accumulator-only-ranging/sizes.py) heights of 61 and 68, for any $e\le 2.6$.

The value of $e$ is a hypothesis, but we expect it to be near 1. With base-8 digits, rounding one carry adds variance at most $(8^2+1)/4\approx 16$, against 10.5 for a pair of uniform digits, one from each child.

Folds that test shortness at each step are outside the model. So are those that reshape the witness, move the claim or commit to their instances. [Our merge with two challenges](two-call-lattice-merge.md) moves the claim, and in place of a range check it tests that a random projection is integral and short, which bounds the fractions that it extracts.

**Without fresh commitments.** If we do not cut into digits at all, the norm must grow. A challenge needs enough entropy to catch a false claim, and that makes it too long to keep the sum short.

**Theorem 5 (norm growth).** Let steps have no fresh rows and no checks.

(a) If $P_iy\equiv 0\bmod q$ has probability above $\varepsilon$ for some $i$ and some fixed $y\not\equiv 0$, then a false claim passes one step with that probability.

(b) Otherwise $B_s^2\ge N2^{s-1}\varrho(1-s\varepsilon)$, where $\varrho=\Pr[z\not\equiv z']$ for independent leaf columns $z,z'$.

(c) Take one row over $\mathbb{Z}[X]/(X^d+1)$. Let the $P_i=c_i$ have coefficients below $q/2$ in size and the same joint distribution at all steps, and let the step be sound for errors on both sides: $c_1e_1+c_2e_2\equiv 0\bmod q$ has probability at most $2^{-128}$ for every $(e_1,e_2)\not\equiv 0$. Then $\bar{w}=\mathbb{E}(\Vert c_1\Vert^2+\Vert c_2\Vert^2)$ is at least 31.6, 23.3, 19.1 or 16.4, for $d=64$, 128, 256 or 512. If $\Sigma_0=\sigma^2\mathrm{Id}$, then $B_s^2\ge\bar{w}^sB_0^2$, so the norm grows by at least 2.49 bits per level at $d=64$, and 2.01 at $d=512$.

*Proof.* (a) Add $y$ to the claim on side $i$. When $P_iy\equiv 0$, the output instance is the honest one.

(b) Given all challenges, a column at the top is a sum of independent terms $`P_{\mathrm{path}}z`$, one for each leaf. So $`\operatorname{tr}\Sigma_s\ge\sum_{\text{leaves}}\mathbb{E}\Vert P_{\mathrm{path}}(z-z')\Vert^2/2`$. A vector that is nonzero modulo $q$ stays so along the path with probability at least $1-s\varepsilon$, and then has norm at least 1.

(c) For any $`(c_1^{*},c_2^{*})\ne 0`$, errors of $`c_2^{*}`$ and $`-c_1^{*}`$ in the two claims cancel under all $2d$ challenge pairs $`X^i(c_1^{*},c_2^{*})`$. So each such orbit, and the zero pair, has mass at most $2^{-128}$. Multiplying the pair by a uniform $X^i$ keeps its norm, and gives it entropy at least $(1-2^{-128})(128+\log_2 2d)$. By Gibbs' inequality, that entropy is at most $`\lambda\bar{w}+2d\log_2\sum_{j\in\mathbb{Z}}2^{-\lambda j^2}`$ for every $\lambda>0$, and we optimize $\lambda$ numerically.

For a complex embedding $\varphi$, put $`m_{\varphi}=\mathbb{E}(|\varphi(c_1)|^2+|\varphi(c_2)|^2)`$. These have mean $\bar{w}$. Summing over the leaves gives $`\operatorname{tr}\Sigma_s\ge\sigma^2\sum_{\varphi}m_{\varphi}^s`$, which is at least $\sigma^2d\bar{w}^s$ by convexity. ∎

## G. Parameters and costs

### G.1 Lattice sizes

We aim at BKZ block size 638 by the core-SVP estimate, which is that of the SIS problem in ML-DSA-65 and has a heuristic cost of $2^{186}$ ([conventions](../../conventions.md#lattices)). A commitment that binds at norm $\rho$ then needs $60.8(\log_2\rho)^2$ bits. For the seal we take $\mathsf{M}=56$, $k=57$ and $\mathsf{g}=8$, so that $B=2^{21.87}$ and $B'=2^{15.41}$. [A script](../../code/recursion/accumulator-only-ranging/sizes.py) computes the following sizes, and the bounds of Section G.3.

| Matrix | Rank | Bits of modulus | Commitment | Binds at norm | Block size |
| --- | --- | --- | --- | --- | --- |
| The fold's $A$ | 8 | 36 | 46.7 kbit | $2^{27.4}$, hexagonal | 651 |
| The fold's first name stage | 1 | 36 | 5.8 kbit | 648 | 726 |
| Its second name stage | 67 rows | 36 | 2.4 kbit | 76 | 650 |
| The seal's $A$ | 23 | 40 | 58.9 kbit | $2^{30.68}$ | 664 |
| The seal's $A'$ | 18 | 32 | 36.9 kbit | $2^{24.22}$ | 668 |
| The seal's three name stages | 4, 2, 2 | 27, 20, 16 | 6.9, 2.6, 2.0 kbit | 1,440, 83, 51 | 667, 669, 683 |

In the norm $`\Vert\cdot\Vert_{\bullet}`$ a pair of cells has covolume $\sqrt{3}/2$, so lattice reduction finds vectors that are shorter by a factor $(3/4)^{1/4}$. We therefore size the fold's $A$ at the Euclidean norm $(4/3)^{1/4}\beta=2^{27.5}$. At rank 8 its 42 commitments just fit in two pages. The seal's first name stage reads $C'$ in base 16, and every later stage reads bits.

Times in this section are [for one core](../../code/recursion/accumulator-only-ranging/kernel_times.out) of an Intel Xeon Platinum 8488C, and [a second script](../../code/recursion/accumulator-only-ranging/prices.py) multiplies them by the counts below. For work inside a hash-based proof we take 30–65 µs per unit, which is what [our binary-field prover takes](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) for a call on the same processor, in proofs of $2^{12}$ and $2^{15}$ calls at rates 1/4 and 1/16. Ranges of time come from this range unless we say otherwise.

### G.2 The price of the fold

[Our prototype](../../code/recursion/accumulator-only-ranging/README.md) folds 42 columns: ten of the children's digits, six of their pages, three fresh range-checked ones, 17 binary ones, and three slots of two columns each. The pages are then nearly full, so a pending commitment displaces a slot. Its verifier runs natively. It hashes whole instances and enforces the typing rules for union, difference, evaluation and explicit lists. One random linear claim on the binary columns stands for $\Pi$, so a name's chain ends at its first stage, which the verifier hashes itself.

**A step** takes 67 ms without sets, and 72 ms with three named sets. Each time is the sum of its phases' fastest runs. One more range-checked column adds 2.9 ms, and one more binary column 1.2 ms. An instance with its witness takes [0.8 MB](../../code/recursion/accumulator-only-ranging/kernel_times.out), of which the accumulator is 415 kB and the pages 245 and 122, plus 0.3 MB for each live set. The decider takes 12 ms, plus 2.6 ms for each pending commitment.

The timings above use a floating-point FFT with a single limb. That FFT is exact on random columns, though not on every valid one. Deciders and canonical names require two limbs, and with two limbs the result is exact on columns of small digits, into which the decider first cuts the accumulator, as [a bound on the rounding error](../../code/shared/ring-fold/README.md#rounding-in-the-commitment) shows. The second limb lengthens a step by 13 ms and raises the decider to 20 ms, plus 5.2 ms per pending commitment.

The binary columns have room for 403 units. A circuit that recomputes a child's challenges can shorten its page commitments by the chain of a name. The challenges then bind those commitments only under the SIS problems of the chain's stages, a step that Theorem 1 does not cover. We then count about 175 hash calls for each child, before the messages of $\Pi$, so two children and three names about fill that room. At the rate above, $\Pi$ adds 12–26 ms to a step. That rate includes a commitment, which the fold has already paid for.

These counts, and the prices below, leave out the products in $K$, $E$ and $F$ by which a circuit would check a child's sumchecks, identities and public factors. The first sumcheck of Section C.3 has no term for such products. For its form of the step, [the companion page](../sets/inherited-multiset-names.md#e1-inherited-names) allows 12 to 17 units per operation on three names for the public factors and deferred terms in $K$.

Retries are rare. In [the stored runs](../../code/recursion/accumulator-only-ranging/fold/tamper.out), with 36 random folds for each variant, none needed one, and the largest cell was 430 against a bound of 511. Thirty folds on sets with extreme digits took 32 tries. To keep the cells small, the prototype reduces each pair of base-13 digits $`(a_j,a_{j+81})`$ of a set to the hexagonal cell of $13\mathbb{Z}[X^{81}]$.

**A named set** adds 31 units to a step that runs anyway, in three parts.

- The name's chain takes 57,816 range-checked cells. These are 18 base-4 digits for each coefficient of 16 ring elements and one quotient, and then $5{,}832+2{,}412$ bits. They hold 107 kbit.
- The pages take the commitments and evaluations of two more columns, which are $2(8+4)$ ring elements, or 140 kbit.
- There are 13 hash calls: six for the name, five for its share of the instance, the statement and the messages, and two for its folding challenges.

The slot's two columns add a measured 1.6 ms. With the cells and calls at the rates above, that comes to an estimated 3.2–3.6 ms. A step holds at most three sets, and if they need a step of their own they cost 28–33 ms each.

Cutting a new set into digits, committing to it and computing both stages of its name takes 5.5 ms with two limbs, or 3.2 ms with one. A stranger must redo this exactly before trusting the set, for 8.7–9.2 ms in all, summed before rounding. Multiplying out the list first takes 9 ms more. These totals leave out the import log, whose names every later stranger must also recompute unless it already knows them.

In units, each new set or hint is a commitment to $8192\cdot 8\cdot 36$ bits, or 169 units. So a union of three names costs 261 units, or 87 per name. A partition has seven polynomials, and needs more than three slots and two pages of commitments.

### G.3 What the seal's bounds give

**Soundness.** We count bits to where a term of Theorem 2 reaches 1, with $\mathsf{T}=Q$, and leave $\kappa$ to the outer proof system. The reduction makes $2.67Q$ runs, so its time is $2.67Q^2$, and it guarantees about half the bits of each assumption.

The five lattice problems ($A$, $A'$ and the three name stages) give about 90 bits by Lemma 5, if time $t$ solves each with probability at most $t/2^{186}$. A concrete hash at the birthday bound gives 62–63 bits with 256-bit digests, and 94–95 with 384-bit ones, the lower figures allowing for expected time. For seals checked outside the circuit, Theorem 2(b) raises the hash's term to 122 bits, with 256-bit digests, if $\mathrm{Ver}$ accepts at most $\mathsf{s}=500$ of them in a seal. If it accepts $2^{16}$ Ev records, with up to three digests each, the figure is 118 bits. Our prices use 256-bit digests.

**Completeness.** With 57 columns of random digits, the norm bounds leave 13–14% of slack, and [twenty trial seals](../../code/recursion/accumulator-only-ranging/seal/seal.out) all passed. For maliciously chosen sets, Proposition 11(a) covers only nine nonzero columns. For these, the cells that a circuit would impose (Section G.4) add little to the chance of failure. The 13-bit cells of $t$ cannot overflow, since $`9\cdot 56\cdot 8<2^{12}`$. Given the positions in the challenges, a cell of $z$ is a sum of independently signed terms whose squares add to at most $82\cdot 9\cdot 166^2$. So by Hoeffding's inequality, one of its $2^{18}$ cells of 17 bits overflows with probability below $2^{-133}$.

**Hiding.** Set the filter so that half of all challenges pass. By sampling, $B_0/B$ and $`B'_0/B'`$ are then about 0.95 at $k=3$, 1.2 at $k=4$, 2.2 at $k=8$ and 13 at $k=57$. So Proposition 11(b) covers three columns, which is two names and $\mathrm{Qt}$, one short of a union. Covering eight would need commitments of 61.5 and 39 kbit. A circuit's cells force no further retry on up to seven columns, since $`7\cdot 56\cdot 166<2^{16}`$. At eight, an overflow of $z$ adds less than $2^{-151}$ to the bound.

**Imported sets.** Soundness without rewinding also allows smaller commitments. Theorem 2 needs binding at $8T=448$ times $B$ and $B'$. With the same filter and 57 columns, Corollary 10 needs it only at 14 times, so about 40 and 22 kbit would replace the 58.9 and 36.9 of Section G.1.

### G.4 The price of a seal

The discharge is a design on paper, and its prices are estimates. We take an outer proof over $\mathrm{GF}(2^{192})$, the challenge field of [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). It tests the equations of $\mathrm{Ver}$ modulo $P=2^{152}-17$ under rule K1, by a sumcheck that ends in integer sums of committed digits. It proves those sums by moving them into the exponent of a fixed element of $\mathrm{GF}(2^{192})$, where they become product trees over the committed bits. The method is that of BitZ, by [Bloemen et al.](https://eprint.iacr.org/2026/2141), who were inspired by [Binius64](https://www.binius.xyz/blueprint/). An exponent counts only modulo the order of that element. The true sums are below $2^{188}$, so the order must be larger, and the verifier refuses a sent sum of $2^{188}$ or more. Two programs give the rates. [One](../../code/recursion/accumulator-only-ranging/seal/seal.c) does the sealer's work outside the circuit, and [the other](../../code/sets/inherited-multiset-names/discharge) proves the opening, in the prime field and in the trees.

**Bits.** A seal commits to the following, whatever its number of columns.

- The combination $z$ has $2^{18}$ cells of 17 bits, and $t$ has 14,720 cells of 13 bits.
- The quotients by $q$ and $q'$ take 83 kbit.
- The value $`\mathrm{ev}_{\zeta}(\mathrm{rd}(z))`$ is computed in two levels of 64 terms. A product modulo $p$ has 32 digits of 9 bits and, under K1, 32 cells of $\mathsf{H}$ of 13 bits, so 704 bits. The powers of $\zeta$ take 128 products, and the 65 sums take 64 digits and 64 cells of 28 bits each, for 244 kbit in all.

Each column adds $`C'_i`$, the three stages of its name with their quotients, $y_i$, $c_i$ and two and a half products for the identities, for 59 kbit. A full seal thus commits to 8.35 Mbit, or 596 units.

**Hash calls.** Let half of a seal's names be imports, and half the outputs of unions. A name takes five calls. A union's node takes three calls when a step logs it, and three more when the seal lists it. An import's node takes two calls on each occasion, and two more in the new bag. With 94 calls for $u_2$, 23 for the challenges and 14 for the rest, a full seal takes 752.

**The verifier record.** We count what the kernel's verifier does, at one unit for a hash call, 192 bits for a product in the binary field and 152 for one modulo $P$. The weights of the rows need a product tree of their own, which we count like the first. This gives 1,215 units for four full seals, and 844 for one.

**Time.** With four full seals, a name takes 0.52 ms of the sealer's own work and 0.16 ms in the prime field. The trees take about 6 ns per bit. That is 0.96 ms per name for the bits counted, and 1.86 ms as the kernel lays them out, in whole nibbles and padded to a power of two. The low times below use the first figure and the low rate per unit, and the high times use the second and the high rate.

| Per name, with four full seals to a discharge unless stated | Units | Time |
| --- | --- | --- |
| Discharge inside another step | 30 | 2.5–4.5 ms |
| Inside another step, with seals of 28 names | 41 | 3.6–5.4 ms |
| Inside another step, with one full seal | 39 | 3.0–5.2 ms |
| Discharge as its own step | 36 | 2.7–4.9 ms |
| As its own step, with one full seal | 65 | 3.8–6.9 ms |

The first three rows need a larger step of the outer proof, and a parent that accepts children of mixed shapes. The last two add the 1,466 calls that verify one more [wallet proof](../short-proofs/blake3-leaf-proof.md), which is low for a proof of this size. Creating a name takes another 2.7 ms, of which 1.6 ms is a pass over the 30 MB of $A$. That pass took twice as long in one of five runs.

The seals of the table list no Ev record. One adds about six units, or 0.2–0.4 ms, since its node takes three calls when logged and three when listed. It takes another 0.7 ms for its term of $\mathrm{Qt}$, and a seal that has any must also create the name of $\mathrm{Qt}$. If a history branches and does not merge again, each branch that seals a name pays the table's price for it.

The table has the root recompute every import from its list. Clearing an import earlier, by a path to a ledger's leaf, costs one call for each level of the tree. Proving a List record in the circuit would cost about 4,500 units, to hash the list and multiply it out at $\zeta$. In any case the root reads a 128-byte receipt for every seal in the history.

Until it is sealed, a set travels as 295 kB, with 12 kB for $C$ and $C'$, and each stranger who receives it must check it against its name. The receiver checks that the cells of $s$ lie in $[-166,166]$, and that $C$ and $C'$ are reduced, since their digits are read as well as their residues. It applies a secret random functional to each side of $C=As$ and of $C'=A'\mathrm{nib}(C)$, pulled back through the matrix in advance, and recomputes the stages of the name. For prime $q$ and $q'$, a false value passes with probability $1/q$ or $1/q'$ for each try, which is $2^{-32}$ for $C'$. An error that has passed once passes again until the functional is redrawn. A miss does not touch Theorem 2, but leaves the receiver with a name that it cannot open.

The check takes 0.2 ms. It adds 1.2 ms per name in a tree of merges six deep, and 5.5 ms if a set changes hands 28 times. The totals are 3.7–5.6 ms and 8.0–10.0 ms for full seals, and 4.8–6.6 ms and 9.1–10.9 ms for seals of 28 names.

These totals leave out the rest of deciding a received bag (Section D.2). Each receiver must also check the unsealed records and the receipts, run the verifier records, and make a pass over $A$ for the table claims. And imports stay in the bag even after the sets are dropped. A receiver that does not already know their honest names must recompute each from its list, for at least the cost of creating a name.

### G.5 Other routes

Tachyon opens a set inside its step, uses the Pedersen commitment itself as the name, and hides it with a mask. In our fold, a union in every step adds about 260 units to each. With hashes alone, by [carrying set polynomials in an accumulator's leaves](../sets/row-carry-set-polynomials.md), it adds an estimated 136–206, which pays for verifying the unions of both children. That becomes 822–1,987 when we count how much the method enlarges an ordinary step, or 508–1,141 a union if every step makes two. The method has a random-oracle proof at any depth, for steps verified outside the circuit. [Stored polynomials](../short-proofs/stored-polynomial-oracle.md), also hash-based, load a set for 653 units in a step that is verified anyway.

With lattices, [a companion page](../sets/inherited-multiset-names.md) takes up two of the difficulties left here. One construction makes names unique by committing to lists, and another is a seal whose proof does not rewind. Neither meets the target.

## H. Lean and code

[The Lean modules](../../lean/recursion/accumulator-only-ranging) prove the algebraic and counting steps that are listed after each proof above. They do not model the protocols or their extractors, so they prove none of the five theorems as a whole.

[The code](../../code/recursion/accumulator-only-ranging) has the 42-column fold, with its Fiat–Shamir verifier and decider, the sealer's work outside the circuit, and the scripts for Sections E to G. The fold rejects the false values, commitments, names, links and types that we test. As intended, it accepts a page digit out of range that keeps the page's value, and a union's output that is dropped unopened.
