# Lattice set digests that strangers can merge by addition

Tachyon commits to a set of thousands of values in 32 bytes, with a Pedersen commitment to the polynomial that has those roots ([Chapter 5](../../05-sets.md)). This digest is *canonical*: it depends on the set alone. A prover who holds the sets can merge two digests, or *open* one to show that a value is present or absent. Can lattices do the same job?

We build two canonical digests from Module-SIS, for multisets of up to $n=2^{13}$ elements. The *table digest* takes 2.3 kB, and the witness that opens it is about as large as that of 1,200 hash calls in a circuit. The *indexed digest* takes 3.8 kB, and on an honestly chosen set it brings that down to 61–68 calls. Both digests are far longer than Tachyon's, but they merge *blindly*. A stranger who has seen neither set adds the two digests and runs one step of a recursive proof system. However the elements were chosen, whoever holds them all can open the result.

The recursive proof system is a hypothesis, and the counts leave out what depends on it. We estimate that a circuit over a binary field pays at least 500 further calls to verify an opening, and the prover's arithmetic takes far longer than the counts suggest: 0.6 s for the table digest and 0.08 s for the indexed one, against 0.06 s for 1,200 real calls. Those times are for a prover that has stored seven polynomial values for each element and, for the indexed digest, 9 MB of sums over the set. While a set stays fixed, its holder can instead prove once that the digest matches a Merkle root, and open that. As costed here, neither digest reaches our [security profiles](../../conventions.md#security-bounds), our targets for the error of each proof round and the length of digests (Section G).

We then ask whether such a digest could fit in 1 kB. Suppose that it must withstand elements chosen with unlimited computation, and that SIS is to be as hard as in ML-DSA-65. For several natural kinds of reduction to SIS, we find lower bounds of 1.03 to 1.56 kB.

## The idea

### Chosen elements can block a digest

Any digest of the form $\sum_x g(x)$ is canonical and merges by addition. The obvious choice of $g$ is a hash function with a long output. But then an opening that shows membership has to hash nearly every element again, inside the circuit or in a check deferred to a later verifier (Theorem 7). Only caching, such as an earlier proof about the set or its parts, saves that work. We want a $g$ with more structure.

Lattices offer one. Give each element a short integer vector, its *label*, and let $g(x)$ be a public matrix times the label. An opening exhibits the sum of the labels and proves that it is short. Two different short sums with the same digest would solve SIS.

The tighter this norm test, the shorter the digest can be. Since $n$ random labels mostly cancel, it is tempting to allow only about $\sqrt{n}$ times the length of one. But in a ledger anyone can contribute elements. A *griefer* tries a great many, and submits those whose labels point the same way. The sum now fails the test, and nobody can open the set, even at an honest element.

### A table of counts is always short

Take two tables of four cells each, and assign every element one cell in each table. Say that $a$ has cells $(1,3)$ and $b$ has cells $(2,4)$. Counting the elements in each cell, the multiset $`\{a,a,b\}`$ gives the tables $(2,1,0,0)$ and $(0,0,2,1)$. Tables add when multisets merge. And since the counts in a table sum to the size of the multiset, they form a short vector whatever the elements are. There is no norm test to fail.

Two tables are too few, because elements with cells $(1,4)$ and $(2,3)$ together fill the same cells as $a$ and $b$. With enough tables, such coincidences disappear altogether. We use 128 tables of $2^{16}$ cells, and read an element's cells from its own bits and from the values that seven random polynomials take on it. Except with probability $2^{-128}$ over the polynomials, no two multisets of up to $n$ elements have the same tables, so an attacker has nothing to search for. A Module-SIS matrix then compresses the eight million counts to 2.3 kB. This is the table digest (Section B).

Its opening lists the whole set, but never commits to the tables. The prover commits only to each element and its seven polynomial values, about 2,000 bits in all. Sumchecks verify the evaluations, look up the cells and check the result against the digest. So each element takes about a seventh as much witness as a hash call.

### An index shortens the opening

The indexed digest (Section C) sorts the elements into 256 leaves, keeps a table digest for each leaf, and commits to them all with a lattice analog of a Merkle tree whose root still adds. An opening lists only the leaf where the value in question belongs, which holds 32 elements on average.

The tree does need norm tests, but they leave room for $n$ copies of the worst element. All that a griefer can do is aim elements at one leaf. That makes the opening longer, and at worst about as long as the table digest's, but it never makes it fail.

### One bit guards subtraction

Digests that add also subtract, which is useful for removing part of a set. It is dangerous too. The difference $`\{a\}-\{b\}`$ has a perfectly good digest, of size zero. Merged into a set that contains $b$, it erases $b$. Merged into any other set, it leaves a negative count, and the result can no longer be listed.

So each digest travels with one bit, carried by its proof, that says whether it is known to come from a real multiset. Subtraction clears the bit, listing the set restores it, and merging requires it.

### Why the digests are not shorter

A set may turn out to hold nearly $n$ copies of one element, and copies of a label do not cancel. If the digest's security proof has to cover that case, then the SIS solutions that it produces have length of order $n$. Making solutions of length $2^{13}$ hard to find already takes a digest of about 1.3 kB.

One could try to escape by rounding the digest, by adding side data that reveal repeats, or by multiplying the solution by a well-chosen scalar. Sections D to F show that, in the cases that they cover, these gain little.

## What it costs and where it stops

We count costs in *hash calls*, where one call is a BLAKE3 compression proved in a circuit. We convert other witnesses, with their sumchecks' messages, at 14,000 bits per call. In our binary-field prover, [12,000 to 23,500 further bits](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) take as long as one call. For comparison, a path in a binary Merkle tree of $n$ elements takes 13 calls, but merging two sorted trees means hashing the whole set again. Section G derives the figures.

| | Table digest | Indexed digest |
| --- | --: | --: |
| Length, in bytes | 2,306 | 3,802 |
| Merging, per input proved by someone else | 1,466 | 1,466 |
| Showing that a value is present or absent | 1,216 | 61–68 |
| The same, after the worst griefing | 1,216 | 1,263 |
| Restoring the bit after a subtraction | 1,216 | 1,262 |

The cost of merging is that of verifying the input's proof, here one [BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), since the addition is nearly free. The row leaves out two things. That proof's statement has only seven 64-bit words, so the circuit hashes each digest with the claims about the public parameters that travel with it (Section G). At 64 bytes per call, that takes 46 calls for the table digest and 72 for the indexed one, for each input and for the output. And unless those claims are to pile up, the step must merge them, by a sumcheck whose prover reads the public parameters.

The other rows leave out the norm tests and the cost of verifying an opening's sumchecks, which run modulo a prime, inside a binary-field proof. We estimate that cost at 760 calls or more for the table digest, and 520 or more for the indexed one. The short opening of the indexed digest also relies on the digest's bit. Unless the verifier computed the digest from the list, the proof that carries the bit must be checked, outside the circuit or inside it at a further 1,466 calls. The rows use a shortcut (Lemma 5) under which one element in $2^{26}$ cannot be inserted, and doing without it adds about 2 calls. By the same count, proving the digest of a single element takes about 4 calls for the table digest and over 126 for the indexed one.

Recursion offers another way to open either digest. A holder of the set proves once that the digest matches the root of a sorted Merkle tree. Until the set changes, each later opening takes a check of that proof and one or two paths of 13 calls, about 1,500 calls in all inside a circuit. That is less than the table digest's own opening costs there, at least $1{,}216+760$ calls. The holder's proof also certifies the digest, so it takes the place of the proof that carries the bit, and with that check counted the indexed digest's opening costs at least $61+520+1{,}466$. If the holder's proof is checked outside the circuit, only the paths remain, and griefing does not lengthen them (Section F, after Theorem 7).

A small witness does not make a fast prover. The prover still runs sumchecks over the tables, and in every opening of either digest it makes a pass over a public *reference string* of 0.3 GB. The final verifier makes one such pass too. On one core, the prover's arithmetic takes 0.6 s for [the table digest](../../code/sets/blind-set-digests/table_opening.cpp), and 77 ms for [the indexed digest](../../code/sets/blind-set-digests/indexed_digest.cpp) if the prover has cached 9 MB of sums over the set. Our binary-field prover [proves a call in about 50 µs](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) on the same processor, in a proof of $2^{12}$ calls at code rate 1/16, without hiding, so these times would pay for roughly 12,000 and 1,500 calls.

With a zero-knowledge proof system, an opening can also hide the value, and which of several sets it concerns (Proposition 2). Its length must then allow for the fullest leaf that any of those sets might have. If they were merged blindly or can be griefed, a hidden opening of the indexed digest costs the full 1,263 calls, even on an honest set, and the index gains nothing.

Merging by addition has other limits. A union is a multiset sum, so repeats must be caught on the lists of elements. One withheld element blocks every opening of a union, and merging a digest with itself 13 times fills the capacity.

Neither digest settles [Conjecture 4](../../13-open-problems.md), that no canonical post-quantum digest of $n$ elements can fit in 1 kB, be merged by strangers with 100 bytes of advice about the sets, and open in 50 calls. Nor do our lower bounds, since they limit proofs of security rather than schemes.

## A. Games and rules

Logarithms are to base 2 unless written $\ln$. Elements come from a set $U$ with $|U|\approx 2^{256}$, and $n=2^{13}$ is the *capacity*. To allow for subtraction we work with signed multiplicities, that is, vectors $m\in\mathbb{Z}^U$ of finite support. Such a vector has positive and negative parts $m^{+},m^{-}\ge 0$, whose *masses* $|m^{\pm}|$ are the sums of their entries. A multiset is an $m\ge 0$.

The ring is $`R_q=\mathbb{Z}_q[X]/(X^d+1)`$, with $d$ a power of two and $q$ an odd prime. We write $\mathrm{MSIS}(B,\beta)$ for the best probability, in about the attacker's running time, of finding $v\ne 0$ with $Bv=0$ and $`\Vert v\Vert_2\le\beta<q`$ for a uniform matrix $B$. We call $\beta$ the *radius*.

### The proof system

Every operation on digests is a statement proved in a recursive proof system. The proofs form a graph of $N$ steps, in which an output may be used more than once.

We assume that the proof system has a straight-line extractor, one that recovers witnesses without rewinding, with error $\kappa$ per step. This error includes that of every challenge, which Fiat–Shamir multiplies by the number $Q$ of oracle queries, or by $Q^2$ if they are quantum. Our reductions in Theorems 1 and 3 run the attacker once, so they cover quantum attackers whenever $\kappa$ does.

The extractor has to work through recursion, because each union verifies the proofs of its inputs. With a succinct proof system this takes us out of the random-oracle model, so the assumption is a heuristic, as is usual for recursion ([Chapter 7](../../07-recursion.md)). Section G lists what else the system must provide.

**Rule W.** Sizes, wraparounds, norms and sums modulo a foreign modulus $M$ are statements about integers. A proof system of characteristic $P$ proves each of them as an equation whose variables are all range-checked: outputs to $[0,M)$, and quotients and the slack of a norm to their own ranges. The two sides must differ by less than $P$ for all values in range. Equality modulo $P$ then implies equality over $\mathbb{Z}$. If any wraparound, counter or slack is left without a range, the check is vacuous and proofs can be forged, so that $\kappa=1$.

### Setup

All matrices, polynomials and random offsets below are independent parts of a uniform reference string. The network fixes an *identifier*, which is a hash of one master seed and all parameters. The parameters include the proof system's circuits, the windows of Section B, the allowed slot counts $c$ of Section C and the admission rule of Lemma 5. Expanding the string from the identifier amounts to a random oracle that the reduction programs at setup.

Our programs draw each word below $q$ by rejection, so the string is exactly uniform, and the reduction can supply the rejected words. The programmed points are fixed before the attacker runs, so quantum queries add no term ([the one-run lift](../../12-quantum-proofs.md#the-one-run-lift)). The reduction answers the oracle's other inputs with a $2Q$-wise independent function, which adds time of order $Q^2$ to the Module-SIS terms unless it has a random function of its own.

Nobody must be able to grind the seed, since every try multiplies the setup errors ($\varepsilon_X$ and $2^{-126}$ below) and the Module-SIS terms. Each step checks that its inputs carry the network's identifier, or an input made without the admission rule would defeat Lemma 5. Each transcript starts from the identifier, the relation, all inputs and outputs, and all commitments.

### Edges

For a public map $g$ from $U$ into a finite abelian group, the digest of $m$ is a sum and a size:

```math
D(m)=\Big(\sum_xm_xg(x),\ \sigma\Big),\qquad\sigma=\sum_xm_x.
```

An *edge* is what one step of the graph passes to another. It consists of a digest in canonical range, with $0\le\sigma\le n$ over $\mathbb{Z}$, the identifier, and one bit that says whether the edge is *certified* or *raw*. Five rules make edges.

1. A *singleton* $D(x)$ is certified, and so is the digest of a list that the verifier computes outside the circuit.
2. A *union* adds two certified edges, and its output is certified. It reads only the two edges and their proofs. No rule concludes that elements are distinct.
3. A *quotient* $e-e'$ subtracts a certified edge $e'$ from any edge $e$. Its output is raw, and accepting it concludes nothing.
4. An *equality* compares an edge $e$ with a certified edge $e'$. If the sums and the sizes agree, it certifies $e$.
5. A *full opening* of any edge lists its elements and certifies it.

Following the additions and subtractions that led to an edge gives a signed multiplicity vector, which we say that the edge's *history* defines. We ask for three properties.

- **Binding.** The attacker outputs an accepted graph. It wins the *binding game* if some certified edge is not the digest of the multiset that its history defines, with every removed multiset contained in the one that it was removed from. It also wins if a concluded membership, non-membership, listing or equality is false.
- **Canonicity.** Every accepted edge is $D(m)$ for the $m$ that its history defines.
- **Openability.** Even for a multiset $m$ chosen after the setup, a witness for an opening exists, and a holder of all of $m$ can compute it.

The bit keeps raw edges simple. In particular, the difference between an edge and any list claimed for it stays within the capacity, and this is what will bound the radius.

**Lemma 1 (shape of edges).** Suppose that every step of the graph satisfies its relation, and that all earlier certifications were true. Then every edge is $D(m)$ with $m=m_0-m_1-\ldots-m_j$, where all $m_i\ge 0$ and $|m^{+}|\le n$. If $m\ge 0$, every removal was contained. For any multiset $L$ with $|L|=\sigma$, the difference $z=m-L$ has $|z^{+}|=|z^{-}|\le n$.

*Proof.* A union joins only certified edges. So a raw edge is a certified $m_0$, with $|m_0|\le n$, minus certified $m_i$. The digest is additive, and $m^{+}\le m_0$. If $m\ge 0$, then $`m_0-\ldots-m_i=m+m_{i+1}+\ldots+m_j\ge m_{i+1}`$, so each removal was contained. Last, $z^{+}\le m^{+}$, and the entries of $z$ sum to zero. ∎

## B. The table digest

Let $U$ be a field $E$, either $`\mathbb{F}_{q^e}`$ or $`\mathbb{F}_{2^{256}}`$. The reference string holds uniform polynomials $h_1,\ldots,h_k\in E[T]$ of degree below $2n$, whose values at any $2n$ points are independent. Let $\tau(x)$ be $(x,h_1(x),\ldots,h_k(x))$ written as a bit string. Over $`\mathbb{F}_{q^e}`$, each coordinate in $`\mathbb{F}_q`$ is a word of $b=\lceil\log q\rceil$ bits, and the string is *reduced*: each word holds the representative below $q$.

Fix $w$ disjoint $s$-bit *windows* $c_a(x)$ of this string. Window $a$ picks one of the $C=2^s$ cells of table $a$. The label $`\phi(x)\in\{0,1\}^{wC}`$ has a one in cell $c_a(x)$ of each table $a$, so the count tables of $m$ are

```math
\lambda(m)=\sum_x m_x\phi(x).
```

The element map is $g(x)=B\phi(x)$, where $q>n\sqrt{2w}$ and $B$ is a uniform matrix with $wC$ scalar columns. Over $R_q$ these are the coefficients of $wC/d$ ring columns.

A full opening has $n$ *slots* $`(f_i,x_i,y_{i1},\ldots,y_{ik})`$, where the flag $`f_i\in\{0,1\}`$ says whether slot $i$ is in use. An element that occurs several times takes several slots. The prover commits to all bits of the slots, and proves that:

- the bits are Boolean and reduced, and $\sum f_i=\sigma$;
- $`y_{ij}=h_j(x_i)`$ for all $i$ and $j$;
- $B\sum f_i\phi(\text{slot }i)$ equals the digest's sum, where $\phi(\text{slot }i)$ is read from the slot's windows.

Everything else is a statement about this list. An element $x$ is present if $\prod_i(1-f_i+f_i(x-x_i))$ is zero, and absent if it is invertible. The prover can also evaluate the polynomial that has the set as its roots. Or it can *partition* the list, marking each slot with a bit, for instance by a predicate on its element. The two parts become certified edges, each with its sum and size. The history of a part is the multiset of elements in the slots that are in use and marked for it, and a partition also concludes that the list is that of the opened edge. A singleton is a list of one slot.

Take two multisets, and cancel the elements that they share. Their tables can agree only if, in every table, the two remainders hit the same cells. With many tables this is so unlikely that we can afford a union bound over all pairs of multisets.

**Lemma 2 (no cancellation).** Let $\eta=(2^b/q)^{e(k+1)}$, or $\eta=1$ in characteristic 2. Put

```math
p(t_1,t_2)=\min\Big(\inf_{x,y>0}\frac{t_1!\,t_2!\,(1+(e^x-1)(e^y-1))^C}{(Cx)^{t_1}(Cy)^{t_2}},\ (t_2/C)^{t_1},\ (t_1/C)^{t_2}\Big),
```

```math
\varepsilon_X=\sum_{1\le t_1,t_2\le n}\frac{(|U|\eta)^{t_1+t_2}\,p(t_1,t_2)^w}{t_1!\,t_2!}.
```

Except with probability $\varepsilon_X$ over the $h_j$, no nonzero $z\in\mathbb{Z}^U$ with at most $n$ positive and $n$ negative entries has $\lambda(z)=0$.

*Proof.* Suppose that $\lambda(z)=0$. Each table of $\lambda(z)$ sums to $\sum z$, so both signs occur, say on $t_1$ and $t_2$ points. A cell hit by only one sign would be nonzero. So in every table the two signs hit the same cells.

Suppose first that all cells are independent and uniform. Each cell must be empty or hold both signs, so by exponential generating functions the event has probability

```math
\frac{t_1!\,t_2!}{C^{t_1+t_2}}\,[x^{t_1}y^{t_2}]\,(1+(e^x-1)(e^y-1))^C
```

in one table. A coefficient of a series with nonnegative terms is at most the value of the series divided by $x^{t_1}y^{t_2}$, which gives the first bound in $p$. The other two say that each point lands among the other sign's cells.

Now take the real cells. At $t=t_1+t_2\le 2n$ distinct points, the values $h_j(x_i)$ are independent and uniform. So the sum, over ordered tuples of distinct points, of the probability over $h$ is at most the same sum over all tuples with independent values $`y_{ij}`$. That is $|U|^t$ times the probability for $t$ independent uniform slots $`(x_i,y_{i1},\ldots,y_{ik})`$. A uniform slot has density at most $\eta$ relative to uniform bits, and disjoint windows of uniform bits are independent. This gives $(|U|\eta)^tp^w$, which we divide by the $`t_1!\,t_2!`$ orderings. ∎

All our parameter sets have $\varepsilon_X\le 2^{-128}$ (Section G).

**Theorem 1 (the table digest).** Assume the proof system of Section A. The binding game, with partitions allowed, is won with probability at most

```math
N\kappa+\varepsilon_X+\mathrm{MSIS}(B,n\sqrt{2w}),
```

by a reduction that runs the attacker once and guesses nothing. Canonicity holds except with probability $N\kappa$. Every edge with $m\ge 0$ opens at every $x$, with no error.

*Proof.* Extract all steps. Since the bits are reduced and $`y_{ij}=h_j(x_i)`$, the vector of slot $i$ is $\phi(x_i)$. So singletons and the outputs of partitions are digests of what they list, and additivity gives canonicity.

Take the first false conclusion. It comes from a full opening or an equality, which compares an edge $D(m)$ with a multiset $L$ of mass $\sigma$. The masses agree over $\mathbb{Z}$, since sizes are proved under Rule W. The difference $z=m-L$ is nonzero, since otherwise Lemma 1 and the statements about the list would make every conclusion true. The digests agree, so $B\lambda(z)=0$, and by Lemma 2, $\lambda(z)\ne 0$.

It remains to bound the norm. By Lemma 1, each of the nonnegative vectors $\lambda(z^{\pm})$ has $w$ tables of mass at most $n$, and so has squared norm at most $wn^2$. Their inner product is nonnegative. Hence $`\Vert\lambda(z)\Vert^2\le 2wn^2<q^2`$, and $\lambda(z)$ solves Module-SIS.

For $m\ge 0$ the list itself, padded with slots that have $f_i=0$, is a witness. ∎

The digest is a function of the set, so it is not a hiding commitment. But an opening can hide both the element and which of several public sets it concerns.

**Proposition 2 (hiding).** Take a public list of fewer than $q$ certified edges. Let the prover choose one by a Boolean one-hot vector, and prove membership or non-membership in it for a committed $x$. The commitment is $A_x(\text{bits of }x,r)$, where $A_x$ is a uniform matrix over $`\mathbb{Z}_q`$ and $r$ is a uniform bit string, 256 bits longer than the output. Suppose that the proof system, with its messages padded, is $\epsilon$-statistical zero knowledge for all witnesses. Then the verifier's view, jointly with $A_x$, can be simulated within $\epsilon+2^{-129}$. The binding error gains one SIS term, for $A_x$.

*Proof.* The shape of the statement depends only on the identifier and the list, and Theorem 1 gives a witness for every true claim. The map $r\mapsto A_xr$ is universal on Boolean vectors, so by the leftover hash lemma the commitment is within $\frac{1}{2}\sqrt{2^{-256}}$ of uniform. Two openings of the commitment differ by a ternary kernel vector. ∎

The bound is for one proof. For several, each with a fresh $r$, the errors add, and an $r$ expanded from a seed hides only computationally. The radius for $A_x$ is the square root of its number of columns. With the $q$ of Section G, we compute that 61 rows give block size 648, and are the fewest that reach 638. The commitment then takes 244 bytes and $r$ has 2,208 bits, which our costs leave out.

## C. The indexed digest

We want a tree node whose value equals any chosen child plus a public matrix times a short vector. That equation is linear, so it survives when we add up the nodes of many elements.

Encode the children as the values of a polynomial $a(T)$ at fixed points $\omega_j$. Horner's rule evaluates $a$ at $\omega$ by repeatedly multiplying by $\omega$ and adding a coefficient. We run Horner's rule with a different multiplication: split the running value into small digits, and multiply them by a random matrix $A$. Let $G$ be the matrix that puts digits back together. If $A$ were $\omega G$, the result would be $a(\omega)$. So for any $A$ the result is $a(\omega)$ plus $A-\omega G$ times a combination of digits, and this holds for every $\omega$ at once.

### Digits

We use three decompositions of a vector $v$ of words modulo $q$.

- $\mathrm{Dig}(v)$ centers each word, checks that its size is below $q/2$, and writes it in balanced digits, with odd radices whose product is at least $q$. The matrix $G_0$ recomposes the digits.
- $\mathrm{Split}(v)=(\xi,\ell)$ does the same, but sets the lowest digit $\ell$ apart from the rest, so that $v=G\xi+\ell$.
- $\mathrm{Dec}(v)=(hi,lo)$ divides by an even $\Delta$ with $\Delta p'=q-1$. It writes $`v=\Delta\,hi+lo`$, with $hi\in[0,p')$ and $lo\in(-\Delta/2,\Delta/2]$, or with the one extra pair $(0,-\Delta/2)$. This is a bijection on $`\mathbb{Z}_q`$.

Before each decomposition we add a *dither* $\delta$, a uniform public offset that is used nowhere else. Dithers will ensure that no element has digits much longer than average.

### The node

Let $`a(T)=\sum_{i\le r}a_iT^i`$ have vector coefficients, and let $A$ be uniform. Start from $c_r=a_r$, and for $i=r-1,\ldots,0$ compute

```math
(\xi_i,\ell_i)=\mathrm{Split}(c_{i+1}+\delta_i),\qquad c_i=A\xi_i+a_i.
```

The *node* of $a$ under $A$ is $c_0$.

**Lemma 3 (node identity).** For every $\omega\in R_q$,

```math
c_0=a(\omega)+(A-\omega G)S-E+\sum_i\omega^{i+1}\delta_i,
```

where $S=\sum\omega^i\xi_i$ and $E=\sum\omega^{i+1}\ell_i$.

*Proof.* We have $`c_i-\omega c_{i+1}=(A-\omega G)\xi_i+a_i-\omega\ell_i+\omega\delta_i`$. Multiply by $\omega^i$ and sum over $`i<r`$. The left side telescopes to $c_0-\omega^ra_r$. ∎

For $S$ and $E$ to be short, the powers of $\omega$ must not grow, so we take monomials as our points. Fix an arity $k'\mid 2d$, which is 16 in our parameters, and let

```math
\omega_j=X^{2dj/k'},\qquad\Lambda_j(T)=\frac{1}{k'}\sum_{i<k'}(T/\omega_j)^i.
```

Then $`\Lambda_j(\omega_{j'})=[j=j']`$, where the bracket is 1 if its condition holds and 0 otherwise. So the polynomial $u\Lambda_j$ describes a node whose child $j$ is $u$ and whose other children are zero.

### The element map

Take $`U=\mathbb{F}_{q^e}`$, with $B$ and $\phi$ as in Section B. The tree has two levels. An element's *path* $z(x)=(z_1,z_2)\in[k']^2$ is read from the reduced low bits of $h_1(x)$, and $g(x)$ is the root of the tree that holds $x$ alone.

1. The leaf is $`u=V\,(1,\mathrm{Dig}(B\phi(x)+\delta^0))`$, for a uniform matrix $V$. In a sum of leaves, the leading 1 counts the elements.
2. The lower node $p_2$ is the node of $`u\Lambda_{z_2}`$ under $A_2$.
3. The top node $p_1$ is the node under $A_1$ of $`a=p_2\Lambda_{z_1}+(u-p_2\Lambda_{z_1}(0))(1-T^{k'})`$. This has $a(\omega_j)=[j=z_1]p_2$. It also has $a(0)=u$, an extra child that collects every element whatever its path, and so lets us open the whole set.
4. To compress the root, let $(hi,lo)=\mathrm{Dec}(p_1+\delta')$, and let $\psi$ be the digits of $hi$ in radices whose product is $p'$. Then $p_1+\delta'=G'\psi+lo$ for a recomposition matrix $G'$.
5. To round it, let $(g,\epsilon)=\mathrm{Dec}(A_3\psi+\delta'')$, this time dividing by $\Delta_2$, with $`\Delta_2p'_2=q-1`$.

The last two steps shrink the root from 6.7 kB to 3.8 kB. The digest's sum is $`y=\sum m_xg(x)\bmod p'_2`$. A proof adds digests by range-checking $y$ to $`[0,p'_2)`$ with Boolean wraparounds, which is exact because $`2p'_2<q`$. The proof of a singleton checks that every string of digits is reduced.

### Openings

An opening undoes these steps from the top, along one path $z$. An element *survives* $z$ if its path is $z$. The prover commits to integer vectors $\Psi,E_3,L,S^1,S^2,E$ and counts $n_z,n_1$. For an honest prover each is a sum over the set: $n_z$ counts the survivors, $L$ adds up the digits of their leaves, and $n_1$ counts the elements whose paths begin with $z_1$. It proves three things.

First, $\Psi$ opens the rounded digest:

```math
A_3\Psi+\sigma\delta''-E_3=\Delta_2y,\qquad\Vert(\Psi,E_3)-\sigma\mu_3\Vert\le\nu\rho_3+\sqrt{r_3}.
```

Here $r_3$ is the number of scalar rows of $A_3$.

Second, the path leads from the root to the leaf $(n_z,L)$:

```math
G'\Psi-\sigma\delta'=V(n_z,L)+\sum_{i=1,2}(A_i-\omega_{z_i}G)S^i-E+\sigma\theta_1+n_1\theta_2,
```

```math
\Vert(n_z,L,S^1,S^2,E,n_1)-\sigma\mu\Vert\le\nu\rho,
```

where $`\theta_i=\sum_j\omega_{z_i}^{j+1}\delta_j^{(i)}`$ collects the dithers of the node under $A_i$.

Third, the leaf is the table digest of a list. The list has $c$ slots $(x_i,h(x_i),m_i)$ in reduced bits, where $`2cn<q`$, and each slot now carries a multiplicity $m_i\in[0,n]$:

```math
\sum m_i=n_z\le\sigma,\qquad B\sum m_i\phi(x_i)=G_0L-n_z\delta^0.
```

In the two norm tests, $\mu$ and $\mu_3$ are the mean digits of one element, and $\rho$ and $\rho_3$ bound one element's distance from them. We fix all four after Lemma 4. The tests are over $\mathbb{Z}$, and since their squared bounds exceed $q$, both need arithmetic in several limbs. The factor $\nu$ depends on the kind of opening.

- A *point opening* at $x$ applies only to a certified edge, and leaves it unchanged. It has $\nu=n$. Slot 0 holds $x$, every other slot has $m_i=0$ or $x_i\ne x$, and $z=z(x)$ is proved from slot 0. The output is $m_0$, which shows membership if $m_0\ge 1$ and non-membership if $m_0=0$.
- A *full opening* applies to any edge. It replaces $`\omega_{z_1}`$ by 0, a path that we write $`z=*`$ and that every element survives. It has $S^2=0$, $n_1=0$, $\nu=\sigma$, $n_z=\sigma$ and $c\le n$.

When $x$ is to stay hidden, so must its path. The prover then commits to $z$ as two Boolean one-hot vectors $b^1,b^2$ of length $k'$, and the second equation is proved with $`\omega_{z_i}=\sum_jb_j^i\omega_j`$ and with $\theta_i$ selected by $b^i$ in the same way. It is then bilinear in the witness.

There is no partition rule. The set of paths is $`Z=[k']^2\cup\{*\}`$, which has 257 members at $k'=16$.

### No element has long digits

Thanks to the dithers, the digits of any one element are nearly uniform, so their norm is sharply concentrated. It is concentrated enough to survive a union bound over all $2^{256}$ elements.

**Lemma 4 (dithered digits are short for every element).** Let step $t$ decompose $c_t+\delta_t$, where $c_t$ is a function of $x$, the matrices and earlier steps. Let $\zeta$ be the centered digits of all steps, and $\Omega$ the diagonal matrix of the variances of uniform digits. For each $x\in U$ and $z\in Z$, let $`M=M_{x,z}`$ be a linear map that is independent of all dithers, and put $\Sigma=M\Omega M^T$. Except with probability $2^{-128}$ over the dithers, for all $x$ and $z$,

```math
\Vert M\zeta\Vert^2\le\mathrm{tr}\,\Sigma+2\sqrt{\mathrm{tr}(\Sigma^2)u}+2\Vert\Sigma\Vert u,\qquad u=\ln(2^{128}|U||Z|\eta').
```

Here $\eta'$ is a product with one factor for each word decomposed. For a word whose digits have radices $r$, the factor is $(\prod r)/q$ under Split or Dig, and $1+e^{\chi}/q$ under Dec, where

```math
\chi=\sum_r1.5\,\frac{r-1}{r+1}+1.5\,\frac{\Delta+1}{\Delta-1}.
```

*Proof.* Fix $x$ and everything but the dithers. Each $\delta_t$ is fresh, so the words are independent and uniform. A centered uniform digit $\zeta$ of radix $r$ has

```math
\mathbb{E}e^{s\zeta}=\frac{\sinh(rs/2)}{r\sinh(s/2)}\le e^{s^2(r^2-1)/24},
```

because $s^2/6-\ln(\sinh s/s)$ is increasing on $s>0$.

The digits of a uniform word are not quite independent and uniform. Under Split or Dig, their distribution has density at most $(\prod r)/q$ relative to such digits. Under Dec, $q-1$ of the values fill the product of the digits' ranges, and one is the extra pair. Let $`v^{*}`$ be that pair's digits, centered at the same means. Then $`\langle s,v^{*}\rangle-s^T\Omega s/2\le v^{*T}\Omega^{-1}v^{*}/2=\chi`$. Altogether, $\mathbb{E}e^{\langle s,\zeta\rangle}\le\eta'e^{s^T\Omega s/2}$.

Now apply [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842)'s tail bound for quadratic forms, as stated in Lemma C.1 of [unreduced lattice folds](../recursion/unreduced-lattice-folds.md), to the vector $\Omega^{-1/2}\zeta$ and the map $M\Omega^{1/2}$. The inequality fails with probability at most $\eta'e^{-u}$. Take the union over $x$ and $z$. ∎

We take $\mu$ and $\mu_3$ to be the means for independent uniform digits. We take $\rho^2$ to be the bound of Lemma 4 for the block $L$, plus the bound for the block $(S^1,S^2,E)$, plus 1 for each of the two counts. And $\rho_3^2$ is the bound for $`(\psi,\epsilon-g/p'_2)`$, which is a linear map of the digits of the last two steps. These three uses of the lemma fail with probability below $2^{-126}$ in all.

The means are multiples of $\frac{1}{2}$, except that of $`g/p'_2`$, which is $`\frac{1}{2}-\frac{1}{2p'_2}`$. We round it to $\frac{1}{2}$ and add $`\sqrt{r_3}/(2p'_2)<2^{-20}`$ to $\rho_3$. The proof can then test the doubled vectors over $\mathbb{Z}$.

### Security

**Theorem 3 (the indexed digest).** Assume the proof system of Section A. Let $c\le n+1$, and let all radii be below $q$. The binding game is won with probability at most

```math
N\kappa+2^{-126}+\varepsilon_X+\mathrm{MSIS}([A_3\mid I],2n\rho_3+2\sqrt{r_3})+|Z|\cdot\mathrm{MSIS}([I\mid M_1\mid M_2\mid t\mid V],2n\rho)+\mathrm{MSIS}(B,n\sqrt{2w}),
```

by a reduction that runs the attacker once. Here $M_1$ and $M_2$ are uniform matrices shaped like $A_1$ and $A_2$, and $t$ is a uniform column. Canonicity holds except with probability $N\kappa$.

Except with probability $2^{-126}$ over the setup, every edge with $m\ge 0$ opens fully. If it is certified, it also opens at $x$ once $c$ exceeds the number of distinct survivors other than $x$, and hence always at $c=n+1$. Proposition 2 holds for point openings with a committed path, with $2^{-126}$ added, provided that the verifier fixes a sufficient $c$ from the public statement.

*Proof.* Reduced digits make $g$ a function, and canonicity follows. Assume that the conclusions of Lemmas 2 and 4 hold. Take the first false conclusion, and let $z$ be its path. We treat an equality as an opening at $`*`$ of the difference of the two edges, with $\sigma=0$, $y=0$ and the zero witness. Lemma 1 applies to the edge's true multiplicities $m$. We build the witness that $m$ defines, and compare it with the claimed one.

*The true witness.* Write $`\sum m_xg(x)=y+p'_2W`$ over $\mathbb{Z}$. Since $`\Delta_2p'_2\equiv-1`$, the first equation holds for

```math
\Psi=\sum m_x\psi(x),\qquad E_3=\sum m_x\epsilon(x)-W=\sum m_x(\epsilon-g/p'_2)+y/p'_2,
```

and $`\Vert y/p'_2\Vert\le\sqrt{r_3}`$.

For the second equation, apply Lemma 3 to each element's top node, and also to its lower node if its path begins with $z_1$. Each element then satisfies the equation with $\sigma=1$, $n_1=[z_1(x)=z_1]$ and $n_z=[x\text{ survives}]$. Its blocks are zero below the point where its path leaves $z$, its $lo$ is added to $E$, and its centered norm is at most $\rho$.

Sum these witnesses with weights $m_x$. The true centered norm is at most $(|m^{+}|+|m^{-}|)\rho=(2|m^{+}|-\sigma)\rho$. So in each case the true and claimed norms add up to at most $2n\rho$:

| Conclusion | True norm, at most | Claimed norm, at most |
| --- | --- | --- |
| Point opening, on a certified edge | $n\rho$ | $n\rho$ |
| Full opening | $(2n-\sigma)\rho$ | $\sigma\rho$ |
| Equality | $2n\rho$ | $0$ |

The same holds for the first equation, with $\rho_3$ for $\rho$ and $\sqrt{r_3}$ added to each side. When we subtract the claimed witness from the true one, the terms $\sigma\mu$, $\sigma\mu_3$, $\sigma\delta'$, $\sigma\delta''$ and $\sigma\theta_1$ cancel. What remains of each witness is an integer vector within the stated radius.

*Peeling the layers.* The difference for the first equation is zero, or it solves the $A_3$ instance. So $\Psi$ is true, and the difference for the second equation is a kernel vector too.

Its matrix depends on the path, so the reduction guesses $z\in Z$ in advance. It sets $`A_i=M_i+\omega_{z_i}G`$, or $A_1=M_1$ for $`z=*`$. It also sets

```math
\delta_0^{(2)}=\omega_{z_2}^{-1}\Big(t-\sum_{j\ge 1}\omega_{z_2}^{j+1}\delta_j^{(2)}\Big),
```

so that $\theta_2=t$. The setup keeps its distribution and is independent of the guess, which is therefore right with probability $1/|Z|$. Unless this instance is solved, $n_z$ and $L$ are true. That gives $`G_0L-n_z\delta^0=B\lambda(m|_z)`$, where $`m|_z`$ is the restriction of $m$ to the survivors.

Let $v$ be $`m|_z`$ minus the listed multiset, which has $m_i$ copies of each $x_i$. Their sizes agree over $\mathbb{Z}$ because $`2cn<q`$, and $v^{+}\le m^{+}$. So $|v^{\pm}|\le n$ and $B\lambda(v)=0$, and as in Theorem 1, $v=0$. For a point opening this gives $m_x=m_0$, since $x$ survives $z(x)$. For a full opening it says that $m$ is the list, and for an equality that $m=0$. So the conclusion was true.

*Openability and hiding.* For $m\ge 0$, the true witness has centered norm at most $\sigma\rho$, and likewise in the first test. Its variables are given worst-case ranges, and all copies of an element share one slot through $m_i$. For hiding, the shape of the statement with a committed path depends only on public data, and a witness exists. Extraction yields the path, so the argument for binding is unchanged. ∎

The length of an opening can leak which leaf it concerns. If the prover chooses $c$, a griefer can crowd one leaf and watch for a long proof. When the set is hidden as in Proposition 2, $c$ must be a consensus value that covers the largest leaf of every set in the list. One griefed set then raises it for everyone, and for blindly merged sets it has to be $n+1$.

### Saving the check that words are reduced

Proving by a generic range check that every word of every slot is below $q$ can double the cost of an opening. The tables can do that check for us. If a word's top bits are one of the windows, then an unreduced word lands in one of the highest cells of that table. Bar the few elements that use those cells, and any unreduced word shows up as a wrong count.

**Lemma 5 (reducedness at openings).** Suppose that, for every word that a window or a partition's predicate reads, the top $s$ bits of the word are themselves a window. Let singletons and lists *admit* only those $x$ whose top windows are all below $\lfloor q/2^{b-s}\rfloor$. Then Theorems 1 and 3 hold for admitted sets when the bits of a slot are only checked to be Boolean. The word of slot 0 that gives the path, and a committed $x$, must still be checked to be reduced. Canonicity of a partition's outputs then holds up to the binding error.

*Proof.* For the table digest, read $`m|_z`$ as $m$. The kernel vector is the difference of two nonnegative vectors: the tables of the positive part of $`m|_z`$, and the tables of the slots' strings plus those of the negative part. In both, each table has the mass of the positive part, which is at most $n$. The bound on the norm uses only these masses, so the slots' tables still equal $`\lambda(m|_z)`$. These tables are zero on the barred cells. Multiplicities are nonnegative, so a slot with $m_i\ge 1$ avoids those cells. The words that its windows read are then below $q$, hence reduced, and its vector is $\phi(x_i)$. Slots with $m_i=0$ add nothing, and $x_i$ is compared as an element of $U$. ∎

## D. Scaling

A reduction need not output the kernel vector that it is handed. Any multiple of the vector is also in the kernel, and may be shorter once it is reduced modulo $q$. For example, modulo 11 the vector $(5,-5)$ doubles to $(-1,1)$. The next lemma says how much the powers of two alone can achieve.

Write $\Vert t\Vert$ for the distance from a real number $t$ to the nearest integer, and $`|z|_q`$ for the Euclidean norm of $z$ after its entries are reduced into $(-q/2,q/2]$.

**Lemma 6 (some power of two gives a short multiple).** For every real $t$,

```math
\Vert t\Vert=2\Vert t\Vert^2+\sum_{j\ge 1}2^{-j}\Vert 2^jt\Vert^2.
```

Hence $`\min_j|2^jz|_q^2\le q|z|_1/3`$ for every integer vector $z$ and odd $q$.

*Proof.* Let $a=\Vert t\Vert$ and $f(t)=a-2a^2$, which lies in $[0,1/8]$. The value $s=\Vert 2t\Vert$ is $2a$ or $1-2a$. Both cases give $s(1-s)/2=a-2a^2$, that is, $f(t)=s^2/2+f(2t)/2$. Iterating proves the identity, since $f$ is bounded.

The weights $2,2^{-1},2^{-2},\ldots$ sum to 3. By the identity, the entry $z_x$ contributes $q^2\Vert z_x/q\Vert\le q|z_x|$ to the weighted sum of the $`|2^jz|_q^2`$. The minimum is at most the weighted mean. ∎

For the simplest additive digest, which hashes each element to a random vector, this brings the radius a little below $n$.

**Proposition 4 (a hashed digest).** Let $q>n$ be prime, and let $`g:U\to\mathbb{Z}_q^r`$ be a random oracle with classical queries. Assume the proof system of Section A and, as an idealization, that the reduction answers all queries, including those inside proofs. Let a full opening list the set. Then the binding game reduces in one run, with error $N\kappa$, to SIS with one column per query and $\beta^2=2nq/3$. Every $m\ge 0$ opens.

*Proof.* Answer the queries with the columns of the SIS instance. At the first false conclusion, the difference $z$ of Lemma 1 is nonzero, with $`|z|_1\le 2n`$, entries of size at most $`n<q`$, and $\sum z_xg(x)=0$. So every $2^jz\bmod q$ is a nonzero kernel vector, and Lemma 6 applies. ∎

At $q=8{,}209$, the first prime above $n$, this gives $`\beta<0.8174n`$. That is within 0.2% of the lower bound in Theorem 6(b). The proposition settles only the radius, and fixes no number of rows.

## E. Limits on reductions: the model

How short could any digest of this kind be? We describe a family of additive digests, and the usual way of reducing their binding to SIS. Several letters, among them $c$ and $s$, take new meanings here and in Section F.

### Digests

The setup is transparent and has no keys, $|U|=2^{256}$, and each check opens one point. The digest of a multiset $S$ is a pair $D(S)=(c(S),y(S))$.

The first part is *side data*. It includes the size, and it is *congruent*: $c(P)=c(P')$ implies $c(P+R)=c(P'+R)$, within the capacity. It takes at most $2^{\mathsf{g}}$ values for each size, and at most $2^{\alpha}$ on singletons. Elements with the same side data form a *class*.

The second part is a sum $y=\sum g(x)$, where all $g(x)$ lie in one coset of a finite group $H$. The digest's length is therefore $\ell=\mathsf{g}+\log|H|$ bits.

Behind $g$ stand a uniform matrix $A$ over $`\mathbb{Z}_q`$ with $M$ columns, and labels $s(x)\in\mathbb{Z}^M$ with $As(x)=g(x)$. The label $s(S)$ of a multiset is the sum of its elements' labels, and the setup can be sampled from $A$. An output of $A$ has $K=\text{rows}\cdot\log q$ bits. A digest is *unrounded* if $`H=\mathbb{Z}_q^{\text{rows}}`$ and its labels are integer vectors, so that $\log|H|=K$. To model rounding, we let $H$ be a subgroup of $(\mathbb{R}/q\mathbb{Z})^{\text{rows}}$, and let labels have real entries on an identity block of $A$.

An accepted opening yields a claimed label $s'$, and the verifier's tests on it read only $(c,s')$. As in Section C, the pair $(A,s)$ may depend on the opened point and on a path that the prover chooses. A digest has *one path* if the opened point fixes $(A,s)$ and the honest $s'$ is the label of the set.

### Griefers

A digest *resists griefing* with parameters $(\gamma,t)$ if it survives the following game. A griefer with unlimited computation sees an honest set $S_0$ of size $n-t$, and the point in it that will be opened. It draws a *pool* of $t2^{\gamma}$ uniform elements, and keeps a subset $T$ with $|T|\le t$. Except with probability $2^{-13}$, the set $S_0+T$ must have a digest and accepted openings.

We use $\gamma=64$ and $t=n-1$. So the griefer supplies all elements but one, and has $2^{64}$ tries for each. We call the side data *short* if $\alpha\le\gamma-8=56$. The pool is then expected to hold at least $256t$ elements of the largest class.

### Reductions

A *plain* reduction outputs the true label minus the claimed one, $s(S)-s'$. Its radius $`\beta<q`$ bounds $\Vert s(S)-s'\Vert$ for all multisets $S$ and all accepted $s'$ with the same side data, whether or not $As(S)=As'$. This is how the proof of Theorem 1 goes. It is a restriction, because a reduction needs the bound only when the sums $y$ are equal, and our lower bounds use pairs whose sums differ.

A *scaled* reduction outputs the best multiple, as in Section D. Its radius $`\beta<q`$ bounds $`\min_{u\ne 0}|u(s(S)-s')|_q`$ for the same pairs. Trying every $u$ costs only $q$ steps, so it takes a bound on scaled reductions to limit the best reduction of this shape. Even that holds only for the given labels, since $(A\Gamma,\Gamma^{-1}s)$ describes the same scheme for any invertible $\Gamma$.

### From radius to length

We turn a radius into a length with the root Hermite factor $\delta$, as in the core-SVP estimate ([conventions](../../conventions.md#lattices)). Put $\mathsf{c}=1/(4\log\delta)$. ML-DSA-65 has BKZ block size 638 for SIS, where $\delta=1.00286$ and $\mathsf{c}=60.8$.

**Assumption (lattice reduction).** On the lattices of rank $j$ used below, lattice reduction at the chosen block size returns a vector of length $2^{j/(4\mathsf{c})}\det^{1/j}$.

A security reduction is *sized* if this does not solve $\mathrm{SIS}(A,\beta)$. In building its lattice, the solver may draw fewer than $2^{128}$ elements, which is the birthday bound of $U$.

The kernel of any $j$ columns of $A$ has determinant at most $2^K$. The best choice is $j\approx 2\mathsf{c}\log\beta$, and we assume throughout that $M$ is at least this large. A sized reduction then needs

```math
K\ge\mathsf{c}\log^2\beta,
```

to within $1/(16\mathsf{c})$ bits.

## F. Limits on reductions: the proofs

The griefer keeps a set $T$ of distinct elements, which must open. We look for a multiset with the same side data that consists of many copies of a few elements. The reduction's radius has to reach from the accepted $s'$ to that multiset's label too.

With short side data this is easy: take $T$ inside one class, and compare it with $t$ copies of any element of the class. With longer side data no two elements need share a class, and we use small groups of elements in their place. These are the petals of a sunflower, a family of sets that overlap only in a common core $Y$.

**Lemma 7 (petals).** Fix a pool on which the griefer fails, and take $N_0$ of its elements outside $S_0$. Let $`k<t`$ satisfy $\binom{N_0}{k}>2^{\mathsf{g}+1}(t-k)^k$. Then among these elements there are disjoint sets $`Y,P_1,\ldots,P_{\mu}`$, with $|P_i|=k_1=k-|Y|\ge 1$ and $`t-k<\mu k_1\le t-|Y|`$, such that $c(S_0+Y+\sum a_iP_i)$ is the same for all integers $a_i\ge 0$ with $\sum a_i=\mu$.

Suppose that the pool contains a set $T$ of $t$ elements of one class. Then for every multiset $S$ of size $t$ in that class, $S_0+S$ has the side data of $S_0+T$. Under a plain reduction, on the path of an accepted opening of $S_0+T$, all labels of the class lie in one ball of radius $\beta/t$.

*Proof.* At least half of the $k$-sets $P$ give $S_0+P$ a digest, or the griefer would keep one that does not. Color them by $c(S_0+P)$. With $R=t-k$, the family $F$ of some color has $|F|>R^k$.

Let $F_Y$ be the members of $F$ that contain $Y$, and take $Y$ maximal with $|F_Y|\ge|F|R^{-|Y|}$. Then $`|Y|<k`$, since $|F|R^{-k}>1$. By maximality, each point outside $Y$ lies in fewer than $|F_Y|/R$ members of $F_Y$. So while the petals chosen so far use at most $R$ points, some member avoids them all and gives another petal. This greedy choice stops with $`R<\mu k_1\le R+k_1`$.

By congruence we may swap one petal at a time on top of $S_0+Y$, or one element at a time within a class, without changing the side data. Finally, fix the kept set $T$, its path and its accepted $s'$. Then $`\Vert s(S_0)+t\,s(x)-s'\Vert\le\beta`$ for every $x$ in the class, and dividing by $t$ gives the ball. ∎

Labels cannot all be close together, or they would not tell elements apart. Each part of the next theorem makes that precise in a different way. Part (b) is the simplest: distinct integer labels differ by at least 1. Parts (a) and (c) allow rounding, and part (d) uses the fact that a label must carry nearly 256 bits of entropy. The *label variance* of a class is the total variance of $s(x)$ for uniform $x$ in it.

**Theorem 5 (plain reductions).** Suppose that a digest resists griefing and has a sized plain reduction in the $\ell_2$ norm.

(a) Let the side data be short, with any rounding and any paths, and put $j=\lceil 2\mathsf{c}\log t\rceil+1$. Suppose that, on every path, the label of a uniform element of the largest class avoids any given affine subspace of dimension below $j-1$ with probability at least $2^{\alpha-116}$. Then $\log|H|\ge\mathsf{c}\log^2t-7$.

(b) Let the side data be short and the digest unrounded, and suppose that two elements of the largest class have different digests. Then $\beta\ge t$ if the digest has one path, and $\beta\ge t/2$ with any paths. This also holds in the $`\ell_{\infty}`$ norm.

(c) Let the digest have one path, any rounding and $\alpha\le 111$. Take $k$ as in Lemma 7 with $N_0=t2^{\gamma-1.01}$, and put $j=\lceil 2\mathsf{c}\log((t-k)/\sqrt{k})\rceil+1$. Let $\theta$ be the median, over $x$, of the label variance of $x$'s class. Suppose that $j$ labels drawn from any class of variance at most $\theta$ are affinely independent with probability at least $3/4$. Then

```math
\ell\ge\mathsf{g}+\mathsf{c}\log^2\frac{t-k}{\sqrt{k}}-7.
```

(d) Let the digest be unrounded, with any paths and $\alpha\le 200$, and suppose that $D(x)$ has Shannon entropy at least 254.4 bits for uniform $x$. Take $k$ as in Lemma 7 with $N_0=t2^{\gamma-8.1}$, and let $\theta\le M$ solve $\theta\log(2eM/\theta)=253.4-\alpha$. Then $\beta^2\ge\theta(t-k)^2/k$. If the side data are short, then $\beta^2\ge\theta t^2$.

*Proof.* (a) By Lemma 7, the labels of the class lie in a ball of radius $r=\beta/t$. Draw $j$ affinely independent ones greedily, in $`j2^{116}<2^{128}`$ tries. Their differences generate the lattice $`\Lambda_0=\{\sum z_is(x_i):\sum z_i=0\}`$, which has rank $j'=j-1$. Its determinant is $j'!$ times the volume of the simplex that the labels span. The largest simplex in a ball is the regular one, so

```math
\det\Lambda_0\le\sqrt{j}\,(1+1/j')^{j'/2}r^{j'}\le\sqrt{ej}\,r^{j'}.
```

The sublattice $\Lambda$ on which $\sum z_ig(x_i)=0$ has index at most $|H|$, and lies in the kernel of $A$. It is integral, because the other entries fix the identity block modulo $q$. Suppose that $\log|H|$ is below the stated bound. Since $`\frac{1}{2}\log 2ej<6.8`$, we then have

```math
\log|H|+\tfrac{1}{2}\log ej\le j'\Big(\log t-\frac{j'}{4\mathsf{c}}\Big).
```

So lattice reduction returns $v\in\Lambda$ with $`0<\Vert v\Vert\le tr=\beta<q`$, and the reduction is not sized.

(b) Some coordinate of the label is not constant on the class. Two labels differ by at least 1 there, so the ball of Lemma 7 has diameter $2\beta/t\ge 1$. With one path, let $x$ lie strictly on one side of that coordinate's median. The other side, median included, holds at least half of the class, so the griefer can draw $T$ there. Then $s(S_0+tx)-s(S_0+T)$ has an entry of size at least $t$.

(c) Apply Lemma 7 to the pool elements in classes of variance at least $\theta$, which make up at least half of $U$. Let $P'$ be $P_1$ with each element resampled inside its class. The multiset $S_0+Y+\mu P'$ has the same side data as before, so

```math
\beta^2\ge\mathbb{E}\Vert s(S_0+Y)+\mu s(P')-s'\Vert^2\ge\mu^2k_1\theta\ge\theta(t-k)^2/k.
```

The classes of small variance now give a dense lattice. With probability at least $1/4$, the class of a random $x$ has variance at most $\theta$ and holds at least a $2^{-\alpha-2}$ share of $U$. Draw $j$ labels from it, and let $b_i=(s(x_i)-\text{mean},\sqrt{\theta/j})$. Then $\mathbb{E}\prod\Vert b_i\Vert^2\le e\theta^j$. By the inequalities of Markov and Hadamard, the lattice of the $b_i$ has determinant at most $\sqrt{2e\theta^j}$ with probability at least $1/2$.

That determinant equals $\det\Lambda_0$ times a height of at least $\sqrt{\theta/j}$, so $`\det\Lambda_0\le\sqrt{2ej}\,\theta^{j'/2}`$. Finish as in (a), with $r=\sqrt{\theta}$ and with $(t-k)/\sqrt{k}$ in place of $t$. The number of tries, divided by the probability of success, is $`16j2^{\alpha+2}<2^{128}`$.

(d) Given the class, $g(x)$ has entropy at least $254.4-\alpha$ on average. Let $\pi$ be the share of $U$ in classes where it has entropy at least $253.4-\alpha$. Then $256\pi+(253.4-\alpha)(1-\pi)\ge 254.4-\alpha$, so $\pi\ge 1/(\alpha+2.6)>2^{-8}$. On every path the label determines $g$, so the labels of these classes have at least that entropy too.

Now take an integer vector of total variance $W\le M$. Apply Gibbs' inequality to each coordinate, with weight $\xi^{(i-\text{mean})^2}$ on the value $i$, where $\xi=W/(2M)\le 1/2$. The entropy is at most

```math
W\log(1/\xi)+M\log\sum_i\xi^{i^2}\le W\log(2eM/W).
```

Here we used two facts. The sum of the weights is largest at an integer mean, because its Fourier coefficients are positive. And $\sum\xi^{i^2}\le 1+2\xi+2\xi^2\le e^{2\xi}$.

The bound increases with $W$, so these classes have variance at least $\theta$ on every path. Apply Lemma 7 within them, fix the path, and resample as in (c). With short side data, the largest such class holds a $2^{-\alpha-5.9}$ share of $U$, and so at least $4t$ pool elements in expectation. Take $T$ there, and resample $x$ in $S_0+tx$. ∎

Scaling can defeat the multiset of $t$ equal elements, because a small multiplier may bring $t$ close to a multiple of $q$. Our answer is a *ladder* of multiplicities in geometric progression. Whatever the multiplier, one of the rungs lands far from every multiple of $q$.

**Theorem 6 (scaled reductions).** Suppose that an unrounded digest with short side data resists griefing, that the honest $s'$ is the label of the set, and that the digest has a scaled reduction of radius $\beta$.

(a) Let the digest have one path and $M\le 2^{32}$, and let every label have exactly $v$ nonzero entries, each $\pm 1$. Suppose that, with probability above 1/2, no two of $2^{124}$ uniform singletons have the same digest. Suppose also that a kept set $T$ within one class, together with nine further elements of that class, has labels with disjoint supports. Then $\beta\ge 8{,}656$.

(b) If the scheme offers an equality test between merged digests, then $q>n$. Suppose further that $q$ is odd, that $s'$ ranges over the labels $s(S')$ of multisets, and that the labels are as in (a) with $v=1$ and any $M$, with disjoint supports on 26 elements of one class. Then $\beta^2\ge 2(n^2-1)/3$, so $\beta>0.8164n$.

(c) Let the scheme offer equality, with $q$ prime, $M\le 2^{32}$, any labels with entries in $`\{0,1\}`$, and any paths. Suppose that half of the elements of $U$ each share their digest with fewer than 16 elements. Then $\beta\ge 6{,}443$. The resulting bound on the length holds even if we allow $\beta\ge q$.

The hypothesis on shared digests in (c) is a form of collision resistance.

*Proof.* Fix a target $\mathsf{B}$ and write $q=x\mathsf{B}$. The ladder is $m_0=\lceil\mathsf{B}\rceil$ and $`m_{i+1}=\lceil m_i/(x-1)\rceil`$. A multiplier $a$ in the interval $[\mathsf{B}/m_i,(q-\mathsf{B})/m_i]$ has $am_i\in[\mathsf{B},q-\mathsf{B}]$, and we say that rung $i$ *covers* it. Since $`\mathsf{B}/m_{i+1}\le(q-\mathsf{B})/m_i`$, these intervals overlap, starting from 1. The rungs only shrink when $x$ grows or $\mathsf{B}$ falls.

(a) There are at most $2^{\alpha+v}\binom{M}{v}$ singleton digests. That is below $2^{244.6}$ for $v\le 6$. Samples from so few values avoid a collision with the largest probability if they are uniform, and $2^{124}$ uniform samples do so with probability below $e^{-5}$. So $v\ge 7$.

Stop the ladder at the first rung $J$ with $(q-\mathsf{B})/m_J\ge\mathsf{B}/\sqrt{t}$, and suppose that $\sum m_i\le t$. Let $S$ be $S_0+\sum m_iy_i$ for further elements $y_i$ of the class, filled up with copies of one more. Let $a$ be the centered size of the multiplier $u$. If $a\ge\mathsf{B}/\sqrt{t}$, the $vt$ coordinates of $T$ give norm at least $\mathsf{B}\sqrt{v}$. Otherwise some rung covers $a$, and the $v$ coordinates of its $y_i$ give that norm. So $\beta\ge\mathsf{B}\sqrt{v}$.

At $v=7$, $q=8{,}656$ and $\mathsf{B}=q/\sqrt{7}$, the ladder is 3272, 1989, 1209, 735, 447, 272, 166, 101, which sums to exactly $t$. So $\mathsf{B}=q/\sqrt{v}$ fits for every $q\le 8{,}656$ and $v\ge 7$. That would force $\beta\ge q$, which is excluded. For larger $q$, the target $\mathsf{B}=8{,}656/\sqrt{v}$ fits.

(b) Suppose that $q\le n$, and take $x$ and $x'$ from one class. Repeated unions build the digests of $q$ copies of each. These digests are equal, which gives a false equality.

For odd $q$ with $`n<q\le 60{,}000`$, put multiplicities $1,2,\ldots,2^{12}$ on 13 elements of the class in $S$, and on 13 others in $S'$. The squared norm at $u=1$ is $2(n^2-1)/3$, and [an exhaustive search](../../code/sets/blind-set-digests/equality_radius.c) shows that no $u\ne 0$ gives less for any such $q$. Above 60,000, one ladder at $\mathsf{B}=0.8165n$ has mass at most 7,652 and reaches $m=1$, so it covers every $u$.

(c) By (b), the prime $q$ is at least 8,209. If $\beta\ge q$, then a solution of length $q-1\ge n$ must already be hard to find. So let $`\beta<\min(q,2t)`$, and take $\mathsf{B}=\min(q/3,4000)$. Since $x\ge 3$, the ladder reaches 1 in $J\le 13$ rungs, has mass below $t$, and covers every $u$.

Take a class whose elements with rarely shared digests, $U_0$, make up at least a $2^{-\alpha-2}$ share of $U$. Fix a kept set $T$ in the class, its path and its $s'$. For a tuple in $U_0^J$, let $S$ be $S_0+\sum m_ix_i$ plus a fixed filler, let $z=s(S)-s'$, and color the tuple by the best multiplier $\pm u$ for $z$. A nonzero $z$ has an entry $a$ with $1\le|a|\le t$, and $`|ua|_q<2t`$ has fewer than $4t$ solutions $u$. So there are at most $\mathsf{Q}/2$ colors, where $\mathsf{Q}=\min(q,5t^2)$.

A *line* is a set of tuples that differ in only one position. At most half of all tuples have a color whose density is below $1/(J\mathsf{Q})$ on one of their $J$ lines. Take any other tuple, with color $u$, and a rung with $`|um_i|_q\ge\mathsf{B}`$. Let $X$ be the set of elements that give the same color on line $i$.

As $x_i$ ranges over $X$, coordinate $j$ of $uz$ has centered size $a_0$ or $a_1$ according to the label's bit there, and $a_0+a_1\ge\mathsf{B}$. So the number $\xi_j=a_0/(a_0+a_1)$ is within $a_b/\mathsf{B}$ of the bit $b$. It follows that the labels of $X$ lie in a ball of radius $\beta/\mathsf{B}$ around $\xi$. Their entropy is at least $\log|X|-4\ge 250-\alpha-\log J\mathsf{Q}$. The entropy bound in the proof of Theorem 5(d) now gives

```math
\beta\ge\mathsf{B}\sqrt{W},\qquad W\log(2eM/W)=250-\alpha-\log J\mathsf{Q}.
```

We compute that this is least at $q=8{,}209$, where $J=13$ and it gives 6,443. ∎

### Hashed digests have long openings

The last bound concerns the cost of an opening, and holds for schemes rather than reductions. If $g$ is a random oracle, a verifier that skips most of the set cannot tell whether one skipped value has been altered to make the sum come out right.

**Theorem 7 (oracle columns).** Let $g:U\to H$ be a uniform function, used as a black box, and let the side data and the setup be independent of $g$. Suppose that membership proofs, under any assumption and with any witness, are complete up to error $\varepsilon$ on uniform $n$-sets. Suppose that the check, including any part deferred to a later verifier, makes at most $Q_V$ queries to $g$ and has nothing cached. Then an attacker that tries $\tau$ elements and runs the prover once has a false membership accepted with probability at least

```math
1-\varepsilon-\frac{Q_V}{n-1}-\frac{2^{\alpha}}{e\tau}-\tau n2^{-256}.
```

*Proof.* Draw an element $x$ and an $(n-1)$-set $R$, and search for a fresh $a$ with $c(a)=c(x)$. The search misses with probability $\sum_pp(1-p)^{\tau}\le 2^{\alpha}/(e\tau)$, where $p$ runs over the classes' shares of $U$. The last term of the bound covers $a\in R+x$.

Draw $b\in R$, and let $g'$ equal $g$ except that $g'(b)=g(b)+g(a)-g(x)$. For fixed $b$, $a$ and $x$ this is a bijection on oracles. So $(g',R,x)$ has the honest distribution, and is independent of the position of $b$ in $R$. By congruence, $`D_{g'}(R+x)=D_g(R+a)`$.

Run the honest prover on $R+x$ with the oracle $g'$. The check under $g'$ accepts except with probability $\varepsilon$, and queries $b$ with probability at most $Q_V/(n-1)$. If it does not query $b$, it runs identically under $g$, where the digest is that of $R+a$. But $x\notin R+a$. ∎

The theorem excludes caching. The proof system of Section A allows it, since its circuits run $g$ as code and verify earlier proofs. A holder of a set can prove once that a digest and the root of a sorted Merkle tree describe the same list, by a full opening and about $n$ calls for the tree. If the hash is proved over a binary field, this proof reads the list's bits both in characteristic 2 and modulo $q$, as over the two fields of Section G. Each later opening needs the proof and one path of 13 calls, or two for absence. Once the proof is wrapped in one or two [merge proofs](../short-proofs/blake3-leaf-proof.md#merge-proofs), a circuit verifies it in about 1,500 calls, and passes its deferred claims on (Section G). This works for the table, indexed and hashed digests, and adds a term for hash collisions to the binding error.

A change to the set needs a new proof, whereas the cached sums of the indexed digest add. But the new proof can build on earlier ones. After a union it can verify the proofs for both parts and keep both roots, so that absence takes paths in each. Or the tree can be the indexed Merkle tree of [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263), and a step then verifies the earlier proof, proves the digest of each new element and updates two paths for it.

The analog of the theorem for non-membership is false. If the side data are the multiset of the elements' 40-bit fingerprints, about $28n$ bits in all, then absence can be checked soundly with no queries.

## G. Parameters

We size every Module-SIS instance by the formula of Section E at $\mathsf{c}=60.8$, that is, for ML-DSA-65's block size of 638. Where we give a number of rows, it is the least multiple of the ring degree $d=64$ that reaches this target. Block sizes are by the core-SVP estimate. [A script](../../code/sets/blind-set-digests/sizes.py) bounds $\varepsilon_X$, and computes the lengths, the witness sizes and the lower bounds. [Two programs](../../code/sets/blind-set-digests/) build and open the digests, and their times are for one core of a Xeon Platinum 8488C.

### The table digest

We take $`E=\mathbb{F}_{q^8}`$ with $q=2^{32}-2^{20}+1$, $s=16$ and $w=128$. Then $\log\beta=17$, and $B$ has 576 rows and block size 682. The digest takes $576\cdot 32+14$ bits, or 2,306 bytes, the last 14 bits being the size. An opening's witness is its $n$ slots of 2,049 bits, or 1,199 calls, and its sumchecks' messages add 29,760 bytes, or 17 calls.

This cost uses Lemma 5. For this $q$, the lemma bars only the word $q-1$, so that a $2^{-26}$ share of $U$ cannot be inserted. Someone who chooses another party's element can pick such a one, with $2^{26}$ tries if the element is a hash.

The shape of this $q$ offers a cheap alternative that bars no element. Since $q-1$ is twelve ones followed by twenty zeros, a word is reduced exactly when the product of its top 12 bits, times the value of its low 20 bits, is zero. One more sumcheck proves this for all $2^{19}$ words, with no further witness. It has 19 rounds of 14 field elements of 128 bits, which adds 2.4 calls.

The field $`\mathbb{F}_{q^8}`$ is slightly smaller than $`\{0,1\}^{256}`$. So we take an element to be a hash output reduced word by word modulo $q$, and consensus rejects larger words.

Outside the circuit, computing $g$ means evaluating 7 polynomials of degree 16,383 and reading $w$ columns. In ring form, the reference string takes 0.3 GB. An opening needs a pass over it, and so does the proof of a hidden singleton.

With $`E=\mathbb{F}_{2^{256}}`$, and without rounding up to whole ring rows, the digest takes 2,187 bytes at $(s,w)=(16,120)$ and 2,057 bytes at $(20,59)$. The second has a witness of 750 calls, with a reference string of 2 GB. But these work over *two fields*: the proof has to read the same committed bits both in characteristic 2 and modulo $q$. The 750 calls leave out whatever that takes.

[Our program](../../code/sets/blind-set-digests/table_opening.cpp) proves and checks the last two statements of a full opening, with challenges from $`K=\mathbb{F}_{q^4}`$. It combines the nine ring equations under one challenge and sends one *ring quotient*, the multiple of $X^d+1$ that turns an equation in $R_q$ into one between polynomials. A sumcheck over the columns of $B$ then leaves a claim about $B$ and a claim about the tables. The second is a sum of products of 16 factors, one for each bit of a window, which four layers of sumchecks reduce to a linear claim about the slots' bits. For the values $h_j(x_i)$, a sumcheck over the coefficients leaves a claim about the $h_j$ and one about power sums of the $x_i$, which four more layers and 13 squarings reduce to a linear claim about the $x_i$.

For $n$ slots [the prover's arithmetic takes](../../code/sets/blind-set-digests/table_opening-times.out) 0.6 s, of which the pass over the string is about 44 ms. The program sends the list in the clear. Where a proof system would open its commitment to the bits, or check a range, the verifier reads the list, so the time leaves out the commitment and the range checks.

The time also assumes that the prover has kept each element's seven polynomial values. Computing them by Horner's rule takes 1.0 ms per element, or 8 s for a full set, and they then serve for every opening.

### The indexed digest

We take the table digest over $`\mathbb{F}_{q^8}`$ for the leaves, and $k'=16$. Dig and Split use the radices $255,257,255,257$. Compression uses $\Delta=1{,}280$ with the radices $64,64,63,13$, and rounding uses $\Delta_2=128$. The three Module-SIS instances of Theorem 3 are as follows, with 3% of slack allowed in the norm tests.

| Instance | $\log\beta$ | Rows | Block size |
| --- | --: | --: | --: |
| The tables of a leaf, $B$ | 17 | 576 | 682 |
| The tree | 29.5 | 1,664 | 643 |
| The compressed root, $A_3$ | 25.29 | 1,216 | 639 |

The tree is not enlarged to pay for the factor $|Z|=257$ in Theorem 3, which costs 8 bits, or about 30 in block size. After rounding, each of the last instance's rows has 25 bits. The digest takes $1{,}216\cdot 25+14$ bits, or 3,802 bytes. The radices are not optimized.

A tree of 1,728 rows would pay for that factor, at block size 676 and 1.2 more calls of witness. At 1,216 rows, $A_3$ would then have block size 638 but fall just short of the formula, and the next ring row would make the digest 4,002 bytes.

[A second program](../../code/sets/blind-set-digests/indexed_digest.cpp) computes this digest, merges and subtracts it, and builds and checks openings. With every variable given its worst-case range, the witness of an opening takes 37.6 calls, plus 2,062 bits per slot. On a public path, the equations in the first two parts of an opening are linear, and reduce to one claim about the witness with 1,328 bytes of messages: a ring quotient and a sumcheck over the columns. The leaf is opened as a table digest, with 18,816 bytes of messages for up to 128 slots.

| Slots $c$ | Total, in calls | What overflows it |
| --- | --: | --- |
| 80 | 61 | A given honest leaf with probability $2^{-40}$, and some leaf of the 256 with $2^{-32}$ |
| 128 | 68 | About 96 elements aimed at the leaf |
| $n+1$ | 1,263 | Nothing |

A griefer forces the last line by aiming $n$ elements, at 256 evaluations of $h_1$ each. A full opening, with $n$ slots, takes 1,262 calls. These costs use Lemma 5, and proving the words reduced instead adds 1.7 calls at 128 slots.

The norm tests are sized for the worst case, and an honest set of $n$ elements uses under 1% of either bound. A set of $n$ copies of one element used 83% of the bound for the path and 75% of that for the root.

The digits of a singleton come to 126 calls, before the sumchecks that relate them. Outside the circuit, the tree adds $4.2\cdot 10^6$ modular products per element to the computation of $g$, not counting transforms, and [$g(x)$ takes](../../code/sets/blind-set-digests/indexed_digest-times.out) 0.9 ms once the polynomial values are known.

The tree's part of the witness is a sum of digits over the whole set, which takes 8 s at full capacity. But the sums do not depend on the opened point if the prover keeps them step by step: for the top node over all elements, for each lower node over the elements below it, and for each leaf. These sums take 9.2 MB, and they add when sets merge. From them and the polynomial values of the leaf's elements, a point opening on 128 slots takes 0.08 s of arithmetic, of which the tree is 2 ms and the pass over the string more than half.

### What the proof system must add

Our costs for openings leave out the norm tests, the checks that $x_i\ne x$ and the rounds needed to hide the $`\omega_{z_i}`$. With challenges from $K$, the evaluation of a ring equation has error $126/|K|\approx 2^{-121}$. So as costed here, neither digest reaches either of our [security profiles](../../conventions.md#security-bounds), and the 384-bit values of the stronger one do not fit in an element.

The costs also leave out the step that verifies an opening's sumchecks inside the next proof. If that proof works over a binary field, it hashes the messages and emulates the arithmetic modulo $q$. At 64 bytes per call, the hashing takes 465 calls for the table digest and 315 for the indexed digest at 128 slots. Our verifiers make 3,204 and 2,271 products in $K$, each of them 16 products of words and 4 reductions. A system that commits only 64 bits for a product of words and 66 for a reduction pays 295 and 209 calls for these. A plain Boolean circuit, at about 2,000 gates per product of words, pays about 25 times as much. The verifier of the commitment to the witness comes on top.

Besides Rule W, the proof system must commit to ring quotients before drawing their challenges. It must combine equations of different moduli under weights drawn after all quotients. And since a circuit cannot read the whole reference string, it must carry every claim about the string to the final verifier. Such a claim consists of challenges and a value. In our programs, the claim about $B$ has 20 elements of $K$, or 320 bytes, the claim about the $h_j$ has 272 bytes, and the claim about the tree's matrices and dithers has 193, including one byte for the path, which reveals the opened leaf. So 0.6 or 0.8 kB travel with the digest. Our costs leave out merging these claims, which needs rule T9, stated in Section C.5 of [lattice commitments to sets](../recursion/accumulator-only-ranging.md) and proved sound, as rule R7, for the step of [inherited multiset names](inherited-multiset-names.md) (Theorem 1′ there).

### The lower bounds

For a sized reduction, the theorems of Section F give these lengths in bits.

| Theorem | Block size 638, as in ML-DSA-65 ($\mathsf{c}=60.8$) | Block size 423, as in ML-DSA-44 ($\mathsf{c}=45.3$) |
| --- | --: | --: |
| 5(a) | 10,267 | 7,648 |
| 5(b), one path | 10,274 | 7,655 |
| 5(b), any paths | 8,754 | 6,523 |
| 5(c), least over $\mathsf{g}$ | 8,249 | 6,347 |
| 5(d), short side data, $2{,}000\le M\le 2^{32}$ | 12,461 | 9,284 |
| 5(d), $\alpha\le 115$, $M\le 2^{32}$, least over $\mathsf{g}$ | 9,591 | 7,369 |
| 5(d), $\alpha\le 200$, $M\le 2^{32}$, least over $\mathsf{g}$ | 8,583 | 6,605 |
| 6(a) | 10,401 | 7,749 |
| 6(b) | 9,818 | 7,315 |
| 6(c) | 9,734 | 7,253 |

So whether 1 kB, or 8,000 bits, is ruled out depends on the block size. All ten bounds are above it at 638, and nine fall below it at 423. The least of them, 5(c), is below 8,000 at block sizes up to 608. It is 7,947 at 602, the block size of ML-DSA-65 for strong unforgeability, where the other nine stay above. At 423, the proofs of 5(a) and 5(c) let the solver draw up to about $2^{126}$ and $2^{127}$ elements, which is more than the $2^{124}$ operations of the core-SVP estimate.

The table digest, at 16,500 to 18,400 bits, is within a factor of 1.5 of the bound that applies to it. With a scalar matrix $B$, and without the shortcut of Lemma 5 (which bars elements that a griefer could choose), it falls under Theorem 5(d) with short side data. It meets the hypothesis on entropy because a uniform $B$ with so many rows almost surely sends the $2^{256}$ labels to distinct digests.

A digest shorter than these bounds would have to fail a hypothesis of Theorems 5 and 6 or leave the model. For instance, no bound covers $\alpha>200$, and Theorem 6 does not cover rounding, multipliers from a ring, or labels made of larger digits.

A reduction could also run the attacker several times, plant structure in the matrix as Theorem 3 does, or change the labels. It could use the equality of the sums $y$, or a factor of a composite $q$. Except in Theorem 6(c), it could have $\beta\ge q$. The matrix could be narrow, or the scheme could use advice, keys, registration or batched openings. And a griefer might have fewer tries, or limited time.

## Related work

The table digest is closest to the property-preserving hash of [Fleischhacker, Larsen and Simkin](https://eprint.iacr.org/2021/793), which encodes a set with hash tables of limited independence and with SIS. Lemma 2 also has relatives in the analysis of invertible Bloom lookup tables by [Fleischhacker, Larsen, Obremski and Simkin](https://eprint.iacr.org/2023/918).

The indexed digest belongs with the lattice Merkle trees of [Papamanthou and Tamassia](https://eprint.iacr.org/2011/102) and of [Tas and Boneh](https://eprint.iacr.org/2023/1830), whose roots add and whose openings are asymptotically short. Closest in purpose, [Papamanthou, Shi, Tamassia and Yi](https://doi.org/10.1007/978-3-642-38348-9_22) use such a tree to digest a stream of elements, and prove membership, non-membership and frequency. The identity behind our node is of the kind that [Boneh et al.](https://eprint.iacr.org/2014/356) use for key-homomorphic encryption, and [Peikert, Pepin and Sharp](https://eprint.iacr.org/2021/1254) for vector and functional commitments. Decompositions with sub-Gaussian digits are developed by [Genise, Micciancio and Polyakov](https://eprint.iacr.org/2018/946).

The hashed digest of Proposition 4 has the shape of [Bellare and Micciancio](https://doi.org/10.1007/3-540-69053-0_13)'s LtHash, which [Lewi, Kim, Maykov and Weis](https://eprint.iacr.org/2019/227) put into practice. Its form for multisets is due to [Clarke, Devadas, van Dijk, Gassend and Suh](https://doi.org/10.1007/978-3-540-40061-5_12). Lewi et al. note that $q$ copies of an element give a collision, which is the reason for $q>n$ in Proposition 4 and Theorem 6(b). Theorem 7, and its change of the oracle at one point, are close to the arguments of [Chiesa and Liu](https://eprint.iacr.org/2019/1430) and of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) about proving computations that call an oracle.

## Lean

[The Lean files](../../lean/sets/blind-set-digests/) check deterministic steps of the proofs, without games or probabilities. Given the extracted lists and $`n<q`$, `table_sound` proves the core of Theorem 1: an accepted certified edge is what its history says, or one of the differences compared along the history has empty tables, as in Lemma 2, or has tables that solve SIS at radius $n\sqrt{2w}$. True histories that follow the rules within the capacity are accepted (`acc_of_good`). Lemma 1 is `inv`, `chain` and `balanced`, the step in Lemma 5 that shows the words reduced is `reduced_or_sis` for the table digest, and Lemma 6 is `DoublingResidue.identity` and `doubling_norm_any`. Given the petals, the swaps and the ball of Lemma 7 are `PetalSwapBall.fibre` and `PetalSwapBall.ball`. The indexed digest and its point openings are not modeled.
