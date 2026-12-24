# A lattice merge that forgets its inputs

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, [anyone can merge proofs and take them apart](../../goals.md#r26), at any depth, by folding over curves. How much of that can Module-SIS do, with a security proof that holds at every depth? Ordinary recursion has each circuit compute the Fiat–Shamir hash of the step before. That leaves the random-oracle model, so [extraction is usually assumed](../../07-recursion.md).

Here no circuit computes the oracle. A merge proof, one *node* of a merge graph, has a *body* of 455 kB. Anyone who holds two such proofs can make a parent with a body of the same size, and throw both old bodies away. Every node also proves two statements of its own, of 128 bytes each. Besides these, it leaves about 113 bytes on chain, from which validators derive its challenges themselves.

We prove that witnesses can be extracted from any depth, against classical attackers, with a loss that is polynomial in the number of nodes. The polynomial is large, and at our parameters the bound gives only about 50 bits at depth 20, or about 43 if the extractor must also be faster than a search of $2^{128}$ steps for a witness. Our statements are toys: each claims knowledge of a 256-byte binary preimage under a Module-SIS map. No value flows from child to parent, so this is aggregation of independent statements rather than proof-carrying data.

## The idea

**Twenty columns become six.** A node commits to twenty short vectors $W_j$, its *columns*, as $t_j=AW_j$. It proves some claims about them in three rounds, and ends by sending one random combination $z=\sum c_jW_j$, which must satisfy $Az=\sum c_jt_j$. Its body is $z$ together with its messages. Written in base-64 digits, $z$ fills two columns and the messages fill four. So a parent has room for two children, with eight columns left for checking them. Digits are short, so norms do not grow with depth.

**Validators do the long sums.** The parent must prove that each child passes its check, and the parent's own check must then be no larger than the child's. A node has several thousand claims, batched into one polynomial identity that is tested at a random point $r$. Done naively, evaluating that identity takes at least a step per claim, and proving it takes several claims per step, so each level seems bound to outgrow the one below.

But nearly all of those steps involve only challenges. Suppose that a thousand claims each read one value of a polynomial $W$, and are batched by powers of a challenge $\tau$. With $L_i$ the Lagrange polynomials, they contribute

```math
\big(\tau L_1(r)+\tau^2L_2(r)+\cdots+\tau^{1000}L_{1000}(r)\big)\cdot W(r)
```

to the identity. Validators know $\tau$ and $r$, so they can compute the weight in brackets, and the circuit is left with one multiplication. Long sums over the child's messages cost no gates either, since the parent holds those messages as columns, and its own identity does the adding. That leaves 631 gates. The node has room for 648, so its check fits inside itself.

**Thirty-two bytes tie parent to child.** The parent's gates need the child's weights as inputs, so the parent commits to a *copy* of them. A 14-byte *tag*, which the oracle derives from the child, says which child is meant. An 18-byte *fingerprint*, a random evaluation of the list of weights, shows that the copy is right. Validators compute it from the true weights, the parent's check computes it from the copy, and the two must agree. Nothing else about the child enters the parent's check. So anyone can *cut* a child away, with everything below it, by writing down these 32 bytes in its place.

**Fractions stay small.** Rewinding a prover gives a column only as a fraction, $`(z-z')/(c_j-c'_j)`$. If each level allowed worse fractions than the one above, the bounds would soon pass the modulus. We therefore allow small denominators in a valid body from the start. Each node then tests the norms and the denominators of its children, which puts an extracted child back within the very bounds that its parent met.

**A forgotten body can be decoded.** Rewinding down a tree pays a factor at every level. We avoid that by [keeping one symbol of each child](kept-symbol-merge-node.md). Read the child's body as a polynomial. Its *symbol* is the value at a point drawn with its last challenge, and stays on chain. Rerunning an attacker with fresh points gives a noisy Reed–Solomon codeword, and list decoding recovers the body without extracting any ancestor.

## What we prove

The reduction builds a *solver*, which succeeds if it solves any of five problems (Section A). Four are Module-SIS instances. The fifth is to find $K+1$ inputs with the same value under BLAKE3 cut to 21 bytes, the hash that gives a node's digests. At that length a single collision takes only about $2^{84}$ work, so the proof tolerates up to $K$ inputs per digest.

**Theorem 2 (summary form).** Take the construction of Section C, with challenges sampled exactly from a random oracle, and fix $K,D\ge 1$. An attacker outputs accepted merge graphs, with the bodies of their top nodes. The graphs may have cuts, and may use a node more than once. A deterministic rule names some nodes, and with them their statements. Suppose that at most $D$ nodes carry named statements or lie above them. Let the whole experiment (the attacker, verification, the rule and the bookkeeping of Section E) take time at most $T$ and make at most $Q$ classical queries. Put

```math
k=331{,}776,\qquad\nu=6kK^2D^2,\qquad\Gamma=\nu QT+2Dt_{\mathrm{dec}},
```

where $`t_{\mathrm{dec}}`$ is the time to decode one body. An extractor of expected time $T+(1+2K)\Gamma+2KQT$ finds witnesses for all named statements, except with probability at most

```math
2p^{*}+Q\,(2^{-138.9}\nu+2^{-125}K)+2^{-250}KQ^2+(Q/2^{99.9})^8+2^{-11000}.
```

Here $`p^{*}`$ is the success probability of one solver, of expected time $T+(1+188K+12K^2)\Gamma+t_0$, and $t_0$ does not depend on $\nu$. For one named node at depth at most $D$, the factor of $\Gamma$ is $1+63K+6K^2$.

The number $k$ is the length of a body as a polynomial, and $\nu$ is the number of symbols collected to decode it. With $Q=T$ the solver's time exceeds $\nu T^2$, and that is where the bits go. Suppose that the lattice problems take $2^{160}$ work, that the hash has its generic strength and that decoding takes nearly linear time. Then the bound reaches 1 at 51 to 53 bits for one node at depth 20, and at 43 to 44 bits for all of 4,096 nodes, rounded down. These figures are what the proof guarantees, and are not the costs of attacks. Theorems 1 and 2 are proved on paper, and Lean proves Lemma 4 and single steps of the other proofs, named where they stand.

The $2^{160}$ is the core-SVP estimate for the weaker of our two instances with Euclidean bounds, at block size 548, against 638 for ML-DSA-65. The other two are ternary, and a different measure puts one of them at $2^{146}$, which would cost four to five bits. The extractor is also slow, so if a statement has only 128 bits of hardness, the two figures become at most about 43 and 35. Section F has these calculations.

## What it costs, and where it stops

There are two variants. In the *hashed* variant the parent proves the BLAKE3 calls behind its children's digests. That hash only has to resist multicollisions, so it can sit in a circuit. In the *riding* variant the inputs of those calls ride along on chain, and validators hash them. For [our prototype](../../code/recursion/module-sis-forgetting-merge) we get:

| | Hashed | Riding |
| --- | --: | --: |
| Body, encoded | 455 kB | 418 kB |
| On chain per node of a binary tree, before statements and the tree's shape | 113 bytes | 434 bytes |
| Left on chain by a cut | 32 bytes | 32 bytes |
| Merge, median on one core, without coding or replaying history | 41 ms | 31 ms |
| Validation per node, besides one check of the top body | 0.09 ms | 0.07 ms |

The price of keeping the oracle outside is history. Tachyon keeps no bytes per merge or per cut, while here on-chain bytes and validation both [grow with the number of merges](forgetting-merge-history-law.md). Merging needs no interaction, but a merger who is a stranger to the inputs must first replay their history. At 4,096 nodes [that takes](../../code/recursion/module-sis-forgetting-merge/merge_times.out) 0.3 to 0.4 s.

What we gain over ordinary recursion is the theorem, and not a lower cost. For [a hash-based batch prover](verifier-trace-batch-prover.md) we estimate 8–15 ms for each wallet's proof that it absorbs, over a whole tree, against 31–41 ms for one merge here.

Free cuts have a price too. Nothing is proved about a cut child, and any child may be cut later, so a node cannot accumulate a balance, a nullifier set or an anchor from below. A subtree that is cut away gets no body back and has to be proved again, as does one whose body is lost. Nothing is hidden: the proofs are not zero-knowledge, the graph and its cuts are public, and a cut's tag identifies the removed child to whoever saw it.

Under the hypotheses of Lemma 9, chiefly that the inputs pass the full check of a presented body, completeness is proved for the algebraic checks, and the range tests of Lemma 9 pass with a constant chance at each fresh challenge. The remaining tests, among them the norm bounds on a node's own pages, are argued heuristically, with computed margins (Section D). The prototype checks bodies with floating-point transforms, so the theorem does not cover it as it stands (Section F). The node has no short final proof. [The depth-tolerant merge](depth-tolerant-merge.md) adds one, together with separate proofs for the leaves of the graph (Section G). Those leaves prove only ring-linear statements about bits, with no hash call.

## Related work

Combining openings and cutting the result into digits follows Beullens and Seiler's [LaBRADOR](https://eprint.iacr.org/2022/1341) and Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247). [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) build incrementally verifiable computation from lattice folding. Closest in aim is Chen's [Symphony](https://eprint.iacr.org/2025/1905), which keeps the Fiat–Shamir hash out of circuits by folding many statements at once, to depth two. [Osadnik](https://eprint.iacr.org/2026/1809) and [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/2160) also batch by folding.

Taking public evaluations out of a recursive circuit goes back to Bowe, Grigg and Hopwood's [Halo](https://eprint.iacr.org/2019/1021), and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) develop it further. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) study when security survives depth. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) give a barrier to incremental proofs from a random oracle alone. Our validators read the whole history, which puts us outside their setting.

Elsewhere in these notes, [another Module-SIS merge](module-sis-closed-merge.md) derives its challenges inside the circuit, and [hash-based nodes with encrypted witnesses](keeled-escrow-nodes.md) reach any depth by a different route.

## A. Ring, denominators and hard problems

The extractor will work with fractions, so we need to measure a denominator. We use its norm as an ideal, which in a ring of degree 128 has a useful double life. A denominator of norm $2^{151.3}$ has so many residue classes that a random test will almost never miss it. Yet clearing it contributes only the 128th root of that norm, about 2.3, as a factor in a vector's length. So large denominators can be caught, and the rest can be afforded.

Throughout, $\mathrm{e}$ is Euler's number, and letters introduced inside a lemma, proof or table are local to it.

**The ring.** Let $d=128$ and $R=\mathbb{Z}[X]/(X^d+1)$. Its field of fractions $\mathbb{L}$ has 64 complex *places* $\mathrm{v}$, the embeddings into $\mathbb{C}$ up to conjugation. A star denotes the conjugation $X\mapsto X^{-1}$, and a bar marks a difference of two values, as in $\bar{c}=c-c'$.

For a vector $W$ over $\mathbb{L}$, let $`|W_{\mathrm{v}}|`$ be the Euclidean length of its embedding at $\mathrm{v}$, and $\Vert W\Vert$ the Euclidean norm of all its coefficients. That norm is the quadratic mean over the places, and we also need the geometric mean:

```math
\Vert W\Vert^2=\mathrm{mean}_{\mathrm{v}}|W_{\mathrm{v}}|^2,\qquad\mathrm{gm}(W)=\Big(\prod_{\mathrm{v}}|W_{\mathrm{v}}|^2\Big)^{1/d}\le\Vert W\Vert.
```

For $a\in\mathbb{L}$, $\mathrm{gm}(a)^d=\mathrm{N}(a)$ is the algebraic norm. An ideal $I\ne 0$ has norm $\mathrm{N}I=|R/I|$. The prime $(1-X)$ has norm 2, and every other prime has norm $1\bmod 256$, hence at least 257.

**Denominators.** The *denominator* $`\mathrm{den}\,W`$ is the ideal of all $x\in R$ for which $xW$ is integral. More generally, for an ideal $J\ne 0$, $\mathrm{den}(JW)$ is the ideal of all $x\in R$ for which $xJW$ is integral. We call $W$ *tight* if $`\mathrm{N}(\mathrm{den}\,W)\le\Delta=2^{151.3}`$, and *loose* otherwise. Hermite normal forms decide this without factoring.

**The modulus.** The prime $q=2^{48}-3663$ is $17\bmod 32$, so the primes of $R$ over $q$ have norm $q^{16}$. It is also $1\bmod 1296$, and 2 is not a cube modulo $q$. So $`\mathbb{K}=\mathbb{F}_q[\mathsf{t}]/(\mathsf{t}^3-2)`$ is a field, with $|\mathbb{K}|>2^{143.99}$, and most challenges come from it. Let $`R_{(q)}`$ be the ring of all $x\in\mathbb{L}$ whose denominator is prime to $q$. Reduction $`R_{(q)}\to R_q=R/qR`$ is a ring map, and tight vectors lie over $`R_{(q)}`$ because $`\Delta<q^{16}`$.

The folding challenges come from the set $\mathcal{C}$ of the $2^{137.24}$ ring elements with 34 coefficients $\pm 1$ and the rest 0. A difference $\bar{c}\ne 0$ of two of them has $\Vert\bar{c}\Vert^2\le 136$ and $`\mathrm{N}(\bar{c})\le 136^{64}<q^{16}`$, so it is a unit of $`R_{(q)}`$.

**The hard problems.** Let $m=1296$. The matrices $A\in R_q^{8\times m}$, $`B_2\in R_{251}^{2\times 576}`$ and $`B_3\in R_{251}^{1\times 16}`$ are uniform, and $A'$ is the first three rows of $A$. The hash $h$ is BLAKE3 in its plain mode on 128 bytes, cut to 21 bytes. A *solution* is any one of:

- a nonzero integral kernel vector of $A$, of norm at most $2^{30.0}$;
- one of $A'$, of norm at most $2^{18.4}$;
- one of $B_2$ or of $B_3$, with coefficients in $`\{-1,0,1\}`$;
- $K+1$ distinct inputs with the same value of $h$.

We assume hardness only against the solver that Section E builds. Since $h$ is a fixed function, some program simply holds $K+1$ such inputs. So we follow [Rogaway](https://eprint.iacr.org/2006/281): the solver is an explicit program, built from the attacker. Our figures are for attackers without advice, whose time includes any earlier work on $h$ or on the matrices.

A short fraction with a small denominator behaves much like a short integer. If it vanishes modulo $q$ then it is zero, and if it lies in the kernel of $A$ then so does a short integral vector.

**Lemma 1 (no wrap, clearing).** Let $I\ne 0$ be an ideal.

(a) Let $`x\in R_{(q)}`$ reduce to 0, and let $Ix$ be integral. If $`\mathrm{gm}(x)\,\mathrm{N}I^{1/d}<q`$, then $x=0$.

(b) Let $x\ne 0$ be a vector over $`R_{(q)}`$ with $Ax=0$ modulo $q$ and $Ix$ integral. One exact shortest-vector computation in rank 128 gives a nonzero integral kernel vector of norm at most $`\gamma\,\mathrm{gm}(x)\,\mathrm{N}I^{1/d}`$, where $\gamma=2^{2.04}$. The same holds for $A'$.

*Proof.* (a) For $a\in I$, the element $ax$ is integral and reduces to 0, so the ideal $Ix$ lies in $qR$. If $x\ne 0$, then $\mathrm{N}I\cdot\mathrm{N}(x)\ge q^d$.

(b) For $a\in I$, the vector $ax$ is integral and $A(ax)=0$. The quadratic form $`\Vert ax\Vert^2=\mathrm{mean}_{\mathrm{v}}|x_{\mathrm{v}}|^2|a_{\mathrm{v}}|^2`$ on $R$ has the eigenvalues $`|x_{\mathrm{v}}|^2>0`$, each twice. So the lattice $Ix$ has rank $d$ and covolume $\mathrm{N}I\cdot\mathrm{gm}(x)^d$. [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound on Hermite's constant in this rank is $`\frac{2}{\pi}(65!)^{1/64}<2^{4.07}`$. ∎

[Wang and Fu](https://eprint.iacr.org/2026/1962) also study how to clear an extractor's denominators cheaply.

**The denominator test.** Over the integers, a random combination of fractions with least common denominator $N$ is an integer with probability $1/N$, if the multipliers are uniform modulo $N$. The challenge $\psi$ makes such a test over $R$ with short multipliers. Let $\varrho_s(x)=\exp(-\pi\Vert x\Vert^2/s^2)$, and let $\chi$ be the discrete Gaussian on $R$ with $s=12.7$. Draw $\psi^{(1)}\sim\chi^{16}$ and $\psi^{(2)}\sim\chi^{81}$, and put

```math
\psi W=\sum_{i<m}\psi_{i\bmod 16}^{(1)}\,\psi_{i\bmod 81}^{(2)}\,W_i.
```

So 97 ring elements supply all 1,296 multipliers. The next lemma adapts the denominator part of Lemmas 3, 4, 13 and 14 of [the two-call lattice merge](two-call-lattice-merge.md) to $d=128$.

**Lemma 2 (denominator test).** (a) For a fixed loose $W\in\mathbb{L}^m$, the value $\psi W$ is integral with probability at most $2^{-130.9}$. (b) The event $\Vert\psi^{(1)}\Vert\Vert\psi^{(2)}\Vert>2^{17.4}$ has probability at most $2^{-219}$.

*Proof.* (a) Define $N_0=2^{149.3\ldots}$ by $`s=\frac{1}{2}\sqrt{d}\,N_0^{1/d}`$. Put $`C=\frac{1}{2}\sqrt{2\pi\mathrm{e}}\,\mathrm{e}^{-\pi/4}`$ and $1+\epsilon=1/(1-C^d)$, so that $`\epsilon<2^{-11}`$.

*One multiplier.* We first show that $\chi$ gives each class modulo an ideal $I\ne 0$ probability at most $(1+\epsilon)/\min(\mathrm{N}I,N_0)$. Let $N'=\max(\mathrm{N}I,N_0)$, $`s'=\frac{1}{2}\sqrt{d}\,N^{\prime 1/d}`$ and $\Lambda=s'I^{\vee}$. Poisson summation gives

```math
\varrho_s(I+x)\le\varrho_{s'}(I)=s^{\prime d}\varrho_1(\Lambda)/\mathrm{N}I,\qquad\varrho_s(R)\ge s^d.
```

Since $(s'/s)^d/\mathrm{N}I=1/\min(\mathrm{N}I,N_0)$, it remains to bound $\varrho_1(\Lambda)$ by $1+\epsilon$. The dual $I^{\vee}$ is the conjugate of $I^{-1}$, so its nonzero elements have length at least $\mathrm{N}I^{-1/d}$, and those of $\Lambda$ at least $\sqrt{d}/2$. Take $r^2=\pi/2$. Then $\varrho_1(y)\le\mathrm{e}^{-\pi d(1-r^{-2})/4}\varrho_r(y)$ for nonzero $y\in\Lambda$, and Poisson summation gives $\varrho_r(\Lambda)\le r^d\varrho_1(\Lambda)$. Hence $\varrho_1(\Lambda)-1\le C^d\varrho_1(\Lambda)$.

*One layer.* Let $V$ have rows $V_1,\ldots,V_n$ over $\mathbb{L}$, let $\varphi\sim\chi^n$, and let $J\ne 0$ be an ideal. We claim that $J\varphi^{\top}V$ is integral with probability at most $`(1+\epsilon)^n/\min(\mathrm{N}\,\mathrm{den}(JV),N_0)`$. Put $D_i=\mathrm{den}(J(V_i,\ldots,V_n))$, $`D_{n+1}=R`$ and $`I_i=D_iD_{i+1}^{-1}`$. On the event, $`D_{i+1}J\sum_{l\le i}\varphi_lV_l`$ is integral. Suppose that $\varphi_i$ and $`\varphi'_i`$ both achieve this after the same predecessors. Then $`(\varphi_i-\varphi'_i)D_{i+1}`$ clears $JV_i$ and lies in $`D_{i+1}`$, so it lies in $D_i$. Thus $\varphi_i$ is confined to one class modulo $I_i$. Multiply the probabilities of these classes, and use $\prod\mathrm{N}I_i=\mathrm{N}D_1$.

*Two layers.* As 16 and 81 are coprime, we may read $W$ as a $16\times 81$ matrix. Let $y=\psi^{(1)\top}W$. Given $y$, the value $\psi W$ is integral with probability at most $`(1+\epsilon)^{81}(1/\mathrm{N}\,\mathrm{den}\,y+1/N_0)`$. To average over $y$, we write $`1/\mathrm{N}\,\mathrm{den}\,y`$ as a probability. For each prime $\mathfrak{p}$ dividing $`\mathrm{den}\,W=\prod\mathfrak{p}^{e_{\mathfrak{p}}}`$, draw $`g_{\mathfrak{p}}`$ with $`\Pr[g_{\mathfrak{p}}\ge j]=\mathrm{N}\mathfrak{p}^{-j}`$, and put $`J=\prod\mathfrak{p}^{g_{\mathfrak{p}}}`$. Then $`1/\mathrm{N}\,\mathrm{den}\,y=\Pr_J[Jy\text{ integral}]`$. By the bound for one layer, its mean is at most $(1+\epsilon)^{16}(\Phi_0+1/N_0)$, where

```math
\Phi_0=\mathbb{E}_J\frac{1}{\mathrm{N}\,\mathrm{den}(JW)}=\prod_{\mathfrak{p}}\mathrm{N}\mathfrak{p}^{-e_{\mathfrak{p}}}\big(1+e_{\mathfrak{p}}(1-1/\mathrm{N}\mathfrak{p})\big).
```

*From $\Phi_0$ to $\Delta$.* Let $`\mu=\log_2 257/(\log_2 257-1)<1.14275`$. An odd prime with exponent $e$ contributes a factor of at most $(2/\mathrm{N}\mathfrak{p})^e$ to $\Phi_0$, and $`\mathrm{N}\mathfrak{p}\,(2/\mathrm{N}\mathfrak{p})^{\mu}\le 1`$. At the prime over 2, the function $e-\mu(e-\log_2(1+e/2))$ is concave, and its largest value at an integer is below 1.53. So $`\mathrm{N}(\mathrm{den}\,W)\,\Phi_0^{\mu}\le 2^{1.53}`$, and looseness gives $`\Phi_0<2^{-131}`$. Finally $`(1+\epsilon)^{97}(2^{-131}+2/N_0)<2^{-130.9}`$.

(b) Let $\sigma_0^2=s^2/2\pi$. For $x>1$, Poisson summation gives $`\varrho_{s\sqrt{x}}(\mathbb{Z}^n)\le x^{n/2}\varrho_s(\mathbb{Z}^n)`$. So by Markov's inequality, the squared norm of $n$ coefficients exceeds $xn\sigma_0^2$ with probability at most $(x\mathrm{e}^{1-x})^{n/2}$. Take $x=1.65$ at $n=2048$, and $x=1.27$ at $n=10368$. The two tails are below $2^{-220}$ and $2^{-231}$, and outside them the product of the norms is below $2^{17.39}$. ∎

Decoding will return a body only modulo $q$. A form of rational reconstruction recovers the fractions themselves.

**Lemma 3 (lift).** Let $\beta=2^{17.68}$. A tight $W$ with $\Vert W\Vert\le\beta$ can be computed from $W\bmod q$, by one slide reduction of block size 32 in rank 256 per entry. In particular it is determined by $W\bmod q$.

*Proof.* Let $w$ be the reduction of $W_i$. The lattice of all $(\beta a,y)$ with $a,y\in R$ and $y\equiv aw$ modulo $q$ has covolume $(\beta q)^{128}$. [Gama and Nguyen](https://doi.org/10.1145/1374376.1374408)'s slide reduction has Hermite factor at most $2^{9.76}$ here (see [Micciancio and Walter](https://eprint.iacr.org/2015/1123)). So it finds a nonzero vector of norm $\eta\le 2^{9.76}\sqrt{\beta q}\le 2^{42.6}$, and $a\ne 0$ because $`\eta<q`$. The element $x=aW_i-y$ reduces to 0 and is cleared by $`\mathrm{den}\,W`$. By Cauchy–Schwarz,

```math
|x_{\mathrm{v}}|^2\le(\beta^2|a_{\mathrm{v}}|^2+|y_{\mathrm{v}}|^2)(1+|W_{\mathrm{v}}|^2/\beta^2).
```

So $\mathrm{gm}(x)\le\sqrt{2}\eta\le 2^{43.1}$, while $q/\Delta^{1/d}>2^{46.8}$. Lemma 1(a) gives $W_i=y/a$. ∎

## B. Lanes, pages and the sum functional

Every claim of a node will say that some product of polynomials has a given sum over a subgroup. Here we turn columns into polynomials, and find weights that read long inner products out of them but take only a few gates to evaluate. [Ràfols and Zapico](https://eprint.iacr.org/2021/590), [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2024/1972) and [Eagen and Gabizon](https://eprint.iacr.org/2025/385) use related identities for inner products.

Let $`\mathbb{H}=\langle\omega\rangle\subset\mathbb{F}_q^{*}`$ have order $m$, and let $`\mathbb{H}_n`$ be its subgroup of order $n$. The Lagrange polynomials of $`\mathbb{H}_n`$ are $L_u^{(n)}$, indexed by the powers of $\omega^{m/n}$, and $L_i=L_i^{(m)}$.

**Lanes.** A *column* is a vector $W\in R_q^m$. Picture it as a table of 1,296 *rows* $W_i$, each with 128 coefficients, the *cells*. *Lane* $`l<128`$ runs down that table. It is the polynomial $W^{[l]}(Y)$ of degree below $m$ whose value at $\omega^i$ is coefficient $l$ of $W_i$. For $r,b\in\mathbb{K}$ we can collapse the table in either direction:

```math
W(r)=\sum_iL_i(r)W_i\in R_q\otimes\mathbb{K},\qquad W\langle b\rangle=\sum_lb^lW^{[l]}\in\mathbb{K}[Y].
```

For a single ring element $w$, we write $w(b)$ for its coefficient polynomial at $b$.

Cells must be small, so a 48-bit value is spread over eight base-64 digits. *Field lane* $`a<16`$ puts them back together, as $`F_a=\sum_{j<8}64^jW^{[8a+j]}`$. Three field lanes make a $\mathbb{K}$-*lane*, $`F_a+\mathsf{t}F_{a+1}+\mathsf{t}^2F_{a+2}`$.

**Pages.** A *page* is a column that holds messages, mostly as coefficients of its field lanes. For $n\mid m$ and $g\in\mathbb{H}$, the *coefficients* of $F_a$ on the coset $`g\mathbb{H}_n`$ are $`\alpha_j=\frac{1}{n}\sum_{x\in g\mathbb{H}_n}x^{-j-1}F_a(x)`$, for $`j<n`$.

**Two weights in closed form.** Evaluating a message at a point $b$ means taking $\sum b^j\alpha_j$, and the weight that reads this from a lane is a geometric series. Data stored as values are read by a Lagrange kernel. For $b,e,v\in\mathbb{K}$, a stride $\iota$ and $Z=Y/g$, put

```math
\mathrm{geo}_{n,\iota}(b,e)=\frac{eY^{-\iota n}-1}{bY^{-\iota}-1},\qquad\mathrm{ker}_{n,g}(v,e)=\frac{g^n}{m}\cdot\frac{Y^m-1}{Y^n-g^n}\Big(1+\frac{vZ^n-eZ}{Z-v}\Big).
```

The second argument is meant to be the $`n`$th power of the first, and then the divisions are exact. But the prover will supply both, and a false pair leaves a pole. So we extend summation to rational functions. For $\rho\in\mathbb{K}(Y)$, let $\Sigma(\rho)$ be the sum, over $x\in\mathbb{H}$, of the constant coefficient of the Laurent expansion of $\rho$ at $x$.

**Lemma 4 (reading by sums).**

(a) $F_a(x)=\sum_j\alpha_jx^{j+1}$ on $`g\mathbb{H}_n`$, so values and coefficients are in bijection. For any weights $\varphi_j$, the function $\mathrm{wt}=\frac{1}{m}\cdot\frac{Y^m-1}{Y^n-g^n}\sum_j\varphi_jY^{n-1-j}$ is a polynomial of degree below $m$, and $\Sigma(\mathrm{wt}\cdot F_a)=\sum_j\varphi_j\alpha_j$. For $n=m$ it is $\frac{1}{m}\sum_j\varphi_jY^{m-1-j}$.

(b) $`\mathrm{geo}_{n,\iota}(b,b^n)=\sum_{i<n}b^iY^{-\iota i}`$.

(c) $`\mathrm{ker}_{n,g}(v,v^n)`$ is a polynomial of degree below $m$ in $Y$ and below $n$ in $v$. Its value is $L_u^{(n)}(v)$ at $g\omega^{um/n}$, and 0 elsewhere on $\mathbb{H}$.

(d) $\Sigma$ is $\mathbb{K}$-linear, and equals $`\sum_{x\in\mathbb{H}}\rho(x)`$ on polynomials. For a polynomial $f$ of degree below $3m$, it is $`m(f_0+f_m+f_{2m})`$.

*Proof.* (a) The sum $`\sum_{x\in g\mathbb{H}_n}x^{i-j}`$ is $n$ for $i=j$ and 0 for $`0<|i-j|<n`$. Since $g^m=1$, the quotient in $\mathrm{wt}$ is a polynomial of degree $m-n$. It is $m/(ng^n)$ on $`g\mathbb{H}_n`$ and 0 elsewhere on $\mathbb{H}$, so $\mathrm{wt}(x)=\frac{1}{n}\sum_j\varphi_jx^{-j-1}$ on the coset. (b) This is the geometric sum. (c) The product of the first two factors is $1/n$ on $`g\mathbb{H}_n`$ and 0 elsewhere on $\mathbb{H}$. The bracket is $`1+\sum_{0<j<n}v^jZ^{n-j}`$, which at $`Z=\eta\in\mathbb{H}_n`$ is $`\sum_{j<n}(v/\eta)^j=nL_{\eta}(v)`$. (d) Laurent coefficients are linear, and $\sum_xx^j$ is $m$ if $m\mid j$ and 0 otherwise. ∎

[Lean](../../lean/recursion/module-sis-forgetting-merge) proves the lemma over any field with a primitive $`m`$th root of unity: (a) as `Pages.values_of_coef`, `coef_of_values`, `weight_poly`, `read_coset` and `read_all`, (b) as `Pages.geo_eq`, (c) as `Pages.ker_poly` and `ker_values`, and (d) as `SubgroupSumTest.Sig_add`, `Sig_C_mul`, `Sig_poly` and `Sig_three`. It also proves that $q$ is prime, and that $\mathbb{K}$ is a field of $q^3$ elements with such a root for $m=1296$ (`MergeField.modulus`, `card_field`, `ω_primitive`).

## C. Construction

We first describe a node from the outside: what it sends, how it is linked to its children and when it is valid. Then come the claims by which it proves its children valid. The arithmetic circuit inside the check is called the *program*, and a prime marks a value of a child.

The text gives the hashed variant, which has $P=20$ columns. The riding variant has $P=16$, and its differences are marked "riding". An identifier $\mathrm{id}$ fixes the variant, all parameters, the matrices and the program.

### Columns

A node has columns $`W_0,\ldots,W_{P-1}`$ and two *slots* $`\ell\in\{0,1\}`$, one for each child. Each slot also carries a *payload*, our toy statement. It is a vector $`x_{\ell}\in[0,250]^{128}`$, and its witness is a binary $w\in R^{16}$ with $`B_3w=x_{\ell}`$ modulo 251. A slot owns eight columns:

- two *planes* $Z_0,Z_1$, the digits of the child's response $Z=Z_0+64Z_1$;
- the child's four pages $`M'_a,M'_b,M'_2,M'_3`$;
- a bit column $\mathsf{B}$, with the payload's witness and the bits that the child's digests and range checks need;
- a wire column $\mathsf{U}$, with $\mathbb{K}$-lanes $\mathsf{a},\mathsf{b},\mathsf{c}$ for the wires of the child's program, a $\mathbb{K}$-lane $\mathsf{I}$ for its inputs, and three field lanes of quotients.

The first six hold the child's body. They are *gated*, meaning that the node proves a bound $S_j$ on each squared norm. That bound is $S^{(1)}=60md$ for $Z_1$ and $S^{(0)}=65\cdot 10^6$ for the others, so that $\Vert Z\Vert\le\sqrt{S^{(0)}}+64\sqrt{S^{(1)}}\le\beta$.

Columns 16 to 19 hold traces of BLAKE3 (riding: none). There are also two public columns, the *tables* $T_0,T_1\in R^m$. Their rows 0 to 575 hold the two rows of $B_2$, centered, and rows 576 to 639 of $T_0$ hold $B_3$ four times.

### Three rounds

A *claim* consists of a *term* in $\mathbb{K}(Y)$, built from the columns, a *constant* and an exponent $e$. It asserts that $\Sigma(\text{term})=\text{constant}$. We batch all the claims as

```math
\Phi=\sum\tau^e\,\text{term},\qquad C_0=\sum\tau^e\,\text{constant}.
```

The prover sends $\Phi$ whole. The verifier reads off its sum, and tests it against the columns at one point.

1. The prover sends the commitments $t_j=AW_j$. For each gated column it sends the autocorrelations $`g_j\in\mathbb{F}_q^{128}`$, where $`g_{j,n}=\sum_{i,l}W_{j,i,l}W_{j,i,l+n}`$, so that $`g_{j,0}`$ is the squared norm. For each slot it sends a vector $\mathsf{X}^{(\ell)}\in\mathbb{K}^{25}$ and 324 *copy rows*, which repeat values of the child as described below. The challenge is $\rho_1=(\tau,\xi,\sigma,\nu_0,\kappa,\psi)$, whose first five parts are uniform in $\mathbb{K}$.
2. The prover sends $f\in\mathbb{K}[Y]$ of degree below $3m$, which should be $\Phi$. The challenge is $\rho_2=(r,\theta)\in\mathbb{K}^2$.
3. The prover sends $y_j=W_j(r)$ and $v_j=\psi W_j$ for every column, and $y_n^T=T_n(r)$ for both tables. The challenge is $\rho_3=c\in\mathcal{C}^P$, whose *blocks* $c_j$ are independent. With it comes a point $a\in\mathbb{K}$.

The *response* is $z=\sum_jc_jW_j$.

Among the challenges, $\xi$ is the point at which equations over the ring are tested, and $\sigma$ separates equations within a claim. The tests that must hold in every cell are batched over rows by $\kappa$ and over lanes by $\nu_0$. A challenge is *degenerate* if $\xi=0$, if $\nu_0$ or $\kappa$ lies in $\mathbb{H}$, if $`r\in\mathbb{H}\cup\{0,\kappa\}`$, or if $\psi$ has the event of Lemma 2(b).

A parent will commit to these messages, so we define them as readings modulo $q$ of four pages:

- $M_a$ holds $`t_0,\ldots,t_{15}`$, all $g_j$ and both $\mathsf{X}^{(\ell)}$, as coefficients on $\mathbb{H}$ at fixed disjoint positions.
- $M_b$ holds $`t_{16},\ldots,t_{19}`$, as coefficients on $`\omega\mathbb{H}_{648}`$. Its rows $2\ell+4u$, for $`u<324`$, are the copy rows of slot $\ell$.
- $M_2$ holds $f$, and $M_3$ holds all $y_j$, $v_j$ and $y_n^T$.

An element of $\mathbb{K}$ takes three coefficients. The other positions are *padding*, and hold nonces. An honest prover's cells are balanced base-64 digits. We write $m_1=(M_a,M_b)$, $m_2=M_2$ and $m_3=M_3$. A *body* is a tuple $o=(m_1,m_2,m_3,z)$ over $\mathbb{L}$, so it may hold fractions.

### Digests and challenges

Proving BLAKE3 is expensive, while Module-SIS maps are linear. So three such maps shrink a round's messages to 128 bytes before $h$ sees them. [Dao et al.](https://eprint.iacr.org/2026/1983) compress commitments to 128 bytes in the same way, by committing twice more to their bits. For a page $M$, write $p=A'M$ as 384 words of 48 bits, each in $[0,q)$. Their bits fill 144 binary ring elements. For round $n$, let $o_n\in[0,250]^{256}$ be $B_2$ applied to these bits for all pages of the rounds up to $n$, padded with zeros. Then

```math
e_n=B_3\,\mathrm{bits}(o_n)\in[0,250]^{128},\qquad d_n=h(e_n).
```

Challenges come from a random oracle $G$, which in the prototype is SHAKE256 with a domain byte. The three *node queries* are

```math
q_1=(\mathrm{id},x_0,x_1,\mathrm{tg}_0,\mathrm{tg}_1,d_1),\qquad q_2=(q_1,d_2),\qquad q_3=(q_2,\mathrm{fp}_0,\mathrm{fp}_1,d_3),
```

where $`\mathrm{tg}_{\ell}`$ is the 112-bit tag of slot $\ell$ and $`\mathrm{fp}_{\ell}\in\mathbb{K}`$ is its fingerprint. We identify a node with its $q_3$. Its *record* $\mathrm{rec}$ is $q_3$ together with $\rho_1,\rho_2,\rho_3$.

### Linking a child to its parent

Reduce a body modulo $q$, and pack its lanes into one polynomial:

```math
P_o(Y)=\sum_{l<128}\Big[Y^{ml}\big(z^{[l]}+\mathsf{t}M_a^{[l]}+\mathsf{t}^2M_b^{[l]}\big)+Y^{m(128+l)}\big(M_2^{[l]}+\mathsf{t}M_3^{[l]}\big)\Big].
```

It has degree below $k=256m$ and determines the reduced cells. Its coefficient vector is the *word* of $o$, and $P_o(a)$ is the symbol.

To take a node as a child, a merger makes a *link query* $\zeta=(q_3,s)$, where $s\in\mathbb{K}$ should be the symbol (riding: the query also holds $e_1,e_2,e_3$). The answer is the tag and a uniform $u\in\mathbb{K}$. In $q_2$, $q_3$ and $\zeta$, the preceding query is represented by a 256-bit *chain block* from its answer.

The link query determines everything that the parent must copy. Part of that is the node's *bases*, the points at which its messages or its body get evaluated, with the powers that $\mathrm{geo}$ and $\mathrm{ker}$ need, and $u$:

| $n$ | 0, 1 | 2, 3 | 4, 5, 6 | 7 | 8, 9 | 10, 11 | 12 | 13, 14, 15 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`\mathsf{b}_n`$ | $\xi,\xi^{128}$ | $\xi^{-1},\xi^{-128}$ | $\sigma,\sigma^8,\sigma^3$ | $\xi^{25}$ | $r,r^m$ | $\nu_0,\nu_0^{324}$ | $r^{16}$ | $a,a^m,a^{128m}$ | $u$ |

Eight more bases come from the node's own messages: $`\mathsf{b}_{17},\ldots,\mathsf{b}_{24}`$ are entries $0,1,14,15$ of $\mathsf{X}^{(0)}$ and then of $\mathsf{X}^{(1)}$. A parent's $\mathsf{X}^{(\ell)}$ should list all 25 bases of its child.

The weights that validators compute from $\mathrm{rec}$ for the program are the node's *own values*. The *entry* of a link query is the pair $E(\zeta)=(I,\mathrm{cp})$, with zeros in all unused positions:

- $I\in\mathbb{K}^m$ lists, at fixed positions, $`\mathsf{b}_0,\ldots,\mathsf{b}_{16}`$, the constant 1, $s$ and the own values.
- $\mathrm{cp}\in R^{324}$ lists $\psi^{(2)}$ at the positions $4n$. At other fixed positions it lists $\psi^{(1)}$ and $c$, and three rows with the bytes of $d_1,d_2,d_3$ (riding: of $e_1,e_2,e_3$), with 128 subtracted from each byte.

The fingerprint of such a pair, under a parent's challenges, is

```math
\mathrm{FP}(I,\mathrm{cp})=\sum_iL_i(r)I_i+\theta\sum_uL_u^{(324)}(\nu_0)\,\mathrm{cp}_u(\xi).
```

The *copy* of slot $\ell$ is the parent's version of the entry: the values of its lane $\mathsf{I}$ on $\mathbb{H}$, paired with its copy rows. The entry holds $u$ so that a fresh link query has a uniform fingerprint even when the parent's challenges are already known, provided that they are not degenerate.

### Valid bodies

The program computes four kinds of value, all of which should be zero:

- (V1) $`\mathsf{X}_0^{128}-\mathsf{X}_1`$ and $`\mathsf{X}_{14}^{128}-\mathsf{X}_{15}`$, for each slot.
- (V2) $`\mathsf{I}(r)+\theta\cdot(\text{coset-324 site})-\mathrm{fp}_{\ell}`$, for each slot. The site, defined below, is the second sum of $\mathrm{FP}$ on the copy rows, so this compares the copy's fingerprint with the one in $q_3$.
- (V3) $`m(f_0+f_m+f_{2m})-C_0`$, which tests the sum of $f$.
- (V4) $f(r)-\Phi(r)$, with the columns' values at $r$ taken from $m_3$.

Since $\Phi$ has $\mathrm{geo}$ and $\mathrm{ker}$ factors in the prover's $\mathsf{X}$, computing (V4) means dividing by values of $`\mathsf{X}_{\beta}Y^{-\iota}-1`$ and $`Y/g-\mathsf{X}_v`$. We call these the *divisors*.

A body $o$ is *valid* for $\mathrm{rec}$ if five conditions hold.

- (K1) *Size.* The pages and $z$ are tight, each page has squared norm at most $S^{(0)}$, and $\Vert z\Vert\le\beta$.
- (K2) *Digests.* $h(e_n)=d_n$ for $n=1,2,3$. Every 48-bit word of every $p$ has a zero among its top 16 bits (riding: 32), which is how a parent shows that the word is below $q$.
- (K3) *Ranges.* Put $`\hat{g}_{j,0}=g_{j,0}`$ and $`\hat{g}_{j,n}=g_{j,n}-g_{j,128-n}`$ for $`0<n<64`$. These 64 values, centered, lie in $[-2^{26},2^{26})$, and $`g_{j,0}\le S_j`$. In each slot, the centered coefficients of $`v_{Z_0}+64v_{Z_1}`$ lie in $[-2^{29},2^{29})$, and those of each page column's $v_j$ in $[-2^{25},2^{25})$.
- (K4) *Folding.* Modulo $q$, we have $Az=\sum c_jt_j$, $z(r)=\sum c_jy_j$, $\psi z=\sum c_jv_j$ and $y_n^T=T_n(r)$.
- (K5) *The program.* (V1) to (V3) are zero, and either (V4) is zero or a divisor vanishes at $r$.

Validity does not read $a$, $s$ or $u$, and it does not call $G$. A body *fits* $\zeta=(q_3,s)$ if it is valid for the record and $P_o(a)=s$.

Validity is what the extractor will deliver. Of a body that is actually presented we ask more, so that it can be merged again. The *decider* accepts a valid body that is integral, has canonical digits and padding, and has no vanishing divisor. It also requires that the balanced planes of $z$ lie within $S^{(0)}$ and $S^{(1)}$, that $`\Vert z\Vert_{\infty}<8000`$, that the copy rows' cells have size at most 128, and that the quotients $\mathsf{q},\mathsf{q}'$ that a parent will need in claims 11–19 below are in range.

### Verifying, merging and cutting

An *object* is a finite acyclic graph of presented nodes. For each it keeps $x_0,x_1$ and $d_1,d_2,d_3$ (riding: $e_1,e_2,e_3$). A slot is either *active*, and holds a child and $s$, or *cut*, and holds $`(\mathrm{tg}_{\ell},\mathrm{fp}_{\ell})`$. Nodes without a parent are *tops*, and come with bodies.

**Verify** refuses bytes of $`x_{\ell}`$ or $e_n$ above 250, and field values above $q-1$. It derives the records from the bottom up. For an active slot it makes the link query $\zeta$, takes its tag and sets $`\mathrm{fp}_{\ell}=\mathrm{FP}(E(\zeta))`$. It runs the decider at the tops (riding: Verify computes $d_n=h(e_n)$, and the decider compares the $e_n$).

**Merge** derives both children's records and sets each $s=P_o(a)$. It fills the columns and runs the three rounds with $f=\Phi$. If a range or norm test fails, it retries the round with the next nonce. An empty slot takes a fixed dummy body, whose record has $\tau=0$, $c=0$ and $\psi=0$, and is cut from birth.

**Cut** replaces an active slot by its tag and fingerprint. All remaining queries and checks are unchanged, so Verify still accepts. A payload can be cut only with its node.

### The claims

The claims of a slot serve to show that its first six columns fit the child's link query, and that its payload has a witness. The table lists them by exponent. Slot 1 adds 4096 to $e$, except that claim 56 and the claims from 8193 upward are shared.

Each equation becomes a claim by writing its values as sums over $\mathbb{H}$. A child's message, such as $`t'_j`$, is read from the slot's pages with weights as in Lemma 4(a), while $c'$ and $\psi'$ are copy rows. Row $i$ of a column $W$ is read as $L_iW\langle\xi\rangle$, a cell of a $\mathbb{K}$-lane as $L_i$ times the lane, and a product with $B_2$ or $B_3$ as $(\sum L_i)T_n\langle\xi\rangle\mathsf{B}\langle\xi\rangle$. Values that the node's own $m_1$ and statements $x=(x_0,x_1)$ give directly are constants. These include its commitments, its $g_j$, $\mathsf{X}$ and the copied digests.

We write $`[\,\cdot\,]_n`$ for $`\sum_{j<n}2^j\mathsf{B}_{i+j}`$, on $n$ rows of $\mathsf{B}$ reserved for that value, and $\mathbf{1}=\sum_lX^l$. The cells of $\mathsf{I}$ for $s$ and 1 are $`\mathsf{I}_s`$ and $`\mathsf{I}_{\mathrm{one}}`$. A numerical offset in a slot's claim is either a constant or is multiplied by $`\mathsf{I}_{\mathrm{one}}`$.

An equation marked $\equiv$ holds in the ring. It is evaluated at $X=\xi$, after adding a quotient from $\mathsf{U}$ times $\xi^{128}+1$. Several equations under one exponent get distinct powers of $\sigma$ or $\xi$. Under $\equiv$ they are separated by $\sigma$ only, with one quotient per power.

| $e$ | For | Claim |
| --- | --- | --- |
| 1 | (K4) | $`\sum_jc'_jt'_j\equiv t_{Z_0}+64t_{Z_1}`$, in 8 rows |
| 2 | (K4) | $`\mathrm{ker}_{m,1}(\mathsf{X}_8,\mathsf{X}_9)Z\langle\xi\rangle\equiv\sum_jc'_jy'_j`$ |
| 3 | (K4) | $`\big(\sum L_n^{(16)}(Y^{81})\psi_n^{\prime(1)}\big)\big(\sum L_n^{(81)}(Y^{16})\psi_n^{\prime(2)}\big)Z\langle\xi\rangle\equiv\sum_jc'_jv'_j`$ |
| 4, 5 | (K4) | $`\mathrm{ker}_{m,1}(\mathsf{X}_8,\mathsf{X}_9)T_n\langle\xi\rangle=y_n^{\prime T}(\xi)`$ |
| 6 | symbol | $`\mathrm{ker}_{m,1}(\mathsf{X}_{13},\mathsf{X}_{14})\,(Z+\mathsf{t}M'_a+\mathsf{t}^2M'_b+\mathsf{X}_{15}(M'_2+\mathsf{t}M'_3))\langle\mathsf{X}_{14}\rangle=\mathsf{I}_s`$ |
| 7–10 | (K2) | $`[p]_{48}`$ equals rows 0 to 2 of the commitment to each page column |
| 11–16 | (K2) | $`B_2\,\mathrm{bits}(p)\equiv[o_n]_8+251([\mathsf{q}]_{10}-512\cdot\mathbf{1})`$ |
| 17–19 | (K2) | $`B_3\,\mathrm{bits}(o_n)\equiv e_n+251([\mathsf{q}'_n]_8-128\cdot\mathbf{1})`$, with $e_n$ from the message lanes of the slot's hash calls (riding: from the copy) |
| 20 | payload | $`B_3w\equiv x_{\ell}+251([\mathsf{q}'']_8-128\cdot\mathbf{1})`$, with $w$ on 16 rows of $\mathsf{B}$ |
| 21–26 | (K3) | $`\hat{g}'_{j,n}+2^{26}=[\,\cdot\,]_{27}`$, for $`n<64`$ |
| 27–38 | (K3) | $`S_j-g'_{j,0}`$ is the number whose 27 bits lie on one row of $\mathsf{B}$ |
| 39–48 | (K3) | $`v'_{Z_0}+64v'_{Z_1}+2^{29}\mathbf{1}=[\,\cdot\,]_{30}`$, and $`v'_j+2^{25}\mathbf{1}=[\,\cdot\,]_{26}`$ for pages |
| 49–54 | (K1) | $`W_j\langle\xi\rangle W_j\langle 1/\xi\rangle=g_j(\xi)+g_j(1/\xi)-g_{j,0}`$, for gated $j$ |
| 55 | (K5) | $`\mathsf{X}_n`$ equals the cell of $\mathsf{I}$ for $`\mathsf{b}_n`$ if $n\le 16$, and the value read from $`M'_a`$ if $n\ge 17$ |
| 56 | bits | $`\mathrm{ker}_{m,1}(\kappa,\kappa^m)\sum_uL_u^{(n_Q)}(\nu_0)\,[\lambda_u(\lambda_u-1)+\sigma(2\lambda_u\lambda'_u-\lambda_u-\lambda'_u+\lambda''_u)]=0`$ |
| 57 | (K5) | $\big(\sum L_i(\kappa)L_i\big)(\mathsf{ab}-\mathsf{c})=0$, summed over odd $i$ (riding: all $i$) |
| 58–60 | (K2) | 21 output bytes of the slot's $`n`$th pair of hash calls, minus 128, equal the digest row of the copy (riding: none) |
| 61 | (K2) | $`[o_n]_8+[\,\cdot\,]_8=250\cdot\mathbf{1}`$, and the top 16 bit rows of each $p$ plus $`[\,\cdot\,]_4`$ give $15\cdot\mathbf{1}$ (riding: 32 rows, $`[\,\cdot\,]_5`$ and 31) |
| 62 | offsets | $`\mathsf{I}_{\mathrm{one}}=1`$ |
| 63 | (K2) | claims 17–19 with $`250\cdot\mathbf{1}-[\,\cdot\,]_8`$ in place of $e_n$, and the same $`\mathsf{q}'_n`$ (riding: none) |
| 64 up | (K5) | one per wiring equation of the program |
| 8193–8436 | (K2) | the 244 word equations of BLAKE3, with weight $\sigma^u$ on call $u$ (riding: none) |

In claim 56, $n_Q=648$ (riding: 324), and $\lambda_u$ runs over the 256 lanes of the two bit columns and the hash lanes that are tested as bits. The part with $\sigma$ is present only for an *XOR triple*, three hash lanes that should satisfy $`\lambda''_u=\lambda_u\oplus\lambda'_u`$.

**Hash lanes.** Two children have six digests, of two compressions each. Call $`u<12`$ uses rows $32u$ to $32u+31$ of the hash columns. A 32-bit word is stored as a lane with an offset $o$, and has the value $`\sum_i2^i\,\mathrm{cell}(32u+(i+o\bmod 32))`$. So a rotation only changes the offset.

There are 11 carry lanes, 16 message lanes and 12 state lanes, all tested as bits. Twelve word equations set the state, with its counter, length and flags, from the initial value, or for odd $u$ from the output of call $u-1$. A compression then has 224 steps of the form $`a\gets a+b\,(+\text{message word})`$, $d\gets(d\oplus a)\ggg n$, and each step takes two new lanes. The first, $\lambda$, has the offset of $d$ and is tested as bits. It satisfies the word equation $`\lambda+2^{32}\mathrm{carry}=a+b\,(+\text{word})`$, on one or two reserved carry cells. The second, $\lambda''$, forms an XOR triple with $\lambda$ and the lane of $d$, and is read at that offset plus $n$. The output comes from eight realigned copies, tested as bits, with one word equation and one XOR triple each.

### The program

It remains to prove the child's (K5). Validators have removed the long sums over challenges, but the program also needs long sums over messages, such as $f(r)$ or $y_j(\xi)$. We call a value that the program reads from a node's own pages a *site*. Whoever holds the body computes it directly, and gets its *native value*. A parent spends no gates on that sum. It has the child's pages as columns, so it writes the site as $\Sigma$ of a *lifted term*, and lets its own sum test do the adding.

In the table, native values use the node's own bases and pages. Lifted terms belong to a slot of its parent, where $\mathsf{X}=\mathsf{X}^{(\ell)}$ stands for the bases, and the lanes are those of $M'$ and $\mathsf{U}$.

| Kind | Native value | Lifted term |
| --- | --- | --- |
| fixed | $\sum\varphi_j\alpha_j$, for constant $\varphi$ | $\frac{1}{m}\sum\varphi_jY^{m-1-j}F_a$ |
| geometric | $`\sum_{i<n}\mathsf{b}_{\beta}^i\,\alpha_{o+i}`$ | $`\frac{1}{m}Y^{m-1-o}\mathrm{geo}_{n,1}(\mathsf{X}_{\beta},\mathsf{X}_{\epsilon})F_a`$ |
| geometric, over $\mathbb{K}$ | $`\sum_{i<n,j<3}\mathsf{b}_{\beta}^i\mathsf{t}^j\alpha_{o+3i+j}`$ | the geometric term at stride 3, times $1+\mathsf{t}/Y+\mathsf{t}^2/Y^2$ |
| geometric, in $`n'\in\{8,3\}`$ rows | $`\sum\mathsf{b}_4^{i'}\mathsf{b}_0^i\alpha_{128i'+i}`$ | the geometric term, times $`\mathrm{geo}_{n',128}(\mathsf{X}_4,\mathsf{X}_5\text{ or }\mathsf{X}_6)`$ |
| row | $`M_{b,i}(\mathsf{b}_0)`$ | $`L_i\,M'_b\langle\mathsf{X}_0\rangle`$ |
| coset 324 | $`\sum L_u^{(324)}(\mathsf{b}_{10})M_{b,2\ell'+4u}(\mathsf{b}_0)`$ | $`\mathrm{ker}_{324,\omega^{2\ell'}}(\mathsf{X}_{10},\mathsf{X}_{11})M'_b\langle\mathsf{X}_0\rangle`$ |
| coset 81 | $`\sum L_u^{(81)}(\mathsf{b}_{12})M_{b,2\ell'+16u}(\mathsf{b}_0)`$ | $`\mathrm{ker}_{81,\omega^{2\ell'}}(\mathsf{X}_{12},\mathsf{X}_9)M'_b\langle\mathsf{X}_0\rangle`$ |
| quadratic | $`\sum L_u^{(n_Q)}(\mathsf{b}_{10})\mathsf{A}_u(\mathsf{A}_u-1+2\mathsf{b}_4\mathsf{B}_u)`$ | $`\mathrm{ker}_{n_Q,1}(\mathsf{X}_{10},\mathsf{X}_Q)\,\mathsf{a}(\mathsf{a}-1+2\mathsf{X}_4\mathsf{b})`$ |
| bilinear | $`\sum(I_{2u}\mathsf{A}_u+\mathsf{C}_u\mathsf{B}_u)`$ | $\frac{1}{2}(Y^{648}+1)(\mathsf{Ia}+\mathsf{cb})$ |

For geometric sites, the triples $(\beta,\epsilon,n)$ are $(0,1,128)$ and $(2,3,128)$ at strides 1 and 3, and $(8,9,m)$ at stride 1. At stride 3 there are also $(0,7,25)$, $(17,18,128)$, $(19,20,128)$, $(21,22,128)$ and $(23,24,128)$. Every site lies inside coefficients 0 to $m-1$.

The last two kinds evaluate the tests on the bit and hash lanes, of which there are hundreds. Each $`\mathsf{A}_u`$ and $`\mathsf{B}_u`$ is a fixed coefficient of the $y_j$ of a bit or hash column, or 0. Each $`\mathsf{C}_u`$ is a fixed entry of $I$, or 0, and $`\mathsf{X}_Q=\mathsf{X}_{11}^2`$ (riding: $`\mathsf{X}_Q=\mathsf{X}_{11}`$, with no $`\mathsf{B}_u`$ and no bilinear site).

**Gates.** The program is a list of gates over $\mathbb{K}$ that computes (V1) to (V4). A gate is a product or a quotient, and its operands are linear in entries of $I$, sites and earlier outputs. Every value of a lane at $r$ is a site on $y_j$ or $y_n^T$. Every factor that depends only on $\mathrm{rec}$, including $\theta$ and $`\mathrm{fp}_{\ell}`$, is an own value. A weight in a claim's term is an *own weight* if it is a polynomial in $Y$ fixed by $\mathrm{rec}$ alone, with no dependence on $\mathsf{X}$ or the copy. Its value at $r$ is such a factor. Lifted terms on one lane of a page with the same $\mathrm{geo}$ factor form a *group*, and share one own value. Each $\mathrm{geo}$ or $\mathrm{ker}$ factor in $\mathsf{X}$ takes at most two products and one quotient by its divisor, and factors share the gates that they have in common.

**Wiring.** In a parent, each gate of the child's program has a *gate row* of $(\mathsf{a},\mathsf{b},\mathsf{c})$, where claim 57 enforces $\mathsf{ab}=\mathsf{c}$. A product wires $\mathsf{a},\mathsf{b}$ to its operands and outputs $\mathsf{c}$. A quotient wires $\mathsf{c},\mathsf{b}$ and outputs $\mathsf{a}$. The rows of $`\mathbb{H}_{n_Q}`$ wire $\mathsf{a},\mathsf{b}$ to the fixed sites $`\mathsf{A}_u,\mathsf{B}_u`$, and wire $\mathsf{c}$ to $`\mathsf{C}_u`$ where $`\mathsf{B}_u`$ is a site. Every other cell of $\mathsf{a}$ and $\mathsf{b}$, apart from the outputs of quotients, is wired to 0. Eight more equations set (V1) to (V4) to zero. In all these wiring equations, entries of $I$ are cells of $\mathsf{I}$, and sites are lifted terms.

### Three facts about the construction

A malicious prover chooses the copies and $\mathsf{X}$ freely, and for a cut slot no true child constrains them. The sum test must be sound all the same, so we bound its degrees for arbitrary values.

**Lemma 5 (shape of $\Phi$).** Fix $x$, $m_1$ and columns $W$ over $R_q$, with arbitrary copies and $\mathsf{X}$.

(a) $\Phi$ and $C_0$ are polynomials in $\tau,\xi^{\pm 1},\sigma,\nu_0,\kappa$, whose coefficients lie in $\mathbb{K}(Y)$ and $\mathbb{K}$ respectively and are fixed by $(x,m_1,W)$. With $\Pi=\Sigma(\Phi)-C_0$, the polynomial $\xi^{127}\Pi$ has total degree at most 8,574.

(b) There is a monic $\mathsf{d}\in\mathbb{K}[Y]$ of degree at most 574, fixed by $m_1$, that vanishes at every nonzero root of a divisor, and for which $\mathsf{d}\Phi$ is a polynomial of degree at most $\deg\mathsf{d}+3(m-1)$.

(c) Suppose that $y_j=W_j(r)$ and $y_n^T=T_n(r)$, that $I$ holds the bases and own values of $\mathrm{rec}$, that $r\ne 0$ and that no divisor vanishes at $r$. Then the program computes (V1) to (V4) as stated. (V1) to (V3) and all operands of quotients use no quotient, and (V1) reads only fixed sites.

*Proof.* (a) This follows from the tables. The challenges $\psi,\theta,c$ do not occur, and kernels in the node's own challenges are polynomials by Lemma 4(c). Before the factor $\xi^{127}$, the largest degrees are $8436+11$ for the hash, below 8,192 for the slots' claims and wiring, $4153+1295$ for the gates and $56+1295+647+1$ for the bits.

(b) We have $`\mathrm{geo}_{n,\iota}(b,e)=Y^{\iota-\iota n}(Y^{\iota n}-e)/(Y^{\iota}-b)`$. Since a site lies inside its lane, the prefactor $Y^{m-1-o}$ removes the negative powers, and the weight has degree at most $m-1$ at infinity. So has $\mathrm{ker}$. Every term is a product of at most three such factors or lanes. In claim 3 the first two have degrees 1215 and 1280. Let $\mathsf{d}$ be the product of all the $`Y^{\iota}-\mathsf{X}_{\beta}`$ and $`Y-g\mathsf{X}_v`$. In each slot the strides add to $3+21+256$, and there are at most 7 kernels.

(c) The native value of a geometric site on $y_j$ with base $b$ is $W_j\langle b\rangle(r)$, and fixed sites give $F_a(r)$. The quadratic and bilinear sites give the terms of claim 56 and all terms that are linear in hash lanes. The rest is the definition of the program. ∎

**Lemma 6 (hash lanes).** If claim 56 holds cell by cell and the word equations hold modulo $q$, then calls $2n$ and $2n+1$ output BLAKE3 of the 128 bytes in their message lanes.

*Proof.* Tested lanes are bits. In a triple whose $\lambda$ and $\lambda'$ are bits, $\lambda''=\lambda+\lambda'-2\lambda\lambda'$ is their XOR, so by induction all lanes are bits. Both sides of a word equation then lie in $[0,2^{34})$. So it holds over $\mathbb{Z}$, and $\lambda$ is the sum modulo $2^{32}$. Both operands of a triple have the same offset, and adding $n$ to an offset rotates right by $n$. The steps follow the published schedule. ∎

Our definitions are circular. The program evaluates $\Phi$, and $\Phi$ contains the wiring of the program. Groups break the circle, because one more lifted term in an existing group changes an own value and adds no gate.

**Lemma 7 (closure).** A program and a $\Phi$ that meet these definitions exist, and they fit in the node's columns and exponents, with these counts:

| | Hashed | Riding |
| --- | --: | --: |
| Gates, of the gate rows available | 631 of 648 | 581 of 972 |
| Wiring equations | 2,832 | 2,600 |
| Positions of $I$ used, of 1,296 | 692 | 182 |
| Groups | 89 | 87 |
| Rows of $\mathsf{B}$ used, of 1,296 | 1,294 | 1,282 |

*Proof.* For a set $\mathcal{G}$ of groups, write the program with one product per group of $\mathcal{G}$ and slot. Let $\mathcal{G}'$ be the groups of that program's own sites and of claims 1 to 63. The map $\mathcal{G}\mapsto\mathcal{G}'$ is monotone on a finite set, so iterating it from the empty set ends in a fixed point. There every lifted term has a group, whose own value is the sum, over the wiring, of $\tau^e$ times a power of $r$. The counts come from the prototype, which runs this iteration ([hashed](../../code/recursion/module-sis-forgetting-merge/tuned/hashed.out), [riding](../../code/recursion/module-sis-forgetting-merge/tuned/riding.out)). ∎

## D. The node theorem

We first show that one level of extraction ends where it began. Rewinding a valid parent whose copies are true gives bodies for its children. Except at rare challenges, these are valid in the same sense and with the same bounds.

Columns come from rewinding the last challenge. Let $o$ and $o'$ be bodies with the same pages. Suppose that they are valid for two records that share $q_3$, $\rho_1$ and $\rho_2$, and whose $c$ and $c'$ differ exactly in block $j$. Then

```math
W_j=\frac{z-z'}{c_j-c'_j}
```

is a *view* of column $j$ at $o$. For an honest prover it is the column itself. A *family* is a tuple $`W=(W_j)_{j<P}`$ over $`R_{(q)}`$, such as one view of each column. In a family, the *slot body* of slot $\ell$ is $`(W_{M'_a},W_{M'_b},W_{M'_2},W_{M'_3},W_{Z_0}+64W_{Z_1})`$, the child's body as the parent holds it. We call its five parts *items*.

**Theorem 1 (one node).**

(i) Any $K+1$ valid bodies with the same $d_n$ and distinct $`m_{\le n}`$ give a solution.

(ii) A view has $AW_j=t_j$, $W_j(r)=y_j$ and $\psi W_j=v_j$ modulo $q$.

(iii) Two different views of column $j$, at bodies with the same $m_1$, give a solution.

(iv) There are sets $`\mathrm{Bad}_1(x,m_1,W)`$ and $`\mathrm{Bad}_2(x,m_{\le 2},\rho_1,W)`$ of first and second challenges, of probability at most $2^{-130.6}$ and $5035/|\mathbb{K}|$, with the following property. Let $o$ be valid at non-degenerate challenges outside both sets, with view $W_j$ for every $j$. Then the payload rows of both $`W_{\mathsf{B}}\bmod q`$ are witnesses, whatever the copies. If moreover the copy of slot $\ell$ is $E(\zeta)$, for a link query $\zeta$ with $\xi',r'\ne 0$ (riding: and with $`h(e'_n)=d'_n`$ and no byte of $`e'_n`$ above 250), then the slot body fits $\zeta$.

(v) At a valid $o$ with a view of the column $\mathsf{U}$ of slot $\ell$, the value $`\mathrm{fp}_{\ell}`$ is $\mathrm{FP}$ of the copy.

(vi) Any $K+1$ valid bodies for one record, with distinct words, give a solution. A valid body can be computed from its word.

Part (iv) is the heart of the theorem. The others say that digests, commitments and fingerprints tie down what they should.

*Proof.* (i) If all the $e_n$ differ, they collide under $h$. Otherwise two bodies share $e_n$, and we go back through the three maps, whose inputs are functions of the pages. Different $o_n$ give a ternary kernel vector of $B_3$. Equal $o_n$ with different $p$ give one of $B_2$. In the remaining case, two pages $M\ne\tilde{M}$ have $A'(M-\tilde{M})=0$. Lemma 1(b), with $\mathrm{gm}\le 2\sqrt{S^{(0)}}$ and $\mathrm{N}I\le\Delta^2$, gives a kernel vector of norm at most $2^{18.39}$.

(ii) Subtract (K4) for $o'$ from (K4) for $o$. The three maps are $R_q$-linear, and $\bar{c}$ is a unit.

(iii) Let the views be $\bar{z}/\bar{c}\ne\bar{z}'/\bar{c}'$. Both open $t_j$, so $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'\ne 0$ has $Ax=0$, and the denominators of the four tight responses clear it. At each place,

```math
|x_{\mathrm{v}}|^2\le(|\bar{c}_{\mathrm{v}}|^2+|\bar{c}'_{\mathrm{v}}|^2)(|\bar{z}_{\mathrm{v}}|^2+|\bar{z}'_{\mathrm{v}}|^2),
```

so $`\mathrm{gm}(x)\le\sqrt{272}\sqrt{8}\,\beta`$ by the inequality of means. Lemma 1(b) gives a norm of at most $`2^{2.04+5.544+17.68+4.729}<2^{30.0}`$.

(v) By (ii), the sites on $`y_{\mathsf{U}}`$ give the value at $r$ of the view's lane $\mathsf{I}$. Now use (V2).

(vi) If all the tuples of pages differ, use (i). Otherwise two bodies have equal pages and responses $z\ne\tilde{z}$. Then $A(z-\tilde{z})=0$, and Lemma 1(b) gives a norm of at most $2^{23.1}$. A word gives all cells modulo $q$, and Lemma 3 lifts them.

(iv) Let $`\mathrm{Bad}_2`$ hold the challenges whose $r$ is a root of $\mathsf{d}$, or of $\mathsf{d}\cdot(f-\Phi)$ if that polynomial is nonzero. There are at most $574+(574+3m-1)$ such $r$. If $\Pi\ne 0$, let $`\mathrm{Bad}_1`$ be the zero set of $\xi^{127}\Pi$, which has probability at most $8574/|\mathbb{K}|$ by the Schwartz–Zippel bound. If $\Pi=0$, take the first loose $V$ among the ten items, if there is one, and let $`\mathrm{Bad}_1`$ hold the challenges for which $\psi V$ is integral. By Lemma 2(a), that has probability at most $2^{-130.9}$. Both values are below $2^{-130.6}$.

*Step 1: all claims hold.* Outside $`\mathrm{Bad}_2`$ no divisor vanishes. By (ii), (K4) and Lemma 5(c), the test (V4) gives $f(r)=\Phi(r)$, so $f=\Phi$ in $\mathbb{K}(Y)$. Apply $\Sigma$. By (V3) and Lemma 4(d) we get $\Pi(\rho_1)=0$, so $\Pi=0$ identically. Nothing here asks the copies to be true.

The coefficient of each $\tau^e$ therefore vanishes, as a polynomial in the other challenges. Reduced modulo $\xi^{128}+1$, a claim marked $\equiv$ gives an equation in $R_q$ or $R_q\otimes\mathbb{K}$. The $L_i(\kappa)$ are linearly independent, and so are the $L_u(\nu_0)$, so claims 56 and 57 hold cell by cell. Thus all cells of both columns $\mathsf{B}$ are bits, Lemma 6 applies, and $`\mathsf{I}_{\mathrm{one}}=1`$.

*Step 2: payloads.* Claim 20 has only own weights. Both sides have coefficients below $2^{19}$, so it holds in $R$, and $`B_3w=x_{\ell}`$ modulo 251.

*Step 3: norms.* We know a view's squared norm modulo $q$, and must show that it has not wrapped around. Let $W_j=\bar{z}/\bar{c}$ be gated. Reducing its claim among 49–54 gives $`\sum_iW_{j,i}W_{j,i}^{*}=\hat{g}`$ in $R_q$, where $\hat{g}$ has the coefficients $`\hat{g}_{j,n}`$ at $X^n$, $`-\hat{g}_{j,n}`$ at $X^{128-n}$ and 0 at $X^{64}$. Lift $\hat{g}$ to $R$ by (K3), so that $\Vert\hat{g}\Vert\le 2^{26}\sqrt{127}$. The element $`x=\bar{c}\bar{c}^{*}\hat{g}-\sum\bar{z}_i\bar{z}_i^{*}`$ reduces to 0, and is cleared by an ideal of norm at most $\Delta^4$. At each place, $`|x_{\mathrm{v}}|\le(1+|\bar{c}_{\mathrm{v}}|^2/136)(136|\hat{g}_{\mathrm{v}}|+|\bar{z}_{\mathrm{v}}|^2)`$, so

```math
\mathrm{gm}(x)\le 2(136\Vert\hat{g}\Vert+4\beta^2)<2^{39.1}<2^{43.2}<q/\Delta^{4/d}.
```

By Lemma 1(a), $x=0$, and the constant coefficient of $\hat{g}$ gives $`\Vert W_j\Vert^2=g_{j,0}\le S_j`$. So all items meet the norm bounds of (K1).

*Step 4: denominators.* In the same way, we show that the denominator test holds exactly. Let $`V=W_{Z_0}+64W_{Z_1}`$, and let $v\in R$ be the lift of $`v_{Z_0}+64v_{Z_1}`$, with $\Vert v\Vert\le 2^{32.5}$ by (K3). Then $x=v-\psi V$ reduces to 0. The two views share the response $z$, so $x$ is cleared by $\bar{c}\bar{c}'$ times three tight denominators, an ideal $I$ with $`\mathrm{N}I^{1/d}\le 136\,\Delta^{3/d}<2^{10.64}`$.

At each place, $`|x_{\mathrm{v}}|\le|v_{\mathrm{v}}|+|\psi_{\mathrm{v}}^{(1)}||\psi_{\mathrm{v}}^{(2)}||V_{\mathrm{v}}|`$. The geometric mean is at most the power mean of exponent $2/3$, so the subadditivity of $y^{2/3}$ and Hölder's inequality give

```math
\mathrm{gm}(x)^{2/3}\le\Vert v\Vert^{2/3}+(2^{17.4}\beta)^{2/3}.
```

Hence $`\mathrm{gm}(x)<2^{35.66}`$ and $`\mathrm{gm}(x)\,\mathrm{N}I^{1/d}<2^{46.3}<q`$. By Lemma 1(a), $\psi V=v$ is integral. For pages all the bounds are smaller. So outside $`\mathrm{Bad}_1`$ no item is loose, which completes (K1).

*Step 5: a true copy.* Let the copy be $E(\zeta)$, and let primes refer to the slot body and to the record in $\zeta$. Claim 55 gives $`\mathsf{X}_n=\mathsf{b}'_n`$ for all $n$.

A lifted term reads its site correctly once its pairs of bases are true powers, so we show that first. Fixed sites need no such pair. Their terms are polynomials with own weights, whose sums are the native values by Lemma 4(a). Induction over the squaring gates, with the wiring and claim 57, then gives (V1) for the child, which says that $`\mathsf{X}_{n+1}=\mathsf{X}_n^{128}`$ for $n=17,19,21,23$. In all other pairs the second base is the required power of the first by the list of bases, with $(r^{\prime 16})^{81}=r^{\prime m}$.

By Lemma 4(a)–(c), every lifted term is now a polynomial whose sum is the native value. For the quadratic and bilinear kinds, use the wiring of the rows of $`\mathbb{H}_{n_Q}`$, where $\mathsf{b}=0$ if $\mathsf{c}$ is not wired. By induction every gate that uses no quotient has its native value, which gives (V2) and (V3). If no divisor of the child vanishes, $\mathsf{ab}=\mathsf{c}$ fixes each quotient, which gives (V4). So (K5) holds.

The other conditions have claims of their own.

- Claims 1 to 5, with (ii), give (K4). In claim 3 the first two factors have the values $`\psi_{i\bmod 16}^{\prime(1)}`$ and $`\psi_{i\bmod 81}^{\prime(2)}`$ at $\omega^i$.
- Claim 6 gives $`P_{o'}(a')=s`$.
- Claims 21–48 give (K3). The bits bound the centered values, and both sides of the equation for $`S_j-g'_{j,0}`$ are below $2^{28}$ in size.

For (K2), claims 7–10 and (ii) give $`[p]_{48}=A'M'`$ modulo $q$. By claim 61 one of the top 16 bits is zero, so each 48-bit word is below $`2^{48}-2^{32}<q`$ (riding: $`2^{48}-2^{16}<q`$), and its bits are the canonical ones. Claims 11–19 and 63 have coefficients below $2^{24}$, so they hold in $R$. Claims 61 and 63 put $o_n$ and $e_n$ in $[0,250]$, so these are the residues. Finally Lemma 6 and claims 58–60 give $`h(e_n)=d'_n`$ (riding: $`e_n=e'_n`$). ∎

Lean proves the polynomial part of Step 1. Take a rational function $\Phi$ with a denominator $\mathsf{d}$ and the degrees of Lemma 5(b), and an $f$ of degree below $3m$ that passes (V3). If $\Sigma(\Phi)\ne C_0$, then at most 5,035 values of $r$ are roots of $\mathsf{d}$ or have $f(r)=\Phi(r)$ (`MergeField.sent_5035`, in [the same files](../../lean/recursion/module-sis-forgetting-merge)).

No bound grows from parent to child, so the norms in the hard problems do not depend on depth.

The theorem says nothing about the child of a cut slot, whose copy may be anything. That is harmless because the cells that describe a child enter only claims about that child. The one exception is $`\mathsf{I}_{\mathrm{one}}`$, which multiplies offsets and which claim 62 fixes. Without that claim a prover could set $`\mathsf{I}_{\mathrm{one}}`$ to another value in a cut slot, shift the offset in claim 20 and [prove a false payload](../../code/recursion/module-sis-forgetting-merge/tuned/controls.out). Claims 61 and 63 are needed too. Without them a parent could choose noncanonical bits, and a child's word would no longer decide whether it passes.

### What a merger learns

Since a node proves its children valid, a merger who tests its own work also tests its inputs.

**Corollary 8 (a merger's own test checks its inputs).** Let a merger fill integral columns with cells below $2^{15}$ in size, before $q_1$ is first asked, using the copies $E(\zeta)$ that Verify derives at non-degenerate records. Let it send the true $t,g,y,y^T,v$ and any $f$. Except with probability $2^{-129.5}$ per try at fresh challenges, if its own (K3) and (K5) hold then both slot bodies fit.

*Proof.* Steps 1 and 5 use only Theorem 1(ii), the true $y^T$ and (K5). Integral items are tight. Squared norms are below $`2^{47.4}<q-2^{26}`$, so (K3) reads them correctly. Add the probabilities of $`\mathrm{Bad}_1`$, $`\mathrm{Bad}_2`$ and degenerate challenges. ∎

The merger needs the true records for this, and so must replay the history. It learns nothing here about the decider's further tests.

### Completeness

A merge has to pass algebraic checks, range tests that a fresh challenge redraws, and bounds on the norms of its own pages. Lemma 9 covers the algebraic checks and gives some of the range tests a constant chance per try, for all inputs that meet its hypotheses, however they were made, as long as the try's query is new. Counted nonces do not ensure that against someone who makes the inputs and can predict the merger's messages. For the other tests we argue heuristically after it.

**Lemma 9 (completeness).** Suppose that both inputs pass the decider at non-degenerate records, and that the payloads' witnesses have quotients in range. Let the copies be the entries of these records, with $s=P_o(a)$, and let each $`\mathrm{fp}_{\ell}`$ be $\mathrm{FP}$ of its copy.

(a) An honest merge satisfies (K4), (K5) and the bounds on $`g_{j,0}`$ and the $`\hat{g}_{j,n}`$, at all non-degenerate challenges.

(b) Let $V\in R^m$ be fixed before $\psi$ is drawn, and let $\sigma_0^2=s^2/2\pi$. For all $B>0$ and $\lambda>1$, some coefficient of $\psi V$ has size $B$ or more with probability at most $\lambda\mathrm{e}^{1-\lambda}+2d\exp(-B^2/2\lambda d\sigma_0^4\Vert V\Vert^2)$. So a fresh $\rho_1$ passes all the ranges on the $v_j$ with probability at least 0.58.

(c) A fresh $c$ gives both $\Vert Z_1\Vert^2\le S^{(1)}$ for the upper plane of $z$ and $`\Vert z\Vert_{\infty}<8000`$ with probability at least 0.04.

*Proof.* (a) The decider's tests ensure that all digits and bits can be filled in, so every claim is true, and they include $`\Vert W_j\Vert^2\le S_j`$. By Lemmas 4 and 5(b), all terms are polynomials of degree below $3m$. Hence $f=\Phi$ and $\Sigma(f)=C_0$. Up to sign, $`\hat{g}_{j,n}`$ is the inner product of $W_j$ and $X^nW_j$, so its size is at most $`S_j<2^{26}`$.

(b) By Poisson summation a shift does not increase $`\varrho_s(\mathbb{Z}^n)`$, so a vector $x$ of coefficients from $\chi$ has $\mathbb{E}\,\mathrm{e}^{\langle t,x\rangle}\le\mathrm{e}^{\sigma_0^2\Vert t\Vert^2/2}$. Let $y=\psi^{(1)\top}V$, as in Lemma 2. Then $\Vert y\Vert^2$ is a quadratic form in the coefficients of $\psi^{(1)}$, of trace $d\Vert V\Vert^2$. It is invariant under multiplication by $X^{64}$, whose square is $-1$, so its eigenvalues come in equal pairs $\mu_i,\mu_i$. Write $\mathrm{e}^{\vartheta\Vert y\Vert^2}$ as the mean of $`\mathrm{e}^{\sqrt{2\vartheta}\langle g,y\rangle}`$ over a standard normal $g$. This gives

```math
\mathbb{E}\,\mathrm{e}^{\vartheta\Vert y\Vert^2}\le\prod_i(1-2\vartheta\sigma_0^2\mu_i)^{-1}\le(1-\vartheta\sigma_0^2d\Vert V\Vert^2)^{-1}.
```

Take $\vartheta\sigma_0^2d\Vert V\Vert^2=1-1/\lambda$. By Markov's inequality, $\Vert y\Vert^2\ge\lambda\sigma_0^2d\Vert V\Vert^2$ has probability at most $\lambda\mathrm{e}^{1-\lambda}$. Given $y$, each of the $d$ coefficients of $\psi V$ is the inner product of $\psi^{(2)}$ with a vector of length $\Vert y\Vert$, and reaches size $B$ with probability at most $2\exp(-B^2/2\sigma_0^2\Vert y\Vert^2)$. At the best $\lambda$, [the bound is](../../code/recursion/module-sis-forgetting-merge/completeness.py) 0.182 for each of the two responses and 0.0058 for each of the eight pages.

(c) The signs in $c$ are independent and uniform, so $\mathbb{E}\Vert z\Vert^2=34\,\Omega$ with $\Omega=\sum_j\Vert W_j\Vert^2$. The gated columns are within their bounds, a wire column has 15 field lanes of digits of size at most 32, and the others hold bits, so $\Omega\le 989.4\cdot 10^6$. As $\Vert Z_1\Vert\le\Vert z\Vert/64+\sqrt{md}/2$, Markov's inequality bounds the failure of the first test by 0.943.

Fix the positions of the nonzero coefficients of $c$. A cell of $z$ is then a sum of cells of the columns, 34 from each, with independent signs. If their squares add to $\mathsf{V}$, it has size 8000 or more with probability at most $\varphi(\mathsf{V})=2\exp(-8000^2/2\mathsf{V})$, by Hoeffding's inequality. The cells of $Z_1$ have size at most 125, those of $`M'_b`$ at most 128 and all others at most 32 or 1. So $\mathsf{V}\le\mathsf{V}_0+\mathsf{e}$, where $\mathsf{V}_0=34(10\cdot 32^2+6)$ and the part $\mathsf{e}$ from those four columns is at most $\mathsf{e}_1=68(125^2+128^2)$. Over all cells of $z$ the $\mathsf{e}$ add to at most $68(S^{(0)}+S^{(1)})$. The function $\varphi$ is increasing and convex on this range, so $\varphi(\mathsf{V})\le\varphi(\mathsf{V}_0)+(\mathsf{e}/\mathsf{e}_1)\varphi(\mathsf{V}_0+\mathsf{e}_1)$, and the sum over all cells is below 0.015. ∎

The lemma covers the base case. The dummy has $z=0$ and empty pages, apart from the values $y_n^T=T_n(r)$. Its record has fixed non-degenerate $\xi,\nu_0,\kappa,r$ and $`\mathrm{fp}_0=\mathrm{fp}_1=0`$. With $\tau=0$, $c=0$ and $\psi=0$, the other equations of (K3) to (K5) read $0=0$, and its divisors are $-1$ and $r/g$. Its digests are defined from its pages, and [a run of the decider](../../code/recursion/module-sis-forgetting-merge/tuned/hashed.out) accepts it.

The other tests concern values that an oracle answer or a uniform matrix has mixed: the norms of the node's own pages and of $Z_0$, the quotients $\mathsf{q},\mathsf{q}'$ and the test on 48-bit words. For these we argue heuristically, taking digits and words to be uniform, with [these margins](../../code/recursion/module-sis-forgetting-merge/completeness.out). A full page has a squared norm of about $57\cdot 10^6$, which is 67 standard deviations under the bound of $65\cdot 10^6$. That margin matters, because a nonce cannot bring a page's norm under its bound. The ranges of the quotients are at least 6.5 standard deviations wide. In the hashed variant, the test on 48-bit words forces a retry at about 2% of nodes.

Honest inputs are far from the worst case of part (c). In [four runs of 4,096 merges](../../code/recursion/module-sis-forgetting-merge/tuned/many.out) none failed. The cells of $z$ had a root mean square of at most 331, which gives $Z_1$ a squared norm of at most $27md$, against $60md$. No page passed $57.2\cdot 10^6$, and 2.2% and 2.5% of the merges in the two hashed runs retried a round.

## E. Extraction at any depth

Theorem 1 turns a parent's body into its child's, at the price of several reruns, each of which needs a body for the parent. Nested down a path, those prices multiply. So our extractor never descends. It gets the body of a named node directly, by decoding that node's symbols, and applies Theorem 1 once to find the witnesses.

The work is in showing that decoding succeeds, since an attacker could publish symbols that lie on no valid body. Roughly, the argument runs from the top down. Tops come with their bodies. If we can get a parent's body, Theorem 1 gives a valid body that agrees with its child's symbol. Without solving a hard problem, nobody finds more than $K$ valid bodies for one record. So across reruns the child's symbols lie on at most $K$ polynomials, and the child can be decoded too. Each step of this argument goes down only one level from a decoded body, so the costs add.

### The game

An attacker, which contains all honest parties, outputs objects. Verify runs, and an efficient deterministic rule names some presented nodes of accepted objects. The *history* $\Xi$ is the sequence of all randomness and oracle answers. The number of distinct queries is at most $Q$, and the time is always at most $T$, including the walk and the tests below. The matrices are sampled first. If they are expanded by $G$, the solver programs those answers.

An extractor with rewinding access outputs a history, distributed as a real one, and some strings. It *fails* if nodes are named, the size condition below holds, and some statement of a named node gets no witness. That condition involves $D$, which is a parameter of the analysis. Verify checks no size or height, so unless a cap is added the attacker decides how large $D$ has to be.

### Links

Tags have only 112 bits. Asking for them to be unique would cost about $Q^2/2^{112}$, and stop the bound at 56 bits. That is above our figures for 21-byte digests, but we can avoid the limit altogether. We let tags collide, and show that a tag and a fingerprint together single out a child. The child does not even have to be older than its parent.

A query is *logged* if it is asked in $\Xi$. We *interpret* it by replacing its chain block with the first earlier interpreted query of the preceding type that has this block. Answers to distinct queries stay independent. Only interpreted, well-formed queries with this $\mathrm{id}$ count as node or link queries. Entries use $0^{-1}=0$, and are compared with copies modulo $q$. Fix $\Lambda=7$, and consider three events.

- *Chained:* no fresh chain block equals an earlier block of its type, or the chain input of an earlier query of the next type. Then every query of Verify is interpreted as its full form, and its predecessors are older.
- *Load:* no tag is the answer to more than $\Lambda$ link queries. The *index* of a link query is its rank in time among those with its tag.
- *Single:* for no logged $q_2$ and slot $\ell$ do two link queries $\zeta\ne\zeta'$ with the tag $`\mathrm{tg}_{\ell}`$ have entries with equal $\mathrm{FP}$ under the challenges of $q_2$.

**Lemma 10 (links).** Chained, Load and Single hold, and all logged challenges are non-degenerate, except with probability

```math
\varepsilon_{\mathrm{lnk}}\le\frac{Q^2}{2^{257}}+\frac{Q}{2^{132.6}}+\binom{Q}{\Lambda+1}2^{-112\Lambda}+\frac{\Lambda^2mQ+(2\Lambda+1)Q^22^{-112}}{|\mathbb{K}|}.
```

*Proof.* For a fresh chain block, each earlier query supplies at most one forbidden value. A challenge is degenerate with probability at most $2593/|\mathbb{K}|+2^{-219}$. The third term is a union bound for Load.

For Single, take the first violation, with the other events intact before it. The entry $E(\zeta)$ is fixed by $\zeta$ and older answers, except at the position of $u$, whose weight $L_i(r)$ is nonzero because $r\notin\mathbb{H}$. So if a link query comes last, it must hit one pair of a tag and a $u$, for one of at most $2\Lambda Q$ triples $(q_2,\ell,\zeta)$. If $q_2$ comes last, then either two link queries share their tag and $u$, or each of at most $\Lambda^2$ differences of fingerprints is a nonzero polynomial of degree below $m$ in $(r,\theta)$. ∎

### The nodes that we need

A node may be presented several times, with different cuts, so we first pick one route to it. By Single, it has at most one link query per slot over all its presentations. The *walk* visits the nodes breadth first from the tops. When it visits $\mathsf{v}$, and slot $\ell$ has a link $\zeta$ to a node $\mathsf{w}$ not yet met, it puts $\mathrm{par}(\mathsf{w})=(\mathsf{v},\ell,\zeta)$. The result is a forest that meets every presented node at its distance from the tops. Along its edges $`\mathrm{fp}_{\ell}(\mathsf{v})=\mathrm{FP}(E(\zeta))`$, because $`\mathrm{fp}_{\ell}`$ is part of $q_3$.

The *target* of a named node is the first node met with the same $q_1$, and hence the same statements. Targets and their ancestors in the forest are *needed*. The *size condition* says that at most $D$ needed nodes are tops and at most $D$ are not. It holds, for example, for one named node at distance at most $D$. *Good* is the event that nodes are named, the size condition holds and the events of Lemma 10 hold. When the events of Lemma 10 fail, we count a failure of the extractor.

When we rewind at a query, it should point to one node and one thing to extract from it. So we divide the work into $2\Lambda+1$ *uses*. On Good, each use *marks* some nodes, and asks for a set $J$ of their columns.

- The *payload use* marks the targets, and $J$ holds the two columns $\mathsf{B}$.
- For $`\ell\in\{0,1\}`$ and $i\le\Lambda$, the *edge use* $(\ell,i)$ marks $\mathsf{v}$ if some needed $\mathsf{w}$ has $\mathrm{par}(\mathsf{w})=(\mathsf{v},\ell,\zeta)$ with $\zeta$ of index $i$. Here $J$ holds the six gated columns of slot $\ell$.

Two nodes marked in one use share no query. If they did, they would share $q_1$. In the payload use they would then be the same target. In an edge use they would share the tag, hence the link query and the child, which has only one parent in the forest.

A node is marked in at most $b$ uses, of which at most $b'$ are edge uses. In general $(b,b')=(3,2)$, and if one node is named then $(b,b')=(1,1)$.

### Forks and races

A *fork* $\phi$ is a point from which we rerun. It is a prefix of a history that ends at a fresh node query, together with values for a fixed set of blocks of the answer. There are three kinds. A *plain* fork fixes no block. The *column fork* for $j$ fixes every $`c_{j'}`$ with $j'\ne j$. The *read fork* fixes $c$, and leaves the point $a$ free.

A *continuation* draws everything else afresh, in time $T$. Blocks are independent, so a continuation has the distribution of $\Xi$ given $\phi$. Take one kind of fork for each round. Summing over all rounds together, we have for any nonnegative random variables $`X_{\phi}`$

```math
\sum_{\phi}\Pr[\phi]\le Q,\qquad\sum_{\phi}\Pr[\phi]\,\mathbb{E}[X_{\phi}\mid\phi]=\mathbb{E}\sum_{\phi\text{ in }\Xi}X_{\phi}.\qquad\text{(Fk)}
```

We call $\Pr[\phi]$ the *weight* of the fork.

A digest may stand for up to $K$ messages, so a rerun need not repeat the messages that we saw. We therefore rerun until it does, and stop early if $K$ other messages turn up, since those give a solution.

Such a procedure is a *race*. Each of its independent, identically distributed trials shows either nothing or a pair $(\pi,\iota)$, of a value and a flag $`\iota\in\{0,1\}`$. Let $`p_{\pi}`$ be the probability of $(\pi,1)$, and consider only values with $`p_{\pi}>0`$. $\mathrm{Race}(\pi)$ stops at $(\pi,1)$, with the outcome *own*, or once $K$ other values have been shown, with the outcome *many*. It makes $`\mathcal{N}_{\pi}`$ trials. The next two lemmas follow Lemmas 6 and 8 of [the kept-symbol node](kept-symbol-merge-node.md).

**Lemma 11 (race).**

(a) $`\sum_{\pi}\Pr[\mathrm{own}(\pi)]\le K`$.

(b) For a function $X\ge 0$ of a trial, the expected sum of $X$ over the race is $`\mathbb{E}[\mathcal{N}_{\pi}]\,\mathbb{E}[X]`$.

(c) $`p_{\pi}\mathbb{E}[\mathcal{N}_{\pi}]=\Pr[\mathrm{own}(\pi)]`$.

(d) If each $(\pi,1)$ splits into classes of probabilities $`p_{\pi,n}\le\mu`$, then $`\sum_{\pi,n}p_{\pi,n}\Pr[\mathrm{own}(\pi)\text{ in class }n]\le K\mu`$.

*Proof.* (a) Run all the races on one sequence of trials. A value whose race ends own is among the first $K$ values shown. (b) Whether a trial is made depends only on earlier trials. (c) Take $X$ to be the indicator of $(\pi,1)$. (d) The sum is $`\sum p_{\pi,n}^2\mathbb{E}[\mathcal{N}_{\pi}]\le\mu\sum p_{\pi}\mathbb{E}[\mathcal{N}_{\pi}]`$. ∎

[Lean](../../lean/recursion/kept-symbol-merge-node) proves the counting step of (a): on one sequence of trials, at most $K$ races end own (`RaceRecursion.race_own`).

### Reading a body from its symbols

A read fork $\phi$ fixes a record. Let $U(\phi)$ be the event that Good holds and the node at $\phi$ is needed and is not a top. A continuation with $U(\phi)$ *shows* a pair: the point $a$, and the symbol $s$ in the node's link to its parent in the forest. Put

```math
\upsilon_{\phi}=\Pr[U(\phi)\mid\phi],\qquad\alpha=\frac{1}{2KD},\qquad\nu=\frac{1.5k}{\alpha^2}=6kK^2D^2.
```

With $\nu$ such pairs we can expect to recover any body that accounts for a fraction $\alpha$ of them. $\mathrm{Read}(\phi)$ draws continuations until $\nu$ of them have $U(\phi)$. It lists all polynomials of degree below $k$ that pass through $\lceil 27\alpha\nu/32\rceil$ distinct shown pairs, lifts each by Theorem 1(vi), and returns the first valid body.

**Lemma 12 (reader).** If some valid $o$ has $\Pr[s=P_o(a)\mid\phi,U(\phi)]\ge\alpha$, then $\mathrm{Read}(\phi)$ fails with probability at most $`\mathrm{e}^{-\alpha\nu/128}+16\nu/(\upsilon_{\phi}|\mathbb{K}|)`$.

*Proof.* Since $(27/32)^2\cdot 1.5>1+1/15$, Guruswami–Sudan decoding with multiplicity 15 finds the list (Lemma 7 of [the kept-symbol node](kept-symbol-merge-node.md)). It remains to count distinct pairs on $P_o$. Thin the samples on $P_o$ to a rate of exactly $\alpha$. By the Chernoff bound, fewer than $7\alpha\nu/8$ remain with probability at most $\mathrm{e}^{-\alpha\nu/128}$. As $a$ is uniform given $\phi$, a sample shows any one point with probability at most $`1/(\upsilon_{\phi}|\mathbb{K}|)`$. So the expected number of coincidences among the remaining points is at most $`\alpha\nu^2/(2\upsilon_{\phi}|\mathbb{K}|)`$, and Markov's inequality at $\alpha\nu/32$ gives the second term. ∎

For a top, $\mathrm{Get}(\mathsf{v})$ returns the first body presented with it. For any other needed node it runs Read at that node's read fork, and returns $\bot$ if Read fails. Let $`t_{\mathrm{dec}}`$ bound the time for decoding, lifting and all later algebra on one returned body.

A read fork is *entered* if $\Xi$ has $\phi$ and $U(\phi)$. That happens with probability $`\Pr[\phi]\,\upsilon_{\phi}`$, and Read then costs $`\nu T/\upsilon_{\phi}+t_{\mathrm{dec}}`$. So a fork that is expensive to read is rarely entered, and the $`\upsilon_{\phi}`$ cancel. By (Fk), the expected cost of Get on all needed nodes is at most

```math
\Gamma=\nu QT+2Dt_{\mathrm{dec}}.
```

### Going down one level

Now fix a use. Theorem 1(iv) asks for views, and for challenges that avoid two bad sets. Those sets are small, but that helps only if the views and messages that define them were settled before the challenges were drawn. One race finds the views, and two more show that they and the messages were settled, up to $K$ choices.

A *probe* at a fork of round $n$ is a continuation. If a marked node has its query at the fork, the probe runs Get on that node, and if a body comes back, its *value* is $`m_{\le n}`$. Let $\mathsf{v}$ be a marked node with $o=\mathrm{Get}(\mathsf{v})\ne\bot$.

- $\mathrm{Loop}(j)$ finds a view. It races for the $`m_{\le 3}`$ of $o$ at the column fork for $j$, with each probe showing its value and the flag 1. On the outcome own, it *fails* if $c_j$ is unchanged, and otherwise gives a view.
- $\mathrm{Conf}(j)$ confirms that view by finding it again under fresh challenges. It follows a $\mathrm{Loop}(j)$ that did not fail, and races for $m_1$ at the plain fork of round 1. A trial is a probe followed by $\mathrm{Loop}(j)$, with $\iota=1$ if that loop does not fail. The loop is actually run only when the value is $m_1$. On own, the two views are compared.
- $\mathrm{Pt}(n)$, for $n=1,2$, finds the messages again. It races for $`m_{\le n}`$ at the plain fork of round $n$, with each probe showing its value and the flag 1.

The outcome many gives a solution by Theorem 1(i), and different views give one by Theorem 1(iii).

The algorithm Ext runs $\mathrm{Loop}(j)$ for $j\in J$. In the payload use it returns the payload rows if they are witnesses, and in an edge use it returns the slot body if that fits $\zeta$. Otherwise, or if a loop gives no view, it returns $\bot$. The algorithm Aud, which only the solver needs, audits this by running the other loops, every Conf and both Pt. Let $O$ be the expected cost of Get on the marked nodes.

**Lemma 13 (one use).** The probability that some marked $\mathsf{v}$ has $o\ne\bot$ and $\mathrm{Ext}=\bot$, while no solution is met, is at most

```math
\varepsilon_{\mathrm{u}}=KQ\,(2^{-130.5}+Q2^{-112}/|\mathbb{K}|).
```

Beyond the calls of Get in the main history, the expected cost of Ext is at most $|J|K(O+QT)$. That of Ext and Aud together is at most $(3P+2)KO+2PKQT$, plus one call of Lemma 1(b).

*Proof.* *Time.* The run that starts a race is distributed like one of its trials. So given a fork, the race for $\pi$ is started with probability at most $`p_{\pi}`$, independently of its trials. At most one marked node passes through a fork. Let $N_n$ be the total weight of the forks of one kind in round $n$. By (Fk) and Lemma 11(a)–(c), one Loop costs $K(O+N_3T)$, the probes of one Conf cost $K(O+N_1T)$, and $\mathrm{Pt}(n)$ costs $K(O+N_nT)$.

For the inner loops of $\mathrm{Conf}(j)$, let $`X_{\pi}`$ be the cost of a trial's loop if its value is $\pi$, and 0 otherwise. These loops cost $`\sum_{\pi}p_{\pi}\mathbb{E}[\mathcal{N}_{\pi}]\mathbb{E}[X_{\pi}]\le\sum_{\pi}\mathbb{E}[X_{\pi}]`$ per fork, which by (Fk) adds up to one more Loop. Now use $N_1+N_2+N_3\le Q$.

*Error.* For each plain fork $\phi_1$ of round 1, each value $\pi$ and each column $j$, draw a separate sequence of trials for Conf in advance. Let $W_j^{\circ}(\phi_1,\pi)$ be the result of its first trial that shows $(\pi,1)$. These columns do not depend on the challenges that the main history draws at $\phi_1$ and after it.

By Lemma 11(d), with $\mu\le 2^{-137.2}$, failing loops contribute at most $PK\mu N_3$. Suppose that no loop fails and no solution is met. Then all races end own, and all views equal $W_j^{\circ}(\phi_1,m_1)$. By Theorem 1(iv) and (v), Ext can now return $\bot$ in only two ways. Either some $\rho_n$ lies in $`\mathrm{Bad}_n`$, or the use is an edge use $(\ell,i)$ and a false copy has the true fingerprint.

In the second case the copy $(I^{\circ},\mathrm{cp}^{\circ})$, which is a function of $m_1$ and $W^{\circ}$, differs from $E(\zeta)=(I,\mathrm{cp})$. Consider the difference of their fingerprints. Let $\delta(\nu_0,\xi)$ be its coefficient of $\theta$, of degree at most 450, and let $\Theta(r,\theta)$ be the difference at the drawn $\rho_1$. Any prefix of the history that holds $i$ link queries with the tag $`\mathrm{tg}_{\ell}`$ determines $\zeta$ and $E(\zeta)$. Which randomness catches the false copy depends on when $\zeta$ was asked.

1. $\zeta$ is older than $q_2$, and $\Theta\ne 0$ as a polynomial. Add its zeros, of probability below $m/|\mathbb{K}|$, to $`\mathrm{Bad}_2`$.
2. $\zeta$ is older than $q_1$, and $\Theta=0$. Then $I=I^{\circ}$ and $\mathrm{cp}\ne\mathrm{cp}^{\circ}$, so $\rho_1$ is a zero of $\delta\ne 0$. Add these zeros to $`\mathrm{Bad}_1`$.
3. $\zeta$ lies between $q_1$ and $q_2$, and $\Theta=0$. Then a link query after $\phi_1$ has the tag $`\mathrm{tg}_{\ell}`$ and the $u$ listed in $I^{\circ}$, which has probability at most $Q2^{-112}/|\mathbb{K}|$.
4. $\zeta$ is younger than $q_2$. As in Lemma 10, for $r\notin\mathbb{H}$ each later link query passes for one pair of a tag and a $u$, which gives the same total.

Fix the sequences and the plain fork $\phi_n$ of round $n$, which has $\phi_1$ as a prefix. Each of that round's events then depends only on the value $`\pi=m_{\le n}`$ and on the continuation. (Take the event to be empty if some $W_j^{\circ}$ is not a view.) The trials of $\mathrm{Pt}(n)$ are independent of both. So a fork contributes at most the probability for one fixed value, times $`\sum_{\pi}\Pr[\mathrm{own}(\pi)]\le K`$. Those probabilities are $`2^{-130.6}+450/|\mathbb{K}|<2^{-130.5}`$ in round 1 and $`6331/|\mathbb{K}|<2^{-131.3}`$ in round 2, each plus $Q2^{-112}/|\mathbb{K}|$. In round 3 we had $`P\mu<2^{-132.8}`$. ∎

### All levels at once

The *extractor* runs the main history, and then Get and Ext for the payload use.

The *solver* also goes down every needed edge. For a needed node $\mathsf{w}$ that is not a top, let $\mathcal{A}(\mathsf{w})$ be Get at its parent, followed by Ext for that edge's use. The solver runs the main history, Get once for each needed node, and Ext and Aud for all uses. Then, for each $\mathsf{w}$ with $\mathcal{A}(\mathsf{w})\ne\bot$, it races for the word of $\mathcal{A}(\mathsf{w})$ at the read fork $\phi$ of $\mathsf{w}$. A trial with $U(\phi)$ runs $\mathcal{A}$ afresh, and shows the word that it finds with the flag 1. The outcome many gives a solution by Theorem 1(vi). The solver stops at its first solution, and $`p^{*}`$ is the probability that it finds one.

**Theorem 2 (extraction at any depth).** In the game above, for the construction of Section C with exactly sampled challenges, the extractor takes expected time at most $T+(1+2K)\Gamma+2KQT$ and fails with probability at most

```math
\varepsilon_{\mathrm{lnk}}+2\Big[p^{*}+(2\Lambda+1)\varepsilon_{\mathrm{u}}+D\mathrm{e}^{-3kKD/128}+16Q\nu/|\mathbb{K}|\Big].
```

The solver takes expected time at most

```math
T+\big[1+(3P+2)Kb+K(1+6K)b'\big]\,\Gamma+t_0,
```

where $t_0$ is $(1+30P+84K)KQT$ plus the time for one shortest vector in rank 128.

*Proof.* *Time.* The costs $O$ of all uses add up to at most $b\Gamma$, and those of the edge uses to at most $b'\Gamma$. Lemma 13 then bounds the uses. Run separately, all the $\mathcal{A}(\mathsf{w})$ cost $`O_{\mathcal{A}}\le(1+6K)b'\Gamma+12\Lambda KQT`$. By (Fk) and Lemma 11, the races for words cost $`K(QT+O_{\mathcal{A}})`$.

*Error.* Work in the solver's experiment, run to its end whether or not a solution is met. For a read fork $\phi$ and a word $\pi$, let $`\upsilon_{\phi,\pi}`$ be the probability, given $\phi$, that $U(\phi)$ holds and $\mathcal{A}$ returns the body with word $\pi$. It is the same for the main history and for a trial of the race. Call $\phi$, and the node at it, *heavy* if $`\upsilon_{\phi,\pi}\ge\alpha\upsilon_{\phi}`$ for some $\pi$, and *light* otherwise. A body that $\mathcal{A}$ returns fits the link, so it is valid for the record of $\phi$ and passes through the shown pair. Hence Lemma 12 covers the heavy forks, and the light nodes are the ones that we may fail to decode.

Let Ev be the event that Good holds and something goes wrong locally: Read fails at an entered heavy fork, or some Ext returns $\bot$ although $o\ne\bot$, or a solution is met. By Lemmas 12 and 13 and (Fk), the probability of Ev is at most the bracket in the bound on failure.

Call a needed node $\mathsf{w}$ that is not a top *confirmed* if $\mathcal{A}(\mathsf{w})\ne\bot$ and the race for its word ends own. On Good and outside Ev, Get succeeds at tops and at heavy nodes. If it succeeds at the parent of $\mathsf{w}$, then $\mathcal{A}(\mathsf{w})\ne\bot$ and the race does not end many, so $\mathsf{w}$ is confirmed. Hence a light node with no light ancestor is confirmed.

But light nodes rarely are. The trials of a race are independent of the main history, given the fork. So by Lemma 11(a), a light fork $\phi$ is entered and its node confirmed with probability at most $`\Pr[\phi]\sum_{\pi}\upsilon_{\phi,\pi}\Pr[\mathrm{own}(\pi)]\le K\alpha\Pr[\phi]\,\upsilon_{\phi}`$. Let $\mathcal{X}$ count the light forks that are entered, let $\mathcal{Z}$ count those whose node is confirmed, and put $\varpi=\Pr[\mathrm{Ev}\text{ or }\mathcal{X}\ge 1]$. Entering a fork includes Good, so $\mathcal{X}\le D$. We have shown that $\varpi\le\Pr[\mathrm{Ev}]+\mathbb{E}\mathcal{Z}$, and that

```math
\mathbb{E}\mathcal{Z}\le K\alpha\,\mathbb{E}\mathcal{X}\le K\alpha D\varpi=\varpi/2.
```

Therefore $\varpi\le 2\Pr[\mathrm{Ev}]$. On Good, and outside the event that $\varpi$ measures, all targets get bodies and witnesses. ∎

Lean proves the step from Ev to $\varpi$, as $\varpi\le\Pr[\mathrm{Ev}]/(1-K\alpha D)$ for $`K\alpha D<1`$, in a finite abstract game (`RaceRecursion.Game.needed_nodes_M`, in [the files of the kept-symbol node](../../lean/recursion/kept-symbol-merge-node)). The game takes as given that at most $D$ forks are entered, that they form a forest below the tops, and that the trials of the races are independent of the main history and let at most $K$ words win at each fork. That the solver's experiment is such a game, the bound on $\Pr[\mathrm{Ev}]$ and the running times are argued on paper.

The summary form follows with $P\le 20$. The terms in $Q$ that are free of $\nu$ have the coefficient $`30K2^{-130.5}+2^{-132.6}+2^{-128}<2^{-125}K`$. Those in $Q^2$ have a coefficient below $46K2^{-255.9}$, and for Load we use $8!\cdot 2^{784}>2^{799.2}$.

The argument is that of Theorem 1 of [the kept-symbol node](kept-symbol-merge-node.md), which we cannot simply quote. Its hypotheses on tops (T) and on words (U) hold here, the second by our Theorem 1(vi). But it needs unique tags, and one step of extraction (N) for every way of marking nodes, while Lemma 13 covers only our uses.

### Three extensions

**Sealed tops.** A top may come with a final proof in place of its body. Suppose that this proof's oracle queries are domain-separated from the node and link queries, and that a fixed function of the history, counted in $T$, reads valid bodies from it except with probability $\kappa_0$. Then Theorem 2 holds with $\kappa_0$ added to the bound. We just include in Good that the bodies are read, which leaves Good efficiently decidable from $\Xi$.

The factors of $K$ come from the short digests. The riding variant keeps their preimages on chain anyway, so it can do without them. This changes Section C, whose queries, like the prototype's, hold the digests.

**Corollary 14 (preimages in the queries).** If $e_n$ replaces $d_n$ in the queries of the riding variant, then Theorems 1 and 2 hold with $K=1$ and without $h$.

*Proof.* Take $h$ to be the identity. ∎

Last, the polynomial $f$ takes 70 kB of the body. The prover can instead commit to its remainder and quotient modulo $Y^m-1$, as in the univariate sumcheck of Ben-Sasson et al.'s [Aurora](https://eprint.iacr.org/2018/828). That brings a hashed body from 455 kB down to 393.

**Proposition 15 (late column).** Let round 2 commit to one more column $\mathsf{F}$ in place of sending $f$. It holds three $\mathbb{K}$-lanes $`\mathsf{p},\mathsf{g}_0,\mathsf{g}_1`$, and $M_2$ holds its commitment. It gets a $y$, a $v$ and a block of $c$, and it is not gated. Replace (V3) and (V4) by

```math
\Phi(r)=C_0/m+r^{2m+1}\mathsf{p}(r)+(r^m-1)\big(\mathsf{g}_0(r)+r^m\mathsf{g}_1(r)\big),
```

which (K5) waives if a divisor vanishes at $r$. Let claims 1 to 3 include the child's $\mathsf{F}$, with its commitment read from $`M'_2`$. Then Lemma 5 holds with the same proof. If the new program fits in the node, as in Lemma 7, then Theorems 1 and 2 hold with $P+1$ in place of $P$, with two changes to Theorem 1: part (iii) for $\mathsf{F}$ asks for the same $`m_{\le 2}`$, and $`\mathrm{Bad}_2`$ may hold one more $r$.

*Proof.* The proofs of Theorem 1(ii) and (iii) apply to $\mathsf{F}$. Let $`\mathrm{Bad}_2`$ depend on the view of $\mathsf{F}$, with one more root. Outside it, the identity holds in $\mathbb{K}(Y)$, so $\Phi$ is a polynomial. By Lemma 5(b) it has degree below $3m$, and so has the last term. Hence the top coefficient of $\mathsf{p}$ is 0, which is the purpose of the factor $r^{2m+1}$. On $\mathbb{H}$ the right side is $C_0/m+Y\mathsf{p}$ with $`\deg Y\mathsf{p}<m`$, and its sum is $C_0$. So $\Pi(\rho_1)=0$. Neither $\Pi$ nor Steps 2 to 5 read $\mathsf{F}$. In Lemma 13, run Conf for $\mathsf{F}$ at the fork of round 2, with the value $`m_{\le 2}`$.

For completeness, write $\Phi=C_0/m+Y\mathsf{p}$ modulo $Y^m-1$, with $\deg\mathsf{p}\le m-2$. The quotient has degree below $2m$. Lemma 9(c) needs a new count, since $\mathsf{F}$ adds up to $95.6\cdot 10^6$ to $\Omega$. Put the commitment and the nonce of $M_2$ in one field lane, as the prototype does, and let canonical padding be zero in its other lanes. Then each $`M'_2`$ has squared norm at most $10.7\cdot 10^6$, so $\Omega\le 976.2\cdot 10^6$, and [the two tests fail](../../code/recursion/module-sis-forgetting-merge/completeness.out) with probability at most 0.931 and 0.018, which keeps the 0.04. ∎

Lean proves the polynomial step. Under the degrees of Lemma 5(b), if $\Sigma(\Phi)\ne C_0$, then at most 5,036 values of $r$ are roots of $\mathsf{d}$ or satisfy the identity, whatever the three lanes hold (`MergeField.late_5036`). A polynomial of degree below $3m$ with the right sum has such $\mathsf{p},\mathsf{g}_0,\mathsf{g}_1$ (`SubgroupSumTest.complete`), and with $r\,\mathsf{p}(r)$ in place of $r^{2m+1}\mathsf{p}(r)$ a false sum passes at every $r$ (`SubgroupSumTest.shift_needed_for_lane`).

For the hashed variant, $188K$ and $63K$ in the summary form become $197K$ and $66K$. The new program fits, with [598 gates](../../code/recursion/module-sis-forgetting-merge/tuned/late-hashed.out) (riding: [548](../../code/recursion/module-sis-forgetting-merge/tuned/late-riding.out)).

## F. Parameters and numbers

### The lattice problems

We chose the parameters of all four matrices ourselves. For $A$ and $A'$ we [compute](../../code/recursion/module-sis-forgetting-merge/block_sizes.py) the BKZ block size $b$ that reaches the norm bound, and the classical [core-SVP cost](../../conventions.md#lattices) $2^{0.292b}$. For the ternary problems we ask instead for length $\sqrt{n}$ on some $n$ coordinates, as in Section G of [the lattice value commitment](../commitments/lattice-value-commitment.md). That measures lattice reduction alone, and the vector found need not be ternary.

| Matrix | Rank | Bound | Block size | Core-SVP cost |
| --- | --: | --: | --: | --: |
| $A$ | 8 | $2^{30.0}$ | 551 | $2^{161}$ |
| $A'$ | 3 | $2^{18.4}$ | 548 | $2^{160}$ |
| $B_2$ | 2 | ternary | 1,000 | $2^{292}$ |
| $B_3$ | 1 | ternary | 500 | $2^{146}$ |
| ML-DSA-65, for comparison | | | 638 | $2^{186}$ |

The rank of $B_3$ is fixed by its output, which is the 128-byte input of the hash.

[Wagner](https://doi.org/10.1007/3-540-45708-9_19)'s algorithm finds ternary vectors directly, and on the wide matrix $B_2$ it [costs less](../../code/recursion/module-sis-forgetting-merge/block_sizes.out) than the table's figure. By [the usual count](../commitments/value-commitment-barriers.md#sizes), lists of about $2^{204}$ ternary vectors on 512 disjoint blocks of 144 columns clear its 2,041 bits, so a ternary kernel vector costs at most about $2^{213}$. The lattice value commitment's count with Gaussian entries gives lists of $2^{149}$ for $B_2$ and $2^{117}$ for $B_3$. It clears only $\log_2(251/3)$ bits in each row, which favors the attacker strongly at so small a modulus. So these two figures are not the costs of attacks, but they do not support the $2^{160}$ that we assume below either.

### What the bound gives

Say that the problems have *work factor* $\mathsf{W}$ if an algorithm that always stops within time $t$ finds a solution with probability at most $t/\mathsf{W}$. Our solver has only an expected time $t$. Stopping it at time $\sqrt{t\mathsf{W}}$ shows, by Markov's inequality, that $`p^{*}\le 2\sqrt{t/\mathsf{W}}`$.

Take $Q=T$, and let $\mathsf{f}$ be the factor of $\Gamma$ in the solver's time, so that $t\approx\mathsf{f}\nu T^2$. Our *bits* are the $\log_2T$ at which the bound on $`2p^{*}`$ reaches 1, rather than the usual $1/2$. They come to

```math
\frac{\log_2\mathsf{W}-\log_2(4\mathsf{f}\nu)}{2}-1.
```

So we divide the work factor by $\mathsf{f}\nu$, and keep about half of the remaining bits. For one node at depth 20 and $K=15$, the loss $\mathsf{f}\nu$ is about $2^{49}$, where nested rewinding would lose $(1+6K)^{20}\ge 2^{130}$. The gain needs depth: $(1+6K)^D$ first passes $\mathsf{f}\nu$ at $D=7$ for $K=15$, and at $D=13$ for $K=1$.

We take $1/\mathsf{W}$ to be a sum over the five problems, and write $1/W_L$ for the four lattice terms together. We assume $W_L=2^{160}$, the estimate for $A'$. That treats the ternary problems as no easier than the other two. If each of the four took $2^{160}$ alone, their sum would cost up to one more bit.

For $h$ we use generic costs, in two models. If $h$ is ideal, a $(K+1)$-collision costs $((K+1)!)^{1/(K+1)}2^{168K/(K+1)}$. If it is two chained calls to an ideal compression function, collisions in the two calls multiply, as in [Joux's multicollisions](https://doi.org/10.1007/978-3-540-28628-8_19). A larger $K$ makes this problem harder but the solver slower. At the best $K$, [the bound gives](../../code/recursion/module-sis-forgetting-merge/bounds.py) these bits, rounded down:

| $h$ | $K$ | One node, $D=20$ | All nodes, $D=1{,}024$ | All nodes, $D=4{,}096$ |
| --- | --: | --: | --: | --: |
| Ideal | 15 | 53 | 46 | 44 |
| Chained | 30 | 51 | 45 | 43 |
| None (Corollary 14) | 1 | 60 | 53 | 51 |
| Chained, with 32-byte digests | 4 | 56 | 50 | 48 |

The last row changes Section C, and its node would keep 146 bytes on chain in place of 113. Before rounding, the two variants and that of Proposition 15 [agree within 0.2 bits](../../code/recursion/module-sis-forgetting-merge/bounds.out). At $W_L=2^{146}$, the estimate for $B_3$, the first two rows lose four to five bits and the last two lose seven. At ML-DSA-65's $2^{186}$, the last two rows gain 11 to 13 bits. The first two gain only about two, because the 21-byte digests then set the limit.

The other terms of Theorem 2 matter much less. In the first two rows, the term in $\nu Q$ allows 84 to 101 bits, Load allows 99, and the rest allow 120 or more. Each round's error is below $2^{-130}$, but our digests have only 168 bits. So the node falls short of [our profiles](../../conventions.md#security-bounds) P1 and P2, which ask for round errors of $2^{-128}$ and $2^{-256}$ with digests of 256 and 384 bits.

**Decoding must be fast.** The table neglects the term $`2Dt_{\mathrm{dec}}`$ of $\Gamma$. Guruswami–Sudan decoding solves $120\nu$ linear equations. At $D=20$, elimination in exactly $(120\nu)^{2.81}$ steps would cost less than a tenth of a bit, but a constant factor of $2^{10}$ would make the second row vacuous. That row, and in general the larger values of $D$, assume interpolation in time nearly linear in $\nu$. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) decode in nearly linear time for distinct points at a fixed rate. Our rate falls as $KD$ grows and our points may repeat, and the interpolation of [Jeannerod, Neiger, Schost and Villard](https://arxiv.org/abs/1512.03503) allows both. In the form of its cost, with no constant factor, we estimate $`t_{\mathrm{dec}}=\ell^{1.81}15^2\nu\log_2^2\nu`$, from the multiplicity 15 and the list size $\ell\approx 38KD$. At $D=4{,}096$, [that leaves](../../code/recursion/module-sis-forgetting-merge/bounds.out) decoding cheaper than the reruns by a factor of $2^{13}$ or more, or $2^6$ at $W_L=2^{146}$.

**Weaker problems.** Decoding weighs more when the problems are easier, so [the next figures](../../code/recursion/module-sis-forgetting-merge/bounds.out) count it. At $W_L=2^{117}$, the size of Wagner's lists for $B_3$, the first two rows give 36 bits at $D=20$, and no row gives a bound at $D=4{,}096$. The three rows with a hash also credit $h$ with $2^{160}$ work or more, above the 128 bits that BLAKE3's designers claim. We can cap it there as [the depth-tolerant merge](depth-tolerant-merge.md) does, by adding a term at work $2^{128.5}$ to $1/\mathsf{W}$. The first two rows, at $K=4$ and $K=3$, then give 41 bits at $D=20$, 34 at $D=1{,}024$ and no bound at $D=4{,}096$. The last gives 43, 37 and 35 bits at $K=1$.

**The extractor is slow.** The table counts only the solver's time. But $B_3$ maps 2,048 bits to 1,020, so witnesses are plentiful, and extraction means something only if it is faster than finding one unaided. At the entries of the first two rows, the extractor takes $2^{146}$ to $2^{148}$ steps.

Suppose that finding a payload's witness has work factor $2^{128}$. Treat the extractor as an attacker on the payload, and use the formula above with $\mathsf{f}=1+2K$. The lesser of that figure and the solver's, with decoding counted, is best at $K=4$ for ideal $h$, where it is about 43 bits at $D=20$ and 35 at $D=4{,}096$. For chained $h$ it is best at $K=8$, with 42 and 32 bits. The figures at $D=4{,}096$ depend on the estimate for decoding, which is below the reruns by a factor of only $2^5$ for ideal $h$, and takes most of the extractor's time for chained $h$. A constant factor of $2^6$ in the estimate makes the 35 vacuous, and a factor of 2 the 32.

**The honest parties' work.** $T$ includes the honest mergers. At the times below, the 4,096 merges of a balanced tree take under $2^{40}$ cycles, with coding, the decider and replays. Now count bits only for the steps and queries that an attacker adds to this. With $Q=T$ a step is a hash call, so take it to be $2^7$ cycles. Then the 35 [loses](../../code/recursion/module-sis-forgetting-merge/bounds.out) under 0.1 bit and the 32 about 0.7. If a step were one cycle, they would fall to 31 and 25. The table's entries lose under 0.1 bit either way.

### Bytes

A hashed body has 455 kB, and a riding one 418. [Of the 455 kB](../../code/recursion/module-sis-forgetting-merge/tuned/hashed.out), the response $z$ takes 215, the commitments 117, $f$ 70, the $y_j$ 44, the $v_j$ 6.4 and the $g_j$ 3.6. The receiver recomputes one commitment, one $y_j$, one $v_j$, the $y_n^T$ and the copies of active and empty slots. Once a top's own child is cut, its copy has no other source and travels with the body, at 7.6 kB (riding: 7.8).

On chain, a node takes 63 bytes (riding: 384), an active slot 18, and an empty or cut slot 32. A binary tree has about one active and one empty slot per node, which makes 113 bytes per node (riding: 434). The shape of the graph comes on top of that, at one byte per node and four per active slot in the prototype, as do up to 256 bytes of statements per node.

A cut drops a whole subtree. If statements must be removable one at a time, then each has to sit alone in a bottom node, as a *leaf*, and $n$ leaves need $2n-1$ nodes. Each leaf then costs a full proof of its own, 226 bytes on chain (riding: 868) and the validation of two nodes.

With our toy payload, the hashed variant saves little and the riding variant saves nothing. A node and its statements take 369 bytes on chain (riding: 690). Publishing both witnesses would take 512, and would need no statements, bodies or proofs. The node would pay off only for larger witnesses, or with separate leaf proofs that hide theirs (Section G).

### Times

The table gives [medians over 60 successive merges](../../code/recursion/module-sis-forgetting-merge/merge_times.out), each the middle value of three runs, on one core of a Xeon 8375C with AVX-512 IFMA. A merge includes testing both inputs as in Corollary 8, but not decoding them, replaying their history or encoding the result.

| | Merge | Validation per node | Decider | Encoding, decoding | Body |
| --- | --: | --: | --: | --: | --: |
| Hashed | 40.5 ms | 0.093 ms | 8.5 ms | 3.8, 5.7 ms | 455 kB |
| Riding | 30.7 ms | 0.072 ms | 7.8 ms | 3.6, 5.4 ms | 418 kB |
| Hashed, late column | 40.8 ms | 0.092 ms | 7.8 ms | 3.5, 5.5 ms | 393 kB |
| Riding, late column | 32.1 ms | 0.073 ms | 7.5 ms | 3.4, 5.1 ms | 356 kB |

Thus the late column of Proposition 15 removes [62 kB](../../code/recursion/module-sis-forgetting-merge/tuned/many.out) while adding 0.3 ms to a hashed merge and 1.4 ms to a riding one. A stranger additionally has to replay the history of the inputs, which costs a validation of that history. Relying on Lemma 9 further requires it to run the decider on each input.

### Where the prototype departs from the construction

The prototype merges graphs of 4,096 nodes with repeats, accepts cuts, and rejects [the cheats of its test list](../../code/recursion/module-sis-forgetting-merge/tuned/hashed.out), some of them buried under one or two more merges. For each of claims 1 to 63 that a variant has, [a cheat](../../code/recursion/module-sis-forgetting-merge/tuned/claims.out) is rejected with the claim and accepted without it. Its identifier hashes the program, as the proofs require, so that a query determines $`\mathrm{Bad}_1`$ and $E(\zeta)$. That its gates meet Lemmas 5(c) and 6 is tested and not proved. It differs from the construction in these ways.

- **Arithmetic.** The decider uses floating-point transforms whose margins are [tested at the caps](../../code/recursion/module-sis-forgetting-merge/kernels_test.out) and not proved, so the theorems do not cover it as it stands.
- **Sampling.** It draws $\chi$ from a 31-bit table. That raises the probability of any event in $\psi$ by a factor of at most $1+2^{-10.6}$, which the rounding in Lemma 2(a) absorbs.
- **Small choices.** A round is tried at most 64 times. For 64 fresh values of $c$, Lemma 9(c) bounds the chance that none passes its two tests only by 8%. An object has one top, and twelve outputs of XOR triples are also tested as bits.

### Rules for a program

The proofs use the following properties of the node, and a variant has to keep them. For each of the first seven, [a build without it](../../code/recursion/module-sis-forgetting-merge/tuned/controls.out) shows the fault. A design may have several kinds of node, which take different children, and we call these *shapes*.

- No constant, payload or sibling depends on a cell that a cut leaves free. A prover can cut the slot, choose that cell and shift the claim that reads it, as with $`\mathsf{I}_{\mathrm{one}}`$ in Section D. Any slot may be cut later, so this holds for every slot, and a parent exports nothing that it reads from a child.
- Bit strings are forced to be canonical inside the relation. Otherwise one page has several digests, and validity is no longer a property of the word.
- Verify checks the range of every public field, and refuses fields that a shape does not prove. It accepts only listed shapes, in cut slots too. A byte above 250 would be accepted as a second name for its residue, and an unproved field can hold anything.
- The entry is a function of the link query and of older answers. A part chosen after the parent's challenges could be set to meet the fingerprint, which is one linear equation.
- Only bound cells are read by the symbol. In particular, it uses $z$ itself, not its planes: $z$ decomposes into planes in many ways, so reading the planes would put the symbols of one record on many polynomials.
- Idle rows that carry a weight are forced to zero. A free cell with a nonzero weight can cancel the error of its claim.
- The decider caps planes, copies and digits. Lemma 9 rests on these caps, and without them a valid input can block a merge.
- Every divisor contains $r$. Condition (K5) waives (V4) when a divisor vanishes. If $m_1$ alone fixed a divisor, a prover could set it to zero through the free $\mathsf{X}$ of a cut slot, and then send any $f$ with the right sum.

## G. Leaves and a final proof

The construction of Section C spends two nodes on each removable statement, which makes 226 bytes on chain. It is cheaper to let one node absorb the proofs of several statements directly. In this section a *leaf* is no longer a node. It is a separate, smaller proof of one statement.

**Fewer nodes per leaf.** Bytes are spent per node, so a merger should be lazy. It keeps a few leaves and a body side by side in its object, and makes a node only when there is enough to fill one. With shapes that absorb eight leaves, one body and four leaves, or two bodies, a tree on $n$ leaves, counting cut and repeated ones, has at most $n/4$ nodes (Lemma 12 of [the history law](forgetting-merge-history-law.md)).

[The depth-tolerant merge](depth-tolerant-merge.md) adds such shapes to our node, and extends Theorems 1 and 2 to them, for programs with five listed properties. Its leaves have two rounds, so they keep two 21-byte digests, and its nodes keep 85 bytes. A leaf then costs $42+85/4=63.25$ bytes besides its statement (Proposition 7 there), and the bound gives 48 bits for one object of 1,024 nodes. That the leaves hide their witnesses is an assumption, and they give them up if their randomness is replayed (Section F there).

**Cuts that record a shape.** Children now come in several shapes. Section J of [the history law](forgetting-merge-history-law.md) gives a form of cut that also records the shape of the child that it removes. Its 32 bytes have room for five bits of shape, a 96-bit tag and a 153-bit fingerprint. For one node with up to eight children, Theorem 14 and Section K there give 119.6 bits against passing off a false copy, or 84 if the node's first query names its message by a 21-byte digest. Whether a concrete node meets that theorem's hypotheses is open.

**A final proof.** A top's body can be replaced by one non-recursive, hash-based proof of its check, over $\mathrm{GF}(2^{128})$. Section G of [the depth-tolerant merge](depth-tolerant-merge.md) has the protocol and its theorem, for the node used there and under two more such properties. That proof takes 48 kB, and is sized for an error of $2^{-108}$ per round. This error concerns only the last proof. It does not raise the bound for the merges beneath it, so the finished object stays far below profile P1.

**Two open questions.** A final proof might give the best of both variants. Preimages would ride along while merging, and the final proof would prove all their hash calls at once, so that only digests stay on chain (compare Section K of [the history law](forgetting-merge-history-law.md)). Until then an object would grow with every preimage that it carries. The soundness of such a merge is open. So is whether a node that reads its children back must touch a number of cells proportional to their entropy.

## H. Related techniques

[Kuriyama, Lai, Osadnik and Tucci](https://eprint.iacr.org/2025/2124) and [Osadnik](https://eprint.iacr.org/2026/721) also prove exact norms by multiplying a vector with its conjugate. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) treat extracted openings as rational vectors, as we do, and show that commitments bind them. [Papini and Haböck](https://eprint.iacr.org/2023/1284) use Lagrange kernels to read evaluations from committed values, and [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/1317) fold over lattices in a constant number of rounds. [Dodis, Vadhan and Wichs](https://eprint.iacr.org/2009/041) use decoding as extraction, in proofs of retrievability.

Accumulation does not need lattices. [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474), [Baweja, Mishra, Mopuri and Shtepel](https://eprint.iacr.org/2025/737) and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) build it from hashes and codes. [Zheng et al.](https://eprint.iacr.org/2025/1912) lower the cost of accumulating many instances at once.
