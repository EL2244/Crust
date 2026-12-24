# A depth-tolerant lattice merge of wallet proofs

In [Tachyon](../../01-tachyon.md), [anyone can merge proofs](../../goals.md#r26), and then merge the results, to any depth. The usual way to do this is recursion: a merge proof verifies its children inside a circuit. That circuit computes the hash that makes their challenges, so the hash can no longer be treated as a random oracle, and [extraction is assumed](../../07-recursion.md). Another way is to leave a little of every proof on chain, so that validators can derive all the challenges themselves, as in [the logged design](../systems/logged-design.md). How little will do, and what can then be proved?

We build such a merge on Module-SIS. We begin with [the forgetting merge](module-sis-forgetting-merge.md), named for discarding the proofs that it absorbs, and add lazy merging, a hash-based final proof, which cannot be merged again, and a two-round wallet proof, which keeps two 21-byte digests on chain. We prove that witnesses can be extracted, in the random-oracle model, against classical attackers and for circuits with the properties that Theorem 3 lists, with a loss that is polynomial in the size of the graph of merges, where nested rewinding would be exponential in its depth. The polynomial is large. For one graph of at most 1,024 merge proofs, enough for 4,096 wallets' proofs, the bound gives 48 bits at the hardness and decoding time that we assume, or 38 if the extractor must also be faster than a search of $2^{128}$ steps for a witness. From 48 bits, the bound loses about a bit for each doubling of the number of graphs up to $2^8$, and more once the honest provers' time counts (Section E). At $2^9$ graphs, or at $2^{14}$ merge proofs in one, the extractor's decoding takes too long for it to say anything.

At that level of proved security, and provided merges are disjoint and uncut, each wallet's proof contributes 63 bytes on chain in addition to its statement. The final proof measures 48 kB. [A prototype](../../code/recursion/depth-tolerant-merge) merges 4,096 proofs of a toy relation, in graphs up to 1,023 levels deep. That a wallet's proof hides its witness is an assumption.

## The idea

Wallet proofs are the *leaves* of a graph, and merge proofs are its *nodes*. Each has a bulky *body*, which holds the prover's messages and final response. Each also has a small *record*: its oracle queries, in which a 21-byte digest stands for each round's message, and the challenges that answer them. A validator rebuilds every record from the bytes on chain.

Given the record, checking a body takes no oracle. So a node can prove that it knows valid bodies for its children, and those bodies can be thrown away. Only the *tops*, the vertices with no parent, still need theirs. The node's circuit does compute BLAKE3, to match messages with digests, but extraction asks only that it be hard to find many inputs with one digest. [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) study such multi-collision resistance for keyless hashes. Their definition lets the number of inputs grow with the attacker's advice. Ours is fixed, at 31 or fewer in the table of Section E, and under 4 kB of advice could hold that many. So our attacker has no advice, and its time includes any earlier work on the hash.

Three problems remain.

**The node must use the child's true record.** It works on a committed *copy*, where a cheat could plant convenient challenges. So once the copy is committed, the node's own challenges choose a random linear combination of it, the 18-byte *fingerprint*. The validator computes the same combination of the true record, and the node's check compares the two. A 14-byte *tag* from the oracle names the child in the node's first query. The fingerprint enters its last query, which lets the proof tolerate colliding tags. The node's queries can be recomputed from these 32 bytes without the child, so anyone can *cut* a child off and leave them in its place. Nothing is then claimed about that child.

**Extraction must not nest.** To get a child's body, an extractor needs several bodies of the parent, under different challenges. Each of those would need several bodies of the grandparent, and so on up. To avoid this, an edge to a node keeps an 18-byte *symbol*: pack that node's body into a polynomial, and evaluate it at a point drawn with the node's last challenge. The parent proves that the symbol matches the body that it absorbed. Rerun the attacker with fresh points, and the symbols form a noisy Reed–Solomon codeword. List decoding then [recovers the body without extracting any ancestor](kept-symbol-merge-node.md). A leaf needs no symbol, since it is only one step below a node.

**There must be few nodes.** A two-round leaf keeps two digests, or 42 bytes. A node keeps 85: three digests, its symbol, and four bytes for its shape and a counter. With one node per leaf that would be 127 bytes, so we merge lazily. A node's body is 545 kB, about four times a leaf's 141 kB, and an *object*, the graph that mergers pass around, may carry up to 1 MB of bodies.

Suppose that leaves arrive one at a time. The first seven simply travel together. The eighth triggers a *fold*, which makes one node out of all eight. Three more leaves fit beside that node, and the twelfth triggers a fold of the node with four leaves. From then on there is one node for every four leaves, so a leaf costs $42+85/4=63.25$ bytes.

## What the bound says

The attacker outputs objects that validators accept, and some of their leaves are *named* as those whose witnesses we want. The reduction, or *solver*, runs the extractor and looks for a short kernel vector of one of five public matrices, or for $K+1$ inputs with one digest. Both $K$ and the size bound $D$ are parameters of the analysis.

**Theorem 3 (summary form).** Assume exact sampling and arithmetic, and circuits with the properties (P1)–(P5) of Section C and, if there is a final proof, (S1) and (S2) of Section G with round errors of at most $2^{-108}$. Let the game of Section D take time $T$ and make $Q$ classical queries to the random oracle, and let $K,D\ge 1$. Let the accepted graphs, with repeats and cuts allowed, have in all at most $D$ tops and at most $D$ nodes above leaves that carry a named statement. (Validators cap an object at 1,024 nodes, so $D=1{,}024$ serves for one object.) Put $k=331{,}776$, $\nu=6kK^2D^2$ and $`\Gamma=2^{-14}\nu QT+2Dt_{\mathrm{dec}}`$, where $`t_{\mathrm{dec}}`$ is the time to decode one body. Extracting witnesses for all named leaves fails with probability at most

```math
\kappa_0+2p^{*}+Q\,(2^{-152.9}\nu+2^{-122.4}K+2^{-95.9})+2^{-247.9}KQ^2+(Q/2^{99.9})^8+2^{-11000}.
```

Here $`p^{*}`$ is the success probability of one solver with expected time $T+(1+826K+694K^2)\Gamma+t_0$, where $t_0$ does not depend on $\nu$. For a single named leaf at depth at most $D$, the factor of $\Gamma$ is $1+104K+92K^2$. The term $\kappa_0\approx 2^{-108}Q+2^{-215}Q^2$ is the final proof's extraction error (Theorem 4), and is 0 if there is no final proof.

Section D has the proof. A body's polynomial has $k$ coefficients, and decoding it takes $\nu$ reruns that show its symbol. That makes the solver slow, so $`p^{*}`$ is the term that matters. Assume that the five lattice problems together take $2^{160}$ work, that multi-collisions have their generic cost for two chained calls of an ideal hash, and that decoding takes the nearly linear time that we estimate. Then the bound gives 48 bits for all the leaves of one object with 1,024 nodes, meaning that it reaches 1/2 at about $2^{48}$ work. It gives 54 bits for one leaf under 20 merges (Section E). These figures are what the reduction guarantees, and are not the cost of an attack.

## What it costs

The prototype gives these [sizes](../../code/recursion/depth-tolerant-merge/graphs.out) and [times](../../code/recursion/depth-tolerant-merge/graphs_times.out), on one core with AVX-512 IFMA. They come from four graphs of 4,096 leaves, and from two of about 2,500 leaves with overlapping merges and cuts.

| | Prototype |
| --- | --- |
| On chain per leaf, besides its statement | 63.2 bytes; 73–75 with overlaps and cuts |
| A leaf | 141 kB, made in 0.30 s on average |
| The bodies in one object | up to 984 kB; a merger needs 3.1 MB with the records and statements (Section E) |
| A merge, with the inputs' records cached | medians of 87–94 ms for one fold and 169–176 ms for two; 22–27 ms on average over all merges |
| A merge by a stranger, who must first rebuild the records | 0.39–0.44 s, or 0.53–0.57 s with overlaps, for one fold; the deciders on its inputs add 0.04–0.09 s |
| Validation per leaf | 76–84 µs; about 115 µs with overlaps |
| What a cut leaves | 32 bytes at each position of the child, and a mask byte |
| The final proof | 48 kB, made in 0.8–1.0 s and checked in 18–21 ms, both besides the records |

[Chapter 13](../../13-open-problems.md) aims for 64 on-chain bytes per proof, 1 MB between mergers and 50 ms per merge. Disjoint uncut merges achieve the first if statements and the final proof are not counted, and the second for the bodies alone, but folds fall short of the third. Proposition 7 states the exact byte count. If there are no overlaps or cuts and the leaves' statements are listed in tree order, then $n\ge 8$ leaves with $4\mid n$ retain $63.25n-102$ bytes, not counting the statements or the final proof.

By comparison, Tachyon keeps no bytes per merge or cut, and its final proof takes [17.7 kB](../../code/shared/tachyon-sizes). [Our closed merge](module-sis-closed-merge.md), an ordinary recursion over lattices, also keeps nothing per merge. But its security is heuristic, and it has neither hiding nor a short final proof.

## Where it stops

The bound rests on the cap on nodes. With decoding counted, the bound for all leaves survives $2^{13}$ nodes and is vacuous at $2^{14}$. It is also per object, so $L$ objects cost about $\log_2L$ bits until decoding, whose time also grows with $L$, takes over. At $2^9$ objects of 1,024 nodes the bound is vacuous again. If BLAKE3 is given only the 128 bits that its designers claim, the 48 bits become 38, and the bound is vacuous at 2,048 nodes or at four objects. A cruder measure puts one of the lattice problems at $2^{146}$, and there they become 44. At 48 bits the extractor itself takes $2^{151}$ steps, which says something only about witnesses that are harder than that to find. For a witness of hardness $2^{128}$, the 48 and 54 bits become 38 and 45 (Section E). Both figures of 38 vanish if decoding takes ten times our estimate, and fall to 35 if the $2^{42}$ cycles in which the prototype makes and merges 4,096 leaves each count as a step of $T$.

The leaves prove a toy relation, a chain of linear maps on bits, with no general wiring and no hash call, and not sized for hardness. Its statement takes 456 bytes, which brings a leaf to 519 bytes on chain. Validation and a stranger's merge take time linear in the size of the graph, whose shape and cuts are public.

Completeness is proved for the algebraic checks and for a node's first range tests. The norm tests rest on a heuristic and on measurement, so it is not proved that accepted bodies can always be folded (Section F). An object that fills the cap on nodes cannot be merged further. Extraction alongside simulated leaves is open. That the prototype's circuits have the properties that the theorems ask for is tested, and not proved.

The bound does not cover quantum attackers, since the extractor reruns the attacker many times from one state. Nor would these sizes serve it. Grover's search finds $K$ more inputs for a 21-byte digest in about $K2^{84}$ calls, and [at that work factor](../../code/recursion/depth-tolerant-merge/bounds.out) every entry of Section E's table is vacuous. The final proof's round error of $2^{-108}$ and its 216-bit tree values also fall short of [profile P1](../../conventions.md#profiles-p1-and-p2).

[Conjecture 1](../../13-open-problems.md), on the price of merging with neither a verifier nor an oracle in the circuit, also stays open. Our nodes do without the oracle, but they still prove their children's checks.

## Related work

Our nodes belong with lattice folding schemes such as [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247) by Boneh and Chen, PikkuFold by [Osadnik](https://eprint.iacr.org/2026/1809), and the blinding scheme of [Dall'Ava](https://eprint.iacr.org/2026/1857). Closest in aim is Symphony, in which [Chen](https://eprint.iacr.org/2025/1905) keeps the challenge hash out of the circuit and folds very many statements at once, so that little depth is needed.

On depth, [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that straight-line extraction composes with essentially no loss when circuits may call the oracle, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study when security at arbitrary depth can be proved. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) give a barrier to incrementally verifiable computation from random oracles alone; our validator's linear work puts us outside their setting. Proofs can also be merged with no oracle at all, from LWE, as [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) show. [Paneth and Pass](https://eprint.iacr.org/2026/662) and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) reach any polynomial depth in this way, for deterministic computations and for trapdoor languages respectively.

## A. Rings, digests and denominators

### What we take from the forgetting merge

We build on the hashed variant of [the forgetting merge](module-sis-forgetting-merge.md) and keep its notation. Its proofs have a familiar shape. The prover commits to short vectors $W_j$ as $t_j=AW_j$, and answers a last challenge $c$ with $z=\sum_jc_jW_j$. Take two valid bodies with the same messages, whose challenges differ only in $c_j$. They give a *view* $`(z-z')/(c_j-c'_j)`$ of $W_j$, which is in general a fraction. So validity is defined for fractions, with bounds on both norm and denominator. An extracted node meets the same bounds as its parent, and nothing grows with depth.

- **The ring** is $R=\mathbb{Z}[X]/(X^{128}+1)$, with fraction field $\mathbb{L}$. A star is the conjugation $X\mapsto X^{-1}$, and a bar marks a difference of two values. The modulus is the prime $q=2^{48}-3663$, and most challenges lie in the field $`\mathbb{K}=\mathbb{F}_q[\mathsf{t}]`$ of size $q^3$.
- **Columns.** A node's *column* is a vector of $m=1296$ ring elements, its *rows*. Their coefficients are *cells*, and *lane* $l$ is coefficient $l$ of every row. Rows are indexed by a subgroup $\mathbb{H}=\langle\omega\rangle$ of $`\mathbb{F}_q^{*}`$, with Lagrange polynomials $L_i$. So a lane is a polynomial in $Y$, and a column has the value $W(r)=\sum_iL_i(r)W_i$ at a point $r$.
- **Pages.** A *page* is a column that holds a proof's messages as base-64 digits, eight lanes to a *field lane* over $`\mathbb{F}_q`$. Its squared norm is at most $S^{(0)}=65\cdot 10^6$. A node's response has norm at most $\beta=2^{17.68}$. Its parent holds it as $Z_0+64Z_1$, in two digit *planes* of squared norm at most $S^{(0)}$ and $S^{(1)}=60\cdot 128m$.
- **Denominators.** A vector over $\mathbb{L}$ is *tight* if its denominator ideal has norm at most $\Delta=2^{151.3}$, and *loose* otherwise. A random short linear form $\psi$ on the rows tests this. For a fixed loose $W$, the value $\psi W$ is integral with probability at most $2^{-130.9}$ (Lemma 2(a) there).
- **Clearing.** The size $\mathrm{gm}(x)\le\Vert x\Vert$ is the geometric mean of the lengths of $x$ under the complex embeddings. Let an ideal of norm $N$ clear the denominator of $x$, and put $\mu=\mathrm{gm}(x)N^{1/128}$. An element with $`\mu<q`$ that vanishes modulo $q$ is zero (Lemma 1(a) there). A nonzero kernel vector gives a nonzero integral one of norm at most $2^{2.04}\mu$ (Lemma 1(b) there).

Lean proves [Lemma 4 of that page](../../lean/recursion/module-sis-forgetting-merge), by which a parent reads a page, and [two steps of Section D](../../lean/recursion/kept-symbol-merge-node), which we name after the proof of Theorem 3. The results of this page are argued on paper.

### The hard problems

As in the forgetting merge, $A\in R_q^{8\times m}$ is uniform, $A'$ is its first three rows, and $h$ is unkeyed BLAKE3 on 128 bytes, truncated to 21 bytes. Leaves commit with $A_L=[A''\Vert I]$, where $A''\in R_q^{11\times 343}$ is uniform.

Two more maps compress bit strings. Let $q'=2^{32}-99$, and let $`\mathbf{a}\in R_{q'}^{448}`$ and $`\mathbf{a}'\in R_{q'}^{16}`$ be uniform. Then $B_2(w)$ lists the 64 odd-indexed coefficients of $`\sum\mathbf{a}_iw_i`$, and $B_3(w)$ lists the 32 coefficients of index $3\bmod 4$ of $`\sum\mathbf{a}'_iw_i`$. [Dao et al.](https://eprint.iacr.org/2026/1983) use Ring-SIS digests of bit strings like these.

A *solution* is any one of the following:

- a nonzero integral kernel vector of $A$, $A'$ or $A_L$, of norm at most $2^{30.0}$, $2^{18.4}$ or $2^{34.9}$ respectively;
- a nonzero kernel vector of $B_2$ or $B_3$ with coefficients in $`\{-1,0,1\}`$;
- $K+1$ distinct inputs with one value of $h$.

Keeping only some coefficients introduces no new problem. It is Ring-SIS over a smaller ring.

**Lemma 1 (subrings).** $B_2$ and $B_3$ are uniform matrices with one row over $`\mathbb{Z}_{q'}[Y]/(Y^{128/s}+1)`$, for $s=2$ and $s=4$ respectively.

*Proof.* Put $Y=X^s$, and write a ring element as $`a=\sum_{i<s}X^ia_i(Y)`$. The component of $aw$ at $X^{s-1}$ is $`\sum_{i+j=s-1}a_iw_j`$, and for uniform $a$ the $a_i$ are independent and uniform. ∎

### Digests

A parent has to recompute each digest of its child. Linear maps are cheap for it and BLAKE3 is not, so lattice maps first shrink the message to 128 bytes, which take just two hash calls.

Each page $M$ of round $n$ has a *prehash* $p=A'M\in R_q^3$. This is 384 words of 48 bits, each in $[0,q)$, whose bits fill 144 binary ring elements. Put

```math
o_n=B_2\big(\mathrm{bits}(\text{prehashes of round }n),\ \mathrm{bits}(o_{n-1})\big),\qquad e_n=B_3(\mathrm{bits}(o_n)),\qquad d_n=h(e_n).
```

The inputs of $B_2$ sit at fixed places, with zeros elsewhere, and there is no $o_0$. Both $o_n$ and $e_n$ consist of 32-bit words.

A small residue $x$ has a second bit string, that of $x+q$, and a prover who could choose between them could give one page two digests. The *word test* rules this out by counting bits. It asks for a zero among the top 16 bits of each word of $p$ and of $e_n$. In each word of $o_n$, it asks for a zero among the even and among the odd bits from 8 to 31.

**Lemma 2 (digests bind).** (a) A bit string that passes the word test and is congruent to a word is that word's canonical form. (b) Take $K+1$ tuples of tight columns of squared norm at most $S^{(0)}$, with prehashes under $A'$. If they are distinct in the rounds up to $n$ and have one $d_n$, then they give a solution.

*Proof.* (a) An integer in $[q,2^{48})$ has bits 12 to 47 set, and one in $[q',2^{32})$ has bits 7 to 31 set.

(b) If all the $e_n$ differ, they collide under $h$. Otherwise two tuples share $e_n$, and we walk down their chains. Wherever different bits have equal outputs, their difference is a ternary kernel vector. If that never happens, all the prehashes agree, so $A'$ kills a nonzero difference of two columns. Clearing it gives norm at most $`2^{2.04}\cdot 2\sqrt{S^{(0)}}\Delta^{2/128}<2^{18.4}`$. ∎

### One denominator test for several columns

A leaf's response will be assembled from rows of several columns of its parent. Each column could be tight while their combination is not, since denominators can multiply. But using the same $\psi$ on all of them tests their common denominator at no extra cost.

**Lemma 3 (joint denominators).** Fix $W_1,\ldots,W_n\in\mathbb{L}^m$ that are loose when stacked into one vector. Then all the $\psi W_j$ are integral with probability at most $2^{-130.9}$.

*Proof.* Let the stack have denominator $`\prod\mathfrak{p}^{e_{\mathfrak{p}}}`$, and let $`W_{j(\mathfrak{p})}`$ attain the order $`e_{\mathfrak{p}}`$. By the Chinese remainder theorem, choose $\epsilon_j\in R$ that is congruent modulo each $`\mathfrak{p}^{e_{\mathfrak{p}}}`$ to 1 if $j=j(\mathfrak{p})$ and to 0 otherwise. Then $V=\sum\epsilon_jW_j$ differs from $`W_{j(\mathfrak{p})}`$ by a $\mathfrak{p}$-integral vector, so it has the stack's denominator and is loose. If all the $\psi W_j$ are integral, so is $\psi V$. Apply Lemma 2(a) of [the forgetting merge](module-sis-forgetting-merge.md). ∎

## B. The leaf

Every round costs 21 bytes on chain, so the leaf has only two. The hard part is to show, in so few, that committed values are exactly bits.

Over the integers, $\sum_kw_k(w_k-1)$ vanishes only for bits, because no term is negative. The sum of squares is the constant coefficient of $`ww^{*}`$, so one quadratic equation over the ring tests this, as in the proofs of [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284). Modulo $q$, however, large coefficients can make the sum wrap around to zero. So the first challenge also picks 21 random combinations of the rows, which must come out short. The same authors rule out the wrap in a similar way, with an approximate range proof after [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397), which projects by a random matrix with entries in $`\{-1,0,1\}`$. Lemma 4 shows that, for rows confined to lanes 1 to 114, anything but bits almost surely fails one of the two tests.

### The relation

Let $`J=\sum_{k=1}^{114}X^k`$. A *bit row* is a binary ring element supported on the same lanes, 1 to 114. The toy relation is a chain of eight steps. Each step combines 26 bit rows by a public $B\in R^{26}$, whose coefficients are below 251 in size, and reduces the result modulo 251. The eight bits of the result are among the next step's inputs, and nine more rows hold the quotient. For rows $`W_{l,t}`$ with $`l<8`$ and $`t<35`$, step $l$ is expressed by

```math
E_l(W)=\sum_{t<26}B^{(t)}W_{l,t}-251\sum_{b<9}2^bW_{l,26+b}-[l<7]\sum_{b<8}2^bW_{l+1,b}.
```

A statement lists the ends of four such chains, $x=(x_1,\ldots,x_4)$ with $x_j\in[0,250]^{114}$. Put $`\tilde{x}_{j,l}=[l=7]x_j-64256J`$, where the offset $64256=251\cdot 256$ lets quotients be negative. A witness is four families $W_j$ of bit rows with $`E_l(W_j)=\tilde{x}_{j,l}`$ over $\mathbb{Z}$ on lanes 1 to 114. Intermediate values may be anywhere in $[0,255]$. The free part of a witness is $4\cdot 114\cdot(26+7\cdot 18)=69{,}312$ bits.

### Columns and challenges

Each family $W_j$ goes in one column, which has 281 *data rows*. Row $`W_{l,t}`$ has index $i=9t+l$. The last, at $i=315$ (that is, $l=0$ and $t=35$), holds the *sign* $\varsigma$ in its lane 1. The sign is 1 if the data rows are stored as they are, and 0 if each row $w$ is stored as its complement $J-w$. The prover's freedom to choose is there for hiding, as are the column's other rows: 26 *blinder*, 36 *mask* and 11 *error* rows.

The last challenge comes from the subring $R^{+}$ of elements with $`y=y^{*}`$, so that conjugating the response $z=\sum c_jW_j$ gives $`\sum c_jW_j^{*}`$, with the same $c_j$. The trace $`\mathrm{Tr}(y)=y+y^{*}`$ is $R^{+}$-linear. In the basis $2,X^k+X^{-k}$ it has coordinates $`(y_0,\,y_k-y_{128-k})_{0<k<64}`$, and $\mathrm{ct}$ denotes the first coordinate.

An element of the challenge set $`\mathcal{C}_L\subset R^{+}`$ has 16 zeros, 28 entries $\pm 1$ and 20 entries $\pm 2$ among its coefficients 0 to 63, so $`|\mathcal{C}_L|=2^{140.7}`$. A difference $\bar{c}\ne 0$ has $\Vert\bar{c}\Vert^2\le 864$, and hence algebraic norm at most $864^{64}$. That is below $q^{16}$, the norm of a prime over $q$, so $\bar{c}$ is a unit modulo $q$.

Messages are blinded by fixed $R^{+}$-linear maps. The maps $U_0,\ldots,U_4$ take the blinder rows to $R_q^{+}\otimes\mathbb{K}$, and $`\gamma_0,\ldots,\gamma_{23}`$ take the mask rows to $R_q^{+}$.

### The two rounds

1. The prover sends $`m_1=(t_j,G_j,G')_{1\le j\le 4}`$: commitments $t_j$ to the four columns, and the first coordinates $G_j$ and $G'$ of the blinders. The challenge is $\rho_1=(\tau,\xi,\kappa,\nu_0,\sigma,\mathsf{x})$. Its first five entries are in $\mathbb{K}$, and $\mathsf{x}$ consists of independent short ring elements $`\mathsf{x}_I=b\pm\sum_{k=1}^{13}b_kX^k+b'X^{64}`$ for $`I<1284`$. Here the $b_k$ are uniform bits, and $b$ and $b'$ are uniform on $[-38,37]$.
2. The prover sends $`m_2=(t_0,u_{j,e},\mathsf{h}_{ij})`$, for $0\le i\le j\le 4$ and $`e<24`$. These are a commitment to a masking column $W_0$, the random combinations of each column's rows, and the coefficients of a quadratic form, which [Beullens and Seiler](https://eprint.iacr.org/2022/1341) call garbage terms in LaBRADOR. The challenge is $`c\in\mathcal{C}_L^4`$, with $c_0=1$, and the response is $z=\sum c_jW_j$.

With $i$ running over the data rows, the random combinations are

```math
\mathsf{u}_e(W)=\mathrm{Tr}\sum_i\mathsf{x}_{e+4i}W_i+\gamma_e(W).
```

The quadratic form gathers all the other tests under random weights. Data row $i=9t+l$ has the weight $`\mathsf{k}_i=\tau^{l+1}\sum_{k<36}(\kappa\eta^i)^k`$, where $\eta=\omega^4$, and step $l$ of chain $j$ has the weight $`\tau_{j,l}=\tau^{8j-7+l}`$. Lanes are weighted by $`\lambda=\sum_{k=1}^{114}\xi^kX^k`$, and by the same sum $\lambda'$ over the other lanes. Thus $`\langle y\rangle=\mathrm{ct}\,\mathrm{Tr}(\lambda^{*}y)`$ is a random combination of lanes 1 to 114 of $y$. Write $E_l(J)$ for the value of $E_l$ when every row is $J$. The form is

```math
F(z;c)=\mathrm{Tr}\sum_i\mathsf{k}_iz_iz_i^{*}+\sum_jc_j\ell_j(z),
```

where $\ell_0=U_0$ and, for $j\ge 1$,

```math
\ell_j(W)=\mathrm{Tr}\Big[\nu_0^{-j}\big(\lambda^{*}\sum_l\tau_{j,l}E_l(W)+s_jX^{-1}W_{315}\big)+(\sigma\lambda'-J)^{*}\sum_i\mathsf{k}_iW_i\Big]+U_j(W)+\nu_0^{-j}U_0(W),
```

```math
s_j=\sum_l\tau_{j,l}\langle E_l(J)-2\tilde{x}_{j,l}\rangle+[j<4]\tau^{33+j}-[j>1]\tau^{32+j}.
```

To read this, substitute $z=\sum c_jW_j$. The coefficient of $c_j^2$ involves $W_j$ alone, and its first coordinate is a weighted sum of the tests on that column. The term in $`J^{*}`$ completes each row's sum of squares to $\sum w_k(w_k-1)$, and the term in $\sigma\lambda'$ picks up any cell outside lanes 1 to 114. The term in $E_l$ tests the chain. The term in $s_j$ corrects that test for the sign, and compares the signs of neighboring columns.

All messages are values of field lanes of one page $M$, with $m_1$ in the rows below 384 and $m_2$ in the rest; nonces are cells too. So we write $`m_1=M_{<384}`$ and $`m_{\le 2}=M`$, and the prehashes are $`A'M_{<384}`$ and $A'M$. The oracle queries are $`q_1=(\mathrm{id}_L,x,d_1)`$ and $q_2=(q_1,d_2)$, where $`\mathrm{id}_L`$ fixes the parameters, the matrices, $B$, the layout and the expansion of challenges. The record is $q_2$ with both challenges. A last *link query* $\zeta=(q_2)$ returns the leaf's tag and a uniform $u\in\mathbb{K}$, which goes into its fingerprint. As $q_1$ binds no context, a leaf can be replayed, and a graph with repeats proves a set of statements rather than a multiset.

A leaf body $(M,z)$ over $\mathbb{L}$ is *valid* if the following hold.

- (L1) Both parts are tight, $\Vert M\Vert^2\le S^{(0)}$ and $\Vert z\Vert\le\beta_L=2^{21.18}$.
- (L2) The word test passes, and the page has the digests $d_1$ and $d_2$.
- (L3) Modulo $q$, we have $`A_Lz=t_0+2^{10}\sum_{j\ge 1}c_jt_j`$, $`\mathsf{u}_e(z)=\sum_jc_ju_{j,e}`$ and $`F(z;c)=\sum_{i\le j}c_ic_j\mathsf{h}_{ij}`$.
- (L4) The tests add up: $`\sum_{j\ge 1}\nu_0^j(\mathrm{ct}\,\mathsf{h}_{jj}-G_j)=G'+\sum_{j,l}\tau_{j,l}\langle E_l(J)-\tilde{x}_{j,l}\rangle`$.
- (L5) For $`a<21`$, the combination $`v_a=\sum_{j\ge 1}u_{j,a+j-1}`$ has centered coordinates in the *window* $[-2^{20},2^{20})$.

A leaf has no symbol to match, so we say that any valid body *fits* $\zeta$.

### The honest prover

Soundness does not depend on this prover, which is meant to satisfy the hiding assumption of Section F.

The blinder, mask and error rows and the column $W_0$ are discrete Gaussians. Their standard deviations are 100 on blinder and error rows and 110 on mask rows, and in $W_0$ they are 11,000, 10,500 and, on data rows, 5,300. The coordinates of the $U_i$ are distinct entries of $\mathrm{Tr}(B_Uy)$ and $\mathrm{Tr}(X^{64}B_Uy)$, where $y$ is the blinder rows and $B_U$ is uniform and public. Each $\gamma_e$ reads three such traces of mask rows as digits in base 28.

One secret bit decides whether the data rows of all four columns are complemented. For $j\ge 1$, the low 10 bits of $A_LW_j$ move into the error rows, which leaves $2^{10}t_j$. The other messages are $`G_j=\mathrm{ct}\,U_j(W_j)`$, $`G'=\sum_{j\ge 1}\mathrm{ct}\,U_0(W_j)`$, $t_0=A_LW_0$ and $`u_{j,e}=\mathsf{u}_e(W_j)`$, and $`\mathsf{h}_{ij}`$ is the coefficient of $c_ic_j$ in $F(z;c)$.

Once centered, the data rows of $z$, the $`u_{j,e}`$ and the $\gamma_e(W_0)$ are shifted by an amount that depends on the witness, in a direction given by the secret bit. One two-sided rejection step removes the shift, as in the bimodal Gaussians of [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383). Lyubashevsky, Nguyen and Plançon also commit to such a secret sign, in their range proof, and cut the low bits of a commitment, as Dilithium does. Tests on public data follow, and a failure restarts the try. Two public filters are set to cap the shift for every witness, and validity does not test them. They bound operator norms of the $`\mathsf{x}_I`$, where a failure restarts the try, and of $c$, where a failure takes the next nonce.

All randomness comes from a PRF, under the index of the try. Its key is hashed from the seed, the parameters, the statement, the witness and 32 fresh bytes. If those are fixed and the prover's program changes, our leaf can reveal its witness (Section F).

### Soundness

Could a row with large coefficients make all 21 combinations short? To do so often, it would have to be congruent to a small fraction $n/g$. If $g=1$, the row is too short for $\sum_kw_k(w_k-1)$ to wrap around to zero. If $g>1$, the challenge has to cancel the denominator, and few challenges do.

**Lemma 4 (gap).** Fix $y_a\in R_q^{+}$, and rows $w_I\in R_q$ for $I\le 1263$ that are supported on lanes 1 to 114. Suppose that $`\sum_kw_{I,k}(w_{I,k}-1)=0`$ modulo $q$ for each $I$, and that not all of them are bit rows. Then the probability that $`y_a+\mathrm{Tr}\sum_I\mathsf{x}_{a+I}w_I`$ lies in the window for all $`a<21`$ is at most $`76^{-21}<2^{-131.2}`$.

*Proof.* Let $`w=w_{I^{*}}`$ be the last row that is not a bit row. In combination $a$ it meets $`\mathsf{x}_{I^{*}+a}`$. Fix all the signs $\pm$ and all $`\mathsf{x}_I`$ outside $`I^{*},\ldots,I^{*}+20`$, and expose these 21 in increasing order. Let $\mathcal{S}$ be the set of values of $`\mathsf{x}_{I^{*}+a}`$ for which some choice of the later ones puts combination $a$ in the window. It is enough to show that $\mathcal{S}$ has probability at most $1/76$, so suppose that it has more.

The later entries meet only bit rows, and changing them moves a coordinate by at most $`20\cdot 2\cdot 163<2^{13}`$. So each difference $\delta$ of two elements of $\mathcal{S}$ has $`\mathrm{Tr}(\delta w)\equiv\epsilon_{\delta}`$, with coordinates at most $\mathsf{E}=2^{21}+2^{13}$ in size.

*The row is a small fraction.* As $b$ and $b'$ take 76 values each, $\mathcal{S}$ has two elements that differ only in $b$, and two that differ only in $b'$. Their differences are $\mathsf{d}$ and $\mathsf{d}'X^{64}$, with $`0<\mathsf{d},\mathsf{d}'<76`$. Between them, $\mathrm{Tr}(w)$ and $\mathrm{Tr}(X^{64}w)$ list $`w_k-w_{128-k}`$, $`-(w_k+w_{128-k})`$ and $`-w_{64}`$. Solving for $w$ gives $w\equiv n/g$ in lowest terms, where $g\mid 2\mathsf{d}\mathsf{d}'$, $`\Vert n\Vert_{\infty}\le 150\mathsf{E}`$, and $n$ has the support of $w$. For every $\delta$, both sides of $`g\epsilon_{\delta}\equiv\mathrm{Tr}(\delta n)`$ are below $2^{37}$, so they are equal.

*Suppose that $g=1$.* Then $`n_k^2+n_{128-k}^2\le\mathsf{E}^2`$ for $`0<k<64`$, and $`n_{64}^2\le\mathsf{E}^2`$. So $`\sum_kn_k(n_k-1)\le 64\mathsf{E}^2+114\mathsf{E}<2q`$. This sum is even, nonnegative and divisible by $q$, so it is 0. That makes $w$ a bit row, which it is not.

*Suppose that a prime $\wp$ divides $g$.* Fix $b'$, so that differences have degree at most 13. Because rows stop at lane 114, the product $\delta n$ has exponents 1 to 127 and does not wrap. Its trace vanishes modulo $\wp$, so modulo $\wp$ it is palindromic: unless it is zero, its highest and lowest exponents add to 128. As $n\not\equiv 0$, the $\delta$ with this property form a space over $`\mathbb{F}_{\wp}`$ in which the highest and lowest exponents have a constant sum. At most 7 degrees can then occur, so the space has dimension at most 7, out of 14. Hence seven coordinates of an element of $\mathcal{S}$ are fixed modulo $\wp$ by the others, and each takes the required value with probability at most $1/2$. So $\mathcal{S}$ has probability at most $`2^{-7}<1/76`$, again a contradiction. ∎

Since $F$ is quadratic, extraction needs three values of each $c_j$. A *partner* of a body is a second body with which it gives a view.

**Theorem 1 (leaf).**

- (i) $K+1$ valid bodies with one $d_n$ and distinct $`m_{\le n}`$ give a solution.
- (ii) A view has $A_LW_j=2^{10}t_j$ and $`\mathsf{u}_e(W_j)=u_{j,e}`$ modulo $q$.
- (iii) Two different views of column $j$ under one $m_1$ give a solution.
- (iv) There is a set $`\mathrm{Bad}_L(x,m_1,W)`$ of first challenges, of probability at most $2^{-131.2}$, with this property. Let $o$ be a valid body at $`\rho_1\notin\mathrm{Bad}_L`$, with $\nu_0\ne 0$. Let each $W_j$ be a view at $o$ through two partners, with three distinct values of $c_j$. Then $W_j$ or $J-W_j$, modulo $q$, is a witness for $x_j$.

*Proof.* (i) $`M_{<384}`$ is tight and no longer than $M$, so Lemma 2(b) applies.

(ii) Subtract the two instances of (L3), and divide by $\bar{c}$, which is a unit of $R_q^{+}$.

(iii) If $\bar{z}/\bar{c}\ne\bar{z}'/\bar{c}'$, then $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is a nonzero kernel vector of $A_L$, and four tight denominators clear it. As in Theorem 1(iii) of [the forgetting merge](module-sis-forgetting-merge.md), it has $`\mathrm{gm}\le\sqrt{1728}\sqrt{8}\,\beta_L`$. The cleared vector has norm below $`2^{2.04+6.88+21.18+4.73}<2^{34.9}`$.

(iv) The three responses are $z+\delta W_j$ for $`\delta\in\{0,\delta',\delta''\}`$, whose differences are units. The third equation of (L3) is a quadratic in $\delta$ with these three roots, so its leading coefficient vanishes:

```math
\mathsf{h}_{jj}=\mathrm{Tr}\sum_i\mathsf{k}_iW_{j,i}W_{j,i}^{*}+\ell_j(W_j).
```

Now (L4) says that $\Pi_L(\rho_1)=0$, for a polynomial $\Pi_L$ of degree below 208 that is fixed by $(x,m_1,W)$. If $\Pi_L\ne 0$, let $`\mathrm{Bad}_L`$ be its zero set. Otherwise every coefficient vanishes, and the tests separate because their monomials are all distinct. For lanes $l'$, they are $\nu_0^j\tau^{l+1}\kappa^k$ and $\nu_0^j\tau^{l+1}\kappa^k\sigma\xi^{l'}$ for the rows, $\nu_0^j$ and 1 for the blinders, $`\tau_{j,l}\xi^{l'}`$ with $l'\ge 1$ for the chains, and $\tau^{34},\tau^{35},\tau^{36}$ for equal signs.

Take the rows first. Fix $(j,l)$, and let $\epsilon_t$ be the sum of squares of row $t$ minus its sum on lanes 1 to 114, or else its cell in one of the other lanes. The coefficient at $\kappa^k$ is $\eta^{lk}\sum_t\epsilon_t(\eta^9)^{tk}$. This is a Fourier transform of size 36, so every $\epsilon_t$ is 0.

Put $`w_{4i+j-1}=W_{j,i}`$, with 0 where there is no data row. By (ii), the $v_a$ of (L5) have the form of Lemma 4. If some row is not a bit row, let $`\mathrm{Bad}_L`$ be that lemma's event. So outside $`\mathrm{Bad}_L`$ all are bit rows, and the chains' coefficients give

```math
E_l(W_j)+\varsigma_j\big(E_l(J)-2\tilde{x}_{j,l}\big)=E_l(J)-\tilde{x}_{j,l}
```

on lanes 1 to 114. All terms are below $2^{23}$, so this holds over $\mathbb{Z}$. The witness is $W_j$ if $\varsigma_j=1$, and $J-W_j$ if $\varsigma_j=0$. ∎

## C. The node

### The node that we start from

Section C of [the forgetting merge](module-sis-forgetting-merge.md) specifies the node in full. In outline, it proves a list of *claims* about its $P$ columns. Each claim says that some expression in their lanes sums over $\mathbb{H}$ to a constant, and each has an exponent $e$. There are three rounds.

1. The prover sends the commitments $t_j$ and the small parts of the copies. For each *gated* column, one whose norm must be bounded, it also sends the autocorrelation $g_j$, whose constant coefficient is the squared norm. The challenge is $\rho_1=(\tau,\xi,\sigma,\nu_0,\kappa,\psi)$. Under the weights $\tau^e$ the claims add up to one, $\Sigma(\Phi)=C_0$, where $\Sigma$ is the sum over $\mathbb{H}$, extended to rational functions.
2. It sends a polynomial $f$, which should be $\Phi$. The challenge is $\rho_2=(r,\theta)$.
3. It sends $y_j=W_j(r)$ and $v_j=\psi W_j$. The challenge is a short $c_j\in\mathcal{C}$ for each column, and the point $a$ of the symbol $s$. The response is $z$.

A body is valid if (K1) its pages and $z$ are tight and short, (K2) it has the right digests, (K3) the $g_j$ and $v_j$ of gated columns are in range, (K4) $z$ agrees with the $t_j$, $y_j$ and $v_j$, and (K5) four kinds of scalar check pass. These check (V1) some powers in the copies, (V2) the fingerprints, (V3) that $f$ sums to $C_0$, and (V4) that $f(r)=\Phi(r)$. Tops are checked by the stricter *decider*, which asks for integers and caps some sizes.

The *program* is the sequence of products and quotients over $\mathbb{K}$ that computes (V1)–(V4). A parent reruns its child's program in *wire columns*. Any value that the program obtains from a page is a *site*, and the parent *lifts* each site to an expression summing to that same value, the *native* one. Weights in these expressions come in two kinds, each a function of the child's *bases*: challenges and their powers, some from its record and some copied in its own messages. A *geo factor*, a geometric sum $\sum_ib^iY^{-\iota i}$, evaluates coefficients at a base $b$. A *ker factor*, a Lagrange kernel, evaluates values on a coset at a base. Each kind is written in closed form, as quotients in a base and its power, and this gives $\Phi$ denominators, its *divisors*.

The *entry* $E(\zeta)$ of a child's link query $\zeta$ is what a true copy must hold. By contrast, a node's *own* values and weights depend only on its own record, so no false copy can disturb them.

### Shapes, pages and queries

Our node has no statement of its own and no dummy for an empty slot. It has $P=28$ columns. Each *slot* $`\ell\in\{0,1\}`$ owns 12, and four shared columns hold 32 BLAKE3 calls, 16 per slot. A *node slot* holds one node, at *position* $4\ell$. A *leaf slot* holds four leaves, at positions $4\ell+n$ for $`n<4`$. The kinds of the two slots are the node's *shape*. The identifier $\mathrm{id}$ fixes the parameters, the program, the shape and the shapes of child nodes, cut ones included.

There are five pages: $m_1=(M_a,M_b,M_c)$, $m_2=M_2$ and $m_3=M_3$. The new page $M_c$ holds the small copies, and its last row is a nonce. The symbol of a body $o$ is $s=P_o(a)$, for a polynomial that packs its lanes three at a time. With $W^{[l]}$ for lane $l$ of $W$,

```math
P_o(Y)=\sum_{l<128}\Big[Y^{ml}\big(z^{[l]}+\mathsf{t}M_a^{[l]}+\mathsf{t}^2M_b^{[l]}\big)+Y^{m(128+l)}\big(M_c^{[l]}+\mathsf{t}M_2^{[l]}+\mathsf{t}^2M_3^{[l]}\big)\Big].
```

Its $k=256m$ coefficients are the body's *word*.

The claims also read 28 public columns, the *tables* $T_n$, three of them with entries over $\mathbb{K}$. Their values $y_n^T=T_n(r)$ are not messages. Validity uses the true values, and a parent proves its child's in an ungated column $\mathsf{T}$.

The oracle queries are

```math
q_1=(\mathrm{id},\mathrm{tg}_0,\ldots,\mathrm{tg}_7,d_1),\qquad q_2=(q_1,d_2),\qquad q_3=(q_2,\mathrm{fp}_0,\ldots,\mathrm{fp}_7,d_3,\mathrm{ctr}),
```

with a tag and a fingerprint for each position and a 24-bit counter. Tag and fingerprint are zero at the three positions that a node slot does not use. The link query is $\zeta=(q_3,s)$. In each query, the previous one is represented by a 256-bit *chain block* of its answer. The answer to $q_3$ also has a 14-bit *work block* that must vanish, which the prover arranges by varying $\mathrm{ctr}$. This grinding, as in [Ben-Sasson's ethSTARK](https://eprint.iacr.org/2021/582), gives the factor $2^{-14}$ in the solver's time.

A second oracle expands $\psi$, $\mathsf{x}$ and $c$ from the chain block and the type of the query, as its *seed*, each $c_j$ from a part of the output that no other reads. A challenge is *degenerate* in the cases that the forgetting merge lists, and also if $`\xi\in\mathbb{F}_q`$ at a node or $\nu_0=0$ at a leaf.

### The leaf slot

A leaf's column has 354 rows and a node's has 1,296, so four responses almost fit when interleaved, with leaf $n$ in rows $4i+n$. The slot has three planes $Z_0,Z_1,Z_2$, a column $Z_x$ for the overflow, and the four leaves' pages. These eight are gated. Two bit columns and two quotient columns complete it.

A leaf's response is $Z_0+32Z_1+1024Z_2$ at the 281 data indices and at the 36 indices $9t+8$. Its other 37 rows are the same combination of three sets of rows of $Z_x$. That response and the leaf's page form its *slot body*.

A leaf's entry $E(\zeta)$ has three parts. A vector $\mathsf{X}$ of 128 cells lists 27 elements of $\mathbb{K}$: challenges and their powers, the scalars of $\ell_j$ and (L4), $u$, and $d_1,d_2$ in 40-bit words. Then come the four $c_j$. Last are the $`\mathsf{x}_I`$, in row $I+n$ of 16 lanes of $M_c$.

| Exponent of $\tau$ | Claim of a leaf slot |
| --- | --- |
| 1–4 | autocorrelations of $Z_0$, of $Z_1$, and of the low and the top rows of $Z_x$, with bounds of 14.6, 14.6, 3.5 and 3.04 million; the top rows are those with the factor 1024, and the low rows all the others |
| 5 | the response is 0 at indices 316 to 322, with row weights $L_i(\kappa)$ |
| 10–51 | $v_a+2^{20}$ has 21 bit planes, two values per claim |
| $64(n+1)+0,\ldots,3$ | for leaf $n$: (L3) at $X=\xi$, with quotients; (L4) |
| $+4,+5$ | the bits of $`A'M_{<384}`$, as a product with tables, and of rows 0 to 2 of the page's commitment |
| $+6,+7$ | autocorrelations of the page (bound $S^{(0)}$) and of the leaf's rows of $Z_2$ (1.74 million) |
| $+10,\ldots,+28$ | the digest claims |

In (L3), the weight $`\mathsf{k}_i`$ is a selector for the step $l$ times a geometric quotient in the copied $\kappa$ and $\kappa^{36}$. Likewise $\lambda$ and $\lambda'$ are geometric quotients, with divisors $\xi'\xi^{\pm 1}-1$, where $\xi'$ is the copy of the leaf's $\xi$. An equation under a trace is tested before the trace, with free cells for an element $y=-y^{*}$. [The layout](../../code/recursion/depth-tolerant-merge/layout.md) gives the places of all messages, tables and bits.

The *digest claims* say three things. At the coefficients that $B_2$ or $B_3$ keeps, the sum of products equals the words plus $q'$ times range-checked quotients, with free cells elsewhere. The word test holds, by counts of bits with a 4-bit slack. And the output bytes of the hash calls equal the copied digests.

### The node slot

A node slot has the planes $Z_0,Z_1$ and the child's five pages. These seven are gated, and the pages with $Z=Z_0+64Z_1$ form the slot body. It also has $\mathsf{T}$, two bit columns and two wire columns. These last hold the gates' lanes $\mathsf{a},\mathsf{b},\mathsf{c}$ and the lane $\mathsf{I}$ of copied values, and the $`\mathsf{X}_n`$ in $m_1$ stand for the child's bases.

Its claims adapt those of [the forgetting merge](module-sis-forgetting-merge.md), whose claim numbers and format we use. Primes mark the child, except in $\mathbf{a}'$, $q'$ and $A'$.

**The node-slot claims.** For each shape named in $\mathrm{id}$, the claims of a node slot include the following.

- (a) *Shared form.* Claims 49–57, 62 and the hash claims. These give the autocorrelations of the seven gated columns, with bound $S^{(1)}$ for $Z_1$ and $S^{(0)}$ otherwise. They make each $`\mathsf{X}_n`$ equal to its cell of $\mathsf{I}$ or of the child's first-round pages. They include the bit test on all lanes of the bit columns and on the tested hash lanes, the XOR triples and the word equations. They set $\mathsf{ab}=\mathsf{c}$ on every gate row, and $`\mathsf{I}_{\mathrm{one}}=1`$.
- (b) *Fold and symbol.* Claims 1–3 at $P=28$, and claim 6 with $`Z+\mathsf{t}M'_a+\mathsf{t}^2M'_b`$ and $`M'_c+\mathsf{t}M'_2+\mathsf{t}^2M'_3`$ as its two parts.
- (c) *Tables.* Claim 4 for each of the 28 tables, with $y_n^{\prime T}$ read from reserved places of the column $\mathsf{T}$. Every site of the child's program on $y_n^T$ is lifted to these places.
- (d) *Ranges.* Claims 21–48 for each slot of the child, by its kind. For a node slot they range-check seven $g'$, then $`v'_{Z_0}+64v'_{Z_1}`$ with 30 bit planes, and five $`v'_j`$ with 26. For a leaf slot they range-check twelve $g'$, with the bounds of the table above, and eight $`v'_j`$ with 26 planes.
- (e) *Prehashes.* For each of the five pages, 48 bit planes spell rows 0 to 2 of its commitment.
- (f) *Digests.* The digest claims for $n=1,2,3$, on the bit planes of (e) for the three, one and one pages of round $n$. One set of bit rows for each $o_n$ serves $B_2$ in rounds $n$ and $n+1$, $B_3$ and the word test. The value $e_n$ is read from the message lanes of the slot's $`n`$th pair of hash calls, whose output is compared with $`d'_n`$. In both kinds of slot, $\mathbf{a}$ and $\mathbf{a}'$ are centered, range-checked quotients and slacks are spelled by cells of the bit columns, a word plus $q'$ times its quotient has size below $2^{43}$, and digests are compared in words of at most 40 bits.
- (g) *Wiring.* There is one equation per operand of the program for the child's shape, and the numerator of an *inverse gate*, a quotient of 1, is $`\mathsf{I}_{\mathrm{one}}`$. On every row that a quadratic or bilinear site reads, equations set $\mathsf{a},\mathsf{b}$ to the fixed sites $`\mathsf{A}_u,\mathsf{B}_u`$ or to 0, and set $\mathsf{c}$ to $`\mathsf{C}_u`$ wherever $`\mathsf{B}_u`$ is a site. Further equations set the child's (V1)–(V4) to zero, with one (V2) per used position.
- (h) *Copy.* The entry lists the bases, 1, $s$, the own values, $\psi$, $c$ and the digest words, at fixed places of $\mathsf{I}$ and of the rows below 1,295 of the slot's 64 lanes of $M_c$. Other places are 0. Claims read the copy only in $\mathsf{I}$ and these rows. In each geo or ker factor, the second base is the required power of the first in the entry, or the pair is one of (V1). (P3) below holds for $y_n^T$ too.

Items (a) and (d)–(f) have own weights only.

### Fingerprints and validity

Position $b$ has 16 lanes of $M_c$, which the node's challenges compress to $`\mathsf{m}_b=\sum_{i<1295}L_i(\nu_0)\sum_{l<16}\xi^lM_{c,i,16b+l}`$. The fingerprints of a node in slot $\ell$ and of a leaf at position $b$ are

```math
\mathrm{FP}=\mathsf{I}(r)+\sum_{b<4}\theta^{b+1}\mathsf{m}_{4\ell+b}\qquad\text{and}\qquad\mathrm{FP}=\mathsf{X}(\xi)+\sum_j\theta^jc_j(\xi)+\theta^5\mathsf{m}_b.
```

Section D uses two properties. First, the weights of distinct cells are linearly independent, of degree at most 1,310 in $\rho_1$ and below $m$ in $\rho_2$. Second, the link query's random $u$ occurs once, in the part free of $\theta$, as $L_i(r)u$ for a node or $\xi^{69}(u_0+u_1\xi+u_2\xi^2)$ for a leaf. At non-degenerate challenges both are bijections of $\mathbb{K}$. This is why $`\xi\in\mathbb{F}_q`$ counts as degenerate.

A node's body is *valid* if (K1)–(K5) hold on $z$ and the five pages, with the digests of Section A and these changes. In (K3), a leaf slot has twelve $g$, and each of its eight $v_j$ lies in $[-2^{25},2^{25})$. (V2) has one equation per used position. (V4) is waived if a divisor of the first or second kind in (P2) below vanishes at $r$ or $\xi$, while the divisor of an inverse gate must be nonzero.

### Admissible programs

The program computes claims that describe a child's program, so it is found as a fixed point, by the iteration of Lemma 7 of [the forgetting merge](module-sis-forgetting-merge.md) run on the three shapes together. In the prototype it has 954 to 962 gates, of 1,620 gate rows. The theorems hold for every list of claims and program with the five properties below, which we call *admissible*. The first four can be read off the list: they concern exponents, weights, divisors and degrees. The fifth says that the gates compute what the list says. [A test program](../../code/recursion/depth-tolerant-merge/program_test.out) counts the divisors, reads and degrees of the prototype's list, which are within these bounds, and probes (P1) with altered cells.

- (P1) *Separation.* Terms and constants are free of $\tau$, and claims have distinct exponents. A leaf slot uses those of the table, and a node slot uses 1–5, 7–86 and 140–3,600; slot 1 adds 8,192. The bit test uses 6, and the hash equations use 16,385–16,628. Several equations under one exponent are separated by own weights. These are linearly independent over the field that $\mathbb{K}$ and the challenges in the equations themselves generate. Where a quotient by $\xi^{128}+1$ occurs, these are powers of $\sigma$, with one quotient each. Numerical constants are own values. A cell of one child's copy or slot body meets only that child's claims, or a *shared* claim: the bit test, the hash equations, and in a leaf slot the claims at 1–5 and 10–51. Shared claims and all autocorrelations have own weights only.
- (P2) *Divisors.* A divisor is of one of three kinds: a nonzero Laurent polynomial in $Y$ whose coefficients are fixed by $m_1$; one of at most 16 values $\xi'\xi^{\pm 1}-1$ with $\xi'$ fixed by $m_1$; or, in an inverse gate, a value fixed by $m_1$. Neither (V1)–(V3) nor the operands of quotients use a quotient.
- (P3) *Reads.* Every read of $y_j$ uses the node's own $\xi^{\pm 1}$, constants, or one of two copied pairs per node slot whose power relation (V1) asserts. (V1) itself reads pages with constant weights only.
- (P4) *Degrees.* Fix $m_1$, with nonzero divisors of the third kind, and columns $W$ over $R_q$. Multiply $\Phi$ and $C_0$ by $\xi^{320}$ and by the divisors of the second kind. The results $\Phi^{\circ}$ and $C_0^{\circ}$ are polynomials of degree below $2^{14.3}$ in $\tau,\xi,\sigma,\nu_0,\kappa$, whose coefficients lie in $\mathbb{K}(Y)$ and $\mathbb{K}$ and are fixed by $(m_1,W)$. A monic $\mathsf{d}\in\mathbb{K}[Y]$ of degree at most 2,150, fixed by $m_1$, vanishes at every nonzero root of a divisor of the first kind, and $\mathsf{d}\Phi^{\circ}$ is a polynomial in $Y$ of degree below $\deg\mathsf{d}+3m$.
- (P5) *Gates.* The list includes the claims of the two kinds of slot, with the hash lanes of the forgetting merge on 32 rows per call. The program computes (V1)–(V4) for it, as in Lemma 5(c) of [the forgetting merge](module-sis-forgetting-merge.md), and native and lifted sites correspond as in Lemma 4 there.

### Soundness

The heart of the next theorem is (iv): wherever the copy is true, the node's columns hold a valid body of the child. This must hold whatever the other copies are, since any sibling may be cut, and then nothing ties its copy to a true record.

**Theorem 2 (node).** Let the program be admissible.

- (i) $K+1$ valid bodies with one $d_n$ and distinct $`m_{\le n}`$ give a solution.
- (ii) A view has $AW_j=t_j$, $W_j(r)=y_j$ and $\psi W_j=v_j$ modulo $q$.
- (iii) Two different views of column $j$, at bodies with one $m_1$, give a solution.
- (iv) There are sets $`\mathrm{Bad}_1(m_1,W)`$ of probability at most $(2^{14.3}+16)/|\mathbb{K}|$ and $`\mathrm{Bad}_2(m_{\le 2},\rho_1,W)`$ of probability at most $2^{13}/|\mathbb{K}|$ with this property. Let $o$ be valid at non-degenerate challenges outside both, with a view $W_j$ for every $j$. Suppose that the copy at a position is $E(\zeta)$, where $\zeta$ has non-degenerate challenges and the kind and shape named in $\mathrm{id}$. Then that position's slot body *fits* $\zeta$, whatever the other copies: it is valid for the record in $\zeta$ and, for a node, has the symbol $s$.
- (v) At a valid body with views of the wire columns, the fingerprint of each used position is FP of its copy.
- (vi) $K+1$ valid bodies for one record with distinct words give a solution, and a valid body is computed from its word.

*Proof.* Part (i) is Lemma 2(b). Parts (ii), (iii), (v) and (vi) are proved as in Theorem 1 of [the forgetting merge](module-sis-forgetting-merge.md), since the ring, the matrices $A$ and $A'$, the set $\mathcal{C}$ and the bounds on pages and responses are the same; for (v), a leaf's copy lies entirely in $m_1$. For (iv) we follow the steps of that proof.

*The bad sets.* If a divisor of the third kind is zero, no body with this $m_1$ is valid, and both sets are empty. Otherwise put $\Pi^{\circ}=\Sigma(\Phi^{\circ})-C_0^{\circ}$, where $\Sigma$ acts on the coefficients in $\mathbb{K}(Y)$. As $\Sigma$ is $\mathbb{K}$-linear, $\Pi^{\circ}(\rho_1)$ is also what we get by substituting $\rho_1$ first. The set $`\mathrm{Bad}_1`$ holds the $\rho_1$ at which a divisor of the second kind vanishes, at most 16 values of $\xi$, and the zeros of $\Pi^{\circ}$ if that is nonzero. If it is zero, consider the *items*: $`W_{Z_0}+64W_{Z_1}`$ and the pages in node slots, and the gated columns in leaf slots. If their stack is loose, $`\mathrm{Bad}_1`$ holds the event of Lemma 3 for them, whose probability $2^{-130.9}$ is below $2^{14.3}/|\mathbb{K}|$. For $\rho_1$ with $\xi\ne 0$ and no such pole, $`\mathrm{Bad}_2`$ holds the roots $r$ of $\mathsf{d}$, and of $\mathsf{d}\cdot(f-\Phi)$ if that is nonzero. By (P4) they number at most $2\cdot 2150+3m<2^{13}$.

*All claims hold.* Outside the two sets no divisor vanishes, so nothing is waived. By (ii) and (P5), (V4) gives $f(r)=\Phi(r)$, so $f=\Phi$ in $\mathbb{K}(Y)$. Then (V3) gives $\Pi^{\circ}(\rho_1)=0$, and so $\Pi^{\circ}=0$ identically. By (P1) every claim holds as an identity of rational functions in the other challenges, and splits into its equations. In particular the shared claims and the autocorrelations hold, whatever the copies: the bit columns hold bits, and the hash lanes compute $h$ by Lemma 6 there.

*Norms.* Step 3 there shows that a view's squared norm is the one that its $g$ declares. Here some $g$ read only a selection of rows. But selecting rows is $R$-linear and each $g$ reads one column, so the step holds verbatim with $`\sum\bar{z}_i\bar{z}_i^{*}`$ taken over the selected rows. The selections cover every row of every gated column, even the rows of cut leaves: $Z_x$ splits into low and top rows, and $Z_2$ into the rows of the four leaves. So every gated column has $`\Vert W_j\Vert^2\le S^{(0)}<2^{26}`$, and a leaf's response has squared norm at most

```math
10^6\big[(33\sqrt{14.6}+1024\sqrt{1.74})^2+(\sqrt{1025\cdot 3.5}+1024\sqrt{3.04})^2\big]\le\beta_L^2.
```

*Denominators.* Step 4 there covers node slots, with the same bound $`2^{46.3}<q`$. A gated column of a leaf slot has $`\Vert W_j\Vert<2^{13}`$ and $\Vert v_j\Vert\le 2^{28.5}$, so $`\mathrm{gm}(v_j-\psi W_j)<2^{31.2}`$. This element vanishes modulo $q$, and is cleared by $\bar{c}$ and two tight denominators, which cost a factor $2^{5.91}$. By Lemma 1(a) there it is zero, so $\psi W_j$ is integral. This holds for every item. As we are outside the event of Lemma 3, the stack is tight, and so is every vector of integral combinations of its rows. This gives (K1) and (L1).

*Digests.* All operands are bits, and the constrained sums are below $`57344\cdot 2^{31}+2^{43}<q`$, so the digest claims hold over $\mathbb{Z}$. The counts of bits give the word test, and Lemma 2(a) makes the words canonical. The words in which digests are compared are below $q$. With a true copy, this gives (K2) and (L2).

*A true copy of a node.* Step 5 there applies. The ties of item (a) make the $`\mathsf{X}_n`$ the child's bases. By (P3) the child's (V1) follows from sites with constant weights, and then every geo and ker factor is a polynomial, so every lifted term sums to its native value. The cells of $\mathsf{T}$ equal $T_n(r')$ by item (c). By (P2), induction over the gates gives (V1)–(V3), and (V4) unless a divisor of the child vanishes. An inverse gate has a nonzero divisor because $`\mathsf{I}_{\mathrm{one}}=1`$. Items (b) and (d) give (K4), the symbol and (K3).

*A true copy of a leaf.* The copied powers are true, so by Lemma 4(b) of the forgetting merge the geometric quotients are polynomials, and by (P1) no other leaf's divisor enters this leaf's claims. The row weight then has the values $`\mathsf{k}_i`$ on the leaf's rows with $`l<8`$, and 0 elsewhere. Among those rows, indices 316 to 322 hold no data, and claim 5 makes them 0. On data rows the $`\mathsf{u}_e`$ read rows up to 1,286 of $M_c$, and so never the nonce. Reduction modulo $\xi^{128}+1$ gives (L3), and the other claims give (L4) and (L5). ∎

### Objects

Give a leaf weight 1 and a node weight 4, roughly in proportion to their bodies. An object is an acyclic graph whose tops carry bodies and weigh at most 7 in all. It keeps these bytes on chain.

| Part | What it keeps | Bytes |
| --- | --- | --- |
| A leaf | $x$; $d_1$ and $d_2$ | 456 + 42 |
| A node | a shape byte, three digests and the counter | 67 |
| An *active* (uncut) edge to a node | $s$ | 18 |
| A child that occurs again | its number | 2, and one mask byte for each node with a repeat |
| A cut position | $(\mathrm{tg},\mathrm{fp})$ | 32, and one mask byte for each node with a cut |

**Verify** works from the leaves up, as in the forgetting merge. It derives each record, tag and fingerprint, and runs the decider at the tops or, at a sealed top, checks the final proof against the record that it derived. Here it also tests work blocks, kinds and shapes, and it refuses a cycle, tops that weigh more than 7, and an object with more than $`N_{\max}`$ nodes. We take $`N_{\max}=1{,}024`$, which is enough for 4,096 leaves. **Merge** unites the tops of two objects and, while they weigh 8 or more, folds tops of weight 8 into a node. **Seal** folds to one top, padding with repeats where it must, and replaces that top's body with the final proof of its check (Section G).

The decider of a node is that of the forgetting merge, with two more caps: the squared norms of $Z_0$ and the five pages add to at most $300\cdot 10^6$, and the cells of $M_c$ lie in $[-64,63]$, so that the final proof can hold them. The decider of a leaf accepts a valid integral body with canonical digits whose planes take at most a quarter of the bounds in claims 1–4, meet the bound on $Z_2$, and have cells of size at most 128. Both ask that the quotients that a parent will need are in range.

## D. Extraction at depth

Theorems 1 and 2 each take one step, from a vertex's bodies under several challenges to its witness or to its children's bodies. Chaining these steps down from a top would nest the rewinding. Instead the extractor reads the body of a leaf's parent straight from its symbols, and takes only two steps from there: one to the leaf's body, and one to its witness. The long chain is needed only in the analysis, to show that the symbols do lie on a valid body.

We follow Section E of [the forgetting merge](module-sis-forgetting-merge.md), recalling its tools as we go. What is new is the leaves, the eight positions, the work bits and the second oracle.

### The game

An attacker, which includes all honest parties, outputs objects. Verify runs, and an efficient deterministic rule *names* some uncut leaves of the accepted objects. The *history* is the sequence of all randomness and oracle answers. The whole game, with the walk and the tests below, takes time at most $T$ and makes at most $Q$ distinct queries to all oracles together. The matrices are sampled first. A chain block in a query stands for the first earlier query of the right type that it answers, as there.

We draw each challenge together with the answer to its query, and let the second oracle return it when the chain block of that answer is first used as a seed, unless the block has occurred before. This does not change the distribution of the history. So an answer consists of independent *blocks*: the chain block and the parts of the challenge, among them each $c_j$ and, at $q_3$, the point $a$ and the work block.

Walk the graph breadth first from the tops, and give each vertex the parent, position and link query by which it is first met. The *target* of a named leaf is the first leaf met with the same $q_1$, and hence the same statement. Targets and their ancestors in this walk are *needed*. The *size condition* says that at most $D$ needed vertices are tops and at most $D$ needed nodes are not. It holds with $D=N_{\max}$ if the attacker outputs one object, and with $D$ the depth of a leaf if only that leaf is named. An extractor, which may rewind, outputs a history that is distributed as a real one. It *fails* if the size condition holds and some named statement gets no witness.

If tops come with final proofs, a fixed function of the history, counted in $T$, must read valid bodies from them except with probability $\kappa_0$ ("Sealed tops" there). Theorem 4 provides one.

Three events make the links unambiguous.

- *Chained:* no fresh chain block repeats an earlier one of its type, or has already been used in a query of the next type, as a seed or in a final proof.
- *Load:* no tag answers more than $\Lambda=7$ link queries. The *index* of a link query is its rank in time among those with its tag.
- *Single:* for every node's $q_2$ in the history and every position, the link queries with that position's tag have distinct fingerprints.

*Good* is the event that these three and the size condition hold, some leaf is named, no challenge is degenerate, and valid bodies are read from any final proofs. It can be decided from the history. On Good every party sees the challenges that were drawn with the answers, and a position of a node has one link query however often the node is presented, since its tag and fingerprint are part of $q_3$.

**Lemma 5 (links).** Chained, Load, Single and non-degeneracy all hold except with probability

```math
\varepsilon_{\mathrm{lnk}}\le Q^22^{-251}+Q2^{-95.9}+\binom{Q}{8}2^{-784}+(2^{18.8}Q+113Q^22^{-112})/q^3.
```

*Proof.* The first three terms are union bounds for Chained, non-degeneracy and Load, as in Lemma 10 of [the forgetting merge](module-sis-forgetting-merge.md). The second comes mostly from $`\Pr[\xi\in\mathbb{F}_q]=q^{-2}`$.

For Single, take the first violation. If a link query completes it, the answer must hit one pair (tag, $u$), for one of $8\Lambda Q$ triples of a $q_2$, a position and an earlier link query. If $q_2$ completes it, there are at most $8\binom{7}{2}=168$ differences of fingerprints, and each that is nonzero as a polynomial in $\rho_2$ vanishes with probability below $m/|\mathbb{K}|$. Suppose that one is the zero polynomial. If the younger link query follows $q_1$, its $u$ is fixed by the part free of $\theta$, which makes another $8\Lambda Q$ triples. Otherwise the two link queries share their tag and $u$, or $\rho_1$ is a zero of a nonzero polynomial of degree at most 1,310. ∎

### Reading a body from its symbols

A *fork* $\phi$ is a prefix of the history that ends at a fresh query, perhaps with some blocks of the answer fixed. A *continuation* draws all the rest afresh, in time $T$, and has the distribution of the history given $\phi$. Take one kind of fork for each round. A history passes through at most $Q$ of them, and costs and errors add up over them: for nonnegative $`X_{\phi}`$,

```math
\sum_{\phi}\Pr[\phi]\le Q,\qquad\sum_{\phi}\Pr[\phi]\,\mathbb{E}[X_{\phi}\mid\phi]=\mathbb{E}\sum_{\phi\text{ in the history}}X_{\phi}.\qquad\text{(Fk)}
```

A node's *read fork* is at $q_3$, and fixes $c$ but not the symbol's point $a$. Validity does not read $a$, so we do not count it in the record. As all fingerprints are in $q_3$, the fork then fixes the record, and so which bodies are valid. Let $U(\phi)$ say that Good holds and that the node at $\phi$ is needed and not a top, and let $`\upsilon_{\phi}`$ be its probability given $\phi$. A continuation with $U(\phi)$ *shows* a pair: the point $a$ and the symbol $s$ of the node's link.

At a top, the procedure Get returns the body in hand. At any other node it collects $\nu=6kK^2D^2$ pairs, list decodes them and returns the first valid body. If some valid body matches a shown pair with probability at least $\alpha=1/(2KD)$, this fails with probability at most $`\mathrm{e}^{-3kKD/128}+16\nu/(\upsilon_{\phi}|\mathbb{K}|)`$. That is Lemma 12 of [the forgetting merge](module-sis-forgetting-merge.md), which uses only that words have length $k$, that $a$ is uniform given $\phi$, and part (vi) of its Theorem 1, which here is Theorem 2(vi).

A fork that seldom shows a pair is slow to read, but just as seldom has to be read, so on average its continuations cost at most $\nu T$. The work bits cut the number of forks. Verify accepts only nodes whose work block is 0, so all our forks at $q_3$ fix it to 0, and these have total probability at most $Q'=2^{-14}Q$. So Get on all needed nodes has expected cost at most

```math
\Gamma=\nu Q'T+2Dt_{\mathrm{dec}}.
```

Here $`t_{\mathrm{dec}}`$ covers decoding one body, recovering its fractions from their residues, and all later algebra on it and on a leaf's body taken from it. Tops, leaves among them, need that algebra too, which makes up to $2D$ bodies.

### One step down

For a view of column $j$, we rerun from the *column fork*, which fixes all of $c$ except $c_j$, and look for a second body with the same messages, as in the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846). Each *trial* is one continuation, followed by Get on the node at the fork if that continuation needs it. Get extracts no ancestor, so the rewinding does not nest along the graph.

Our digests are too short to force the same messages, so we hold a *race*: we make trials until our own messages come back, or until $K$ others have appeared, which gives a solution. Averaged over the run that starts it, a race makes at most $K$ trials (Lemma 11 of [the forgetting merge](module-sis-forgetting-merge.md)). One step takes three kinds of race.

- A *loop* is the race just described. If our messages come back with a new $c_j$, it gives a view.
- Conf races for $m_1$ from the fork at $q_1$, takes a view there too and compares the two. This confirms that the column does not depend on the challenges.
- $\mathrm{Pt}(n)$ races for $`m_{\le n}`$ from the fork at $q_n$. Unless it finds a solution, a prover who picks its messages after seeing the challenge gains only a factor $K$.

Vertices are handled in batches called *uses*, and a trial fetches a body only if its continuation puts the vertex in the same use. No two vertices in a use share a query, so at most one passes through a fork, and (Fk) adds up the costs and errors. A use has a procedure Ext, which extracts or returns nothing, and an audit Aud, which only the solver runs.

*Edge use* $(b,i)$, for $`b<8`$ and $1\le i\le\Lambda$, marks each node that is the parent of a needed vertex at position $b$, by a link of index $i$. Two such nodes cannot share $q_1$, since they would have one link and so one child. Ext runs a loop for each column of the slot body, seven for a node and five for a leaf, and returns that body if it fits the link. Aud runs loops for the other columns, Conf for every column, $\mathrm{Pt}(1)$ and $\mathrm{Pt}(2)$. Every body is supplied by Get. The shape is part of $q_1$, so a fork determines whether position $b$ holds a node or a leaf, and the costs of a use split into a part for each.

For a needed vertex $\mathsf{w}$, let $\mathcal{A}(\mathsf{w})$ be Get at its parent followed by Ext, or the presented body if $\mathsf{w}$ is a top leaf. In the main history Get runs once per node, and $\mathcal{A}(\mathsf{w})$ is that run with the Ext of its edge use.

The *leaf use* marks the targets, and its bodies are supplied by $\mathcal{A}$. Its Ext runs four loops at the column forks of $q_2$, racing for $`m_{\le 2}`$, and tests the views for witnesses. Theorem 1 needs three values of each $c_j$, so its Aud runs a second, independent loop per column and compares the views. It then runs four Conf and $\mathrm{Pt}(1)$.

**Lemma 6 (one use).** Say that a use *errs* if some marked vertex is supplied with a body, Ext fails on it, and no solution is met. Let $O$ be the expected cost of supplying bodies to the marked vertices in one history.

- (a) For an admissible program, an edge use errs with probability at most $`\varepsilon_{\mathrm{u}}=KQ(2^{-129.5}+Q2^{-112}/|\mathbb{K}|)`$. Its Ext and Aud have expected cost at most $86KO+56KQT$.
- (b) The leaf use errs with probability at most $\varepsilon_L=2^{-131.2}KQ$. Its Ext and Aud have expected cost at most $17KO+12KQT$.

These costs are in addition to $O$. In both cases Ext alone costs at most $K(O+QT)$ per column, and clearing a solution takes one more shortest vector in rank 128.

*Proof.* (a) This is Lemma 13 of [the forgetting merge](module-sis-forgetting-merge.md), whose time count we take at $P=28$. Its error analysis carries over too. Draw the trials of Conf in advance, so that the views are fixed before $\rho_1$ unless a solution is met. By Theorem 2, Ext then fails only if a loop repeats $c_j$, a challenge is bad, or the copy differs from $E(\zeta)$ but has its fingerprint.

In the last event, let $\Theta$ be the difference of the two fingerprints at the drawn $\rho_1$, as a polynomial in $\rho_2$. If $\zeta$ is older than $q_2$ and $\Theta\ne 0$, then $\rho_2$ is a zero of $\Theta$. If $\zeta$ is older than $q_1$ and $\Theta=0$, then $\rho_1$ is a zero of the difference's first nonzero coefficient, which has degree at most 1,310. Otherwise $\zeta$ comes after the challenge that it must match. It then passes for only one pair (tag, $u$), since $u$ enters bijectively and the rest of its entry is older. Apart from such pairs, the three rounds err with probability below $2^{-129.5}$, $2^{-130.7}$ and $`28/|\mathcal{C}|<2^{-132.4}`$, and the races multiply each by $K$.

(b) Let $N_n$ be the expected number of round-$`n`$ forks of one kind, so that $N_1+N_2\le Q$. A trial is a continuation followed by $\mathcal{A}$ with fresh randomness, so trials are independent, and the run that starts a race is distributed like one of them. That is all that the count of Lemma 13 there asks of the supplier, and by (Fk) the mean cost of supplying a trial adds up to $O$. The eight loops, and the four inside Conf, cost $K(O+N_2T)$ each. The four Conf and $\mathrm{Pt}(1)$ cost $K(O+N_1T)$ each.

At a column fork, let $`p_{\pi}`$ be the probability that a trial has the messages $\pi$, and $`p_{\pi,n}\le\mu=2^{-140.7}`$ the probability that it also has $c_j=n$. Let the race for $\pi$ make $`\mathcal{N}_{\pi}`$ trials. A loop repeats the original $c_j$ with probability at most $K\mu$, by Lemma 11(d) there. As $`p_{\pi}\mathbb{E}\mathcal{N}_{\pi}\le 1`$, the two loops end on the same $c_j$ with probability at most

```math
\sum p_{\pi}(p_{\pi,n}\mathbb{E}\mathcal{N}_{\pi})^2\le\sum p_{\pi,n}^2\mathbb{E}\mathcal{N}_{\pi}\le K\mu.
```

Over four columns these failures come to $12K\mu N_2$. Otherwise each column has two partners with three distinct values of $c_j$. For each round-1 fork $\phi_1$, value $\pi$ of $m_1$ and column $j$, draw the trials of Conf in advance, and let $W_j^{\circ}(\phi_1,\pi)$ be the first view that they give for $\pi$. If no solution is met, all races end with our own messages by Theorem 1(i), and all views equal $W_j^{\circ}(\phi_1,m_1)$ by Theorem 1(iii). By Theorem 1(iv), Ext then fails only if $`\rho_1\in\mathrm{Bad}_L(x,m_1,W^{\circ})`$. For each $\pi$ this set is fixed before $\rho_1$, and the race $\mathrm{Pt}(1)$ is independent of both and ends with $\pi$ for at most $K$ values on average (Lemma 11(a) there). That leaves $2^{-131.2}KN_1$, and $12\mu<2^{-131.2}$. ∎

### The theorem

The extractor runs the history, and then $\mathcal{A}$ and Ext of the leaf use. The solver also runs Get on every needed node, and Ext and Aud of all 57 uses. At the read fork of each needed node $\mathsf{w}$ that is not a top, it holds one more race if $\mathcal{A}(\mathsf{w})$ returned a body. This race is for the body's word, and a trial with $U(\phi)$ runs $\mathcal{A}$ afresh. If $K$ other words appear first, Theorem 2(vi) gives a solution.

**Theorem 3 (extraction at depth).** Let the program be admissible, let sampling and arithmetic be exact, and let the queries be classical. Let $(b_0,b_N,b_L)=(8,2,8)$, or $(1,1,1)$ if one leaf is named.

(a) The extractor has expected time at most $T+(1+4K)(1+5K)b_L\Gamma+(284+1120K)KQT$, and fails with probability at most

```math
\kappa_0+\varepsilon_{\mathrm{lnk}}+2\big[p^{*}+56\varepsilon_{\mathrm{u}}+\varepsilon_L+D\mathrm{e}^{-3kKD/128}+16Q'\nu/|\mathbb{K}|\big].
```

Here $`p^{*}`$ is the probability that the solver finds a solution. Its expected time is at most

```math
T+\big[1+86Kb_0+K(1+7K)b_N+17K(1+5K)b_L\big]\Gamma+t_0,
```

where $t_0$ is $(3149+4858K)KQT$ plus one shortest vector in rank 128.

(b) Let the attacker output at most $L$ objects, and take $`D=N_{\max}\ge 7`$. An extractor with at most $L$ times the time in (a) finds witnesses for all named leaves, except with probability at most the sum of $L$ bounds of the form in (a), each with a solver of that time.

*Proof.* (a) *Time.* A node is marked in at most $b_0$ edge uses, of which at most $b_N$ are for child nodes and $b_L$ for leaves. So the costs $O$ of the 56 edge uses add to at most $b_0\Gamma$, and by Lemma 6(a) these uses cost $86Kb_0\Gamma+56\cdot 56KQT$. Now run $\mathcal{A}$ separately on each needed vertex. On nodes, which sit at two positions and so have 14 uses, Get costs $b_N\Gamma$ and the seven loops cost $7K(b_N\Gamma+14QT)$, so $`O_N\le(1+7K)b_N\Gamma+98KQT`$. On leaves, which have 56 uses and five loops, $`O_L\le(1+5K)b_L\Gamma+280KQT`$, where $\Gamma$ also counts the top leaves. By (Fk) and Lemma 11(a)–(c) there, the races for words cost $K(QT+O_N)$. By Lemma 6(b), the leaf use costs $17KO_L+12KQT$. In the solver's main history $\mathcal{A}$ consists of calls that are already counted, so these terms with $T+\Gamma$ are its time. The extractor costs $T+(1+4K)O_L+4KQT$.

*Error.* The extractor's steps are a part of the solver's, so we work in the solver's experiment, run to its end whether or not a solution is met. If the extractor fails outside Good, then one of the events of Lemma 5 fails, or they hold and a body read from a final proof is not valid. That costs $`\varepsilon_{\mathrm{lnk}}+\kappa_0`$.

For a read fork $\phi$ and a word $\pi$, let $`\upsilon_{\phi,\pi}`$ be the probability, given $\phi$, that $U(\phi)$ holds and $\mathcal{A}$ returns the body with word $\pi$. Call $\phi$, and the node at it, *heavy* if $`\upsilon_{\phi,\pi}\ge\alpha\upsilon_{\phi}`$ for some $\pi$, and *light* otherwise. A body that $\mathcal{A}$ returns fits the link, so it is valid for the record of $\phi$ and matches the shown pair. Hence Lemma 12 there applies at heavy forks.

Let Ev say that Good holds and one of three things happens: Get fails at a heavy node of the main history, some Ext fails there on a supplied body, or the solver meets a solution. The history has $\phi$ and $U(\phi)$ with probability $`\Pr[\phi]\,\upsilon_{\phi}`$, and these add to at most $D$, while the $\Pr[\phi]$ add to at most $Q'$. So the first costs $D\mathrm{e}^{-3kKD/128}+16Q'\nu/|\mathbb{K}|$. With Lemma 6 for the 57 uses, $\Pr[\mathrm{Ev}]$ is at most the bracket.

Call a needed node $\mathsf{w}$ below the tops *confirmed* if $\mathcal{A}(\mathsf{w})$ returns a body and the race for its word ends with that word. On Good outside Ev, Get succeeds at tops and at heavy nodes. If it succeeds at the parent of a needed vertex $\mathsf{w}$, then $\mathcal{A}(\mathsf{w})$ returns a body, and if $\mathsf{w}$ is a node it is confirmed. So if any needed node is light, a highest one is both light and confirmed.

That is unlikely. Given $\phi$, the trials of its race are independent of the main history, and the probabilities that the race for $\pi$ ends with $\pi$ add to at most $K$. So a light fork has $U(\phi)$ and a confirmed node with probability at most $`K\alpha\Pr[\phi]\,\upsilon_{\phi}`$. Let $\mathcal{X}$ count the light forks of the history with $U(\phi)$, so that $\mathcal{X}\le D$, as $U(\phi)$ includes Good. Let $\varpi$ be the probability of Ev or $\mathcal{X}\ge 1$. Then $\mathbb{E}\mathcal{X}\le D\varpi$, and on average at most $K\alpha D\varpi=\varpi/2$ light nodes are confirmed. Hence $\varpi\le\Pr[\mathrm{Ev}]+\varpi/2$, and $\varpi\le 2\Pr[\mathrm{Ev}]$. On the rest of Good, Get succeeds at every needed node, $\mathcal{A}$ supplies every target with a valid body, and Ext of the leaf use returns its witnesses.

(b) For $i\le L$, let game $i$ present only the $`i`$th object, and count the rest of the game as part of the attacker. It has the same history, $T$ and $Q$. An accepted object has at most 7 tops and $`N_{\max}`$ nodes, so the size condition holds. Run the history once, and then the remaining steps of the $L$ extractors. Each behaves as in its own game, and a union bound finishes the proof. ∎

Collecting terms gives the summary form. The terms in $Q$ that are free of $\nu$ have the coefficient $`112K2^{-129.5}+2K2^{-131.2}+2^{18.8}/q^3<2^{-122.4}K`$, besides $2^{-95.9}$. Those in $Q^2$ have a coefficient below $257K2^{-255.99}$, and $8!\cdot 2^{784}>2^{799.2}$.

Lean proves the step from Ev to $\varpi$ in a finite abstract game, as $\varpi\le\Pr[\mathrm{Ev}]/(1-K\alpha D)$ for $`K\alpha D<1`$ (`RaceRecursion.Game.needed_nodes_M`), and the count behind Lemma 11(a) there (`RaceRecursion.race_own`), both in [the files of the kept-symbol node](../../lean/recursion/kept-symbol-merge-node). The game takes as given that at most $D$ forks are entered, that they form a forest below the tops, and that the trials of the races are independent of the main history and let at most $K$ words win at each fork. The rest of this section is argued on paper. The theorem parallels Theorem 1 of [the kept-symbol node](kept-symbol-merge-node.md) without being an instance of it: hypothesis (U) there is our Theorem 2(vi), but Lemma 6 gives (N) only for these uses, and Lemma 5 stands in for unique tags.

## E. Sizes and bits

### Bytes

**Proposition 7 (sizes).**

- (a) A merge makes at most two folds, and $d$ merges put at most $\lceil 7d/4\rceil$ nodes above a leaf.
- (b) Disjoint uncut merges and Seal on $n\ge 8$ leaves, with $4\mid n$, make $N=n/4-1$ nodes. They keep $63.25n-102$ bytes on chain besides the statements and the final proof, if the statements are listed in the order of the tree.
- (c) The parsed bodies of an object have at most $10^6$ bytes.

*Proof.* (a) An object has at most one node among its tops, so a union of weight 8 to 14 contains two nodes, one node and four leaves, or eight leaves. A fold lowers the weight by 4, so two bring it below 8. Along a path the weight starts at 7 or less, gains at most 7 per merge and is at least 4 after a fold, so there are at most $(7d+3)/4$ folds.

(b) The final weight $n-4N$ lies in $[4,7]$, so it is 4. With a header byte, and no symbol for the top, the count is $1+67N+18(N-1)+42n$.

(c) The parser caps a leaf at 140,800 bytes and a node at 577,591. An object has at most seven leaves as tops, or a node and three. ∎

In [six graphs](../../code/recursion/depth-tolerant-merge/graphs.out) the largest node body took 544,713 bytes, 6% under the parser's cap. That a merge's output always fits is a heuristic, like the norm bounds of Section F.

Outside (b) a leaf can cost more. Prescribing the order of the statements adds $\log_2(n!)/8n$ bytes per leaf, or 1.3 at $n=4{,}096$. Folding a node that was already absorbed [adds 106 bytes](../../code/recursion/depth-tolerant-merge/node_test.out) and no leaf, and can be repeated up to the cap on nodes. Cutting a leaf that was repeated as padding leaves 32 bytes at each of its positions, which makes [224](../../code/recursion/depth-tolerant-merge/node_test.out) if it fills seven of a node's eight, and a mask byte.

At 4,096 leaves, the final proof [brings](../../code/recursion/depth-tolerant-merge/graphs.out) the 63.2 bytes per leaf to 74.9, or 531 with statements. A merger needs 3.1 MB: 984 kB of bodies, 259 kB for the records and 1,868 kB of statements.

For our toy relation one could simply publish the 8,664-byte witness in place of the statement. That uploads 16 times less than a leaf, but keeps 17 times more on chain and hides nothing.

### Bits

Suppose that time $t$ finds a solution with probability at most $t/W$, for a *work factor* $W$. A solver with expected time $t$ then succeeds with probability at most $2\sqrt{t/W}$ (Section F of [the forgetting merge](module-sis-forgetting-merge.md)). We take $1/W$ to be a term $1/W_L$ for the five matrices together, plus a term for $h$.

By [the core-SVP estimate](../../code/recursion/depth-tolerant-merge/bounds.out), $A$, $A'$ and $A_L$ need BKZ block sizes 551, 548 and 563, against 638 for [the SIS instance of ML-DSA-65](../../conventions.md#block-sizes). The maps $B_2$ and $B_3$ are sized after the first row of Table 6 of [Dao et al.](https://eprint.iacr.org/2026/1983), who estimate 556 and 578 for that row. We assume $W_L=2^{160}$, the classical cost at the smallest of the five. If each problem alone had that work factor, summing their terms would cost under one more bit.

For $h$ we assume the generic cost of $K+1$ colliding inputs, in two models. The first sees $h$ as two chained calls of an ideal compression function, so that collisions in the two calls multiply, as in [Joux's multicollisions](https://doi.org/10.1007/978-3-540-28628-8_19). The second caps BLAKE3's strength at the 128 bits that its designers claim, which is about the generic cost of one collision on 256 bits. It takes $h$ as an ideal function, and adds a term at work $2^{128.5}$ to $1/W$.

[We compute](../../code/recursion/depth-tolerant-merge/bounds.py) the $\log_2T$ at which the bound of Theorem 3 reaches 1/2, with $Q=T$ and with the $\kappa_0$ of Theorem 4. The best $K$ is 30 in the upper row and 4 in the lower. By Proposition 7(a), $D=35$ covers one leaf under 20 merges.

| Model of $h$ | One leaf, $D=35$ | One leaf, $D=1{,}024$ | All leaves, $D=1{,}024$ | All leaves, $D=2{,}048$ |
| --- | --- | --- | --- | --- |
| Two chained ideal calls | 54.9 | 50.0 | 48.5 | 47.5 |
| Capped near $2^{128}$ | 45.2 | 40.3 | 38.8 | vacuous |

To see where the bits go, take the entry 48.5. There $W\approx 2^{159}$, and the bound reaches 1/2 when the solver's time is $W/64$. The solver takes about $2^{56}T^2$ steps, which leaves $T^2\approx 2^{97}$. The square is also why 14 work bits are worth 7.

Larger matrices would help little. At $W_L=2^{186}$, the cost at block size 638, the upper row gains under two bits, because the 21-byte digests become the limit. A cruder measure asks only for length $\sqrt{n}$ on some $n$ coordinates, and not for a ternary vector. It gives [block size 502](../../code/recursion/depth-tolerant-merge/bounds.out) for $B_3$, or about $2^{146}$, and 1,004 for $B_2$. At $W_L=2^{146}$ the upper row loses four to five bits, and the lower row none.

**The size of the graph.** We count decoding at the forgetting merge's estimate for fast interpolation, $`t_{\mathrm{dec}}=\ell^{1.81}15^2\nu\log_2^2\nu`$ with list size $\ell=38KD$. This cost does not depend on $T$, so past some $D$ it alone makes the bound vacuous. For all leaves, the last power of two that gives a bound is $D=2^{13}$, or $2^{10}$ with the hash capped. The attacker picks the graph, so the figures for all leaves rest on Verify's cap $`N_{\max}`$. A cap on the height alone would serve only the figures for one leaf.

**Several objects.** The cap applies to one object. By Theorem 3(b), $L$ objects cost $\log_2L$ bits, until decoding takes over. For all leaves of objects with 1,024 nodes, the upper row gives 39.8 bits at $L=2^8$ and is vacuous at $2^9$. The lower row is vacuous at $L=4$.

**The hardness of a witness.** A step of the toy relation maps 2,964 bits to 909, so heuristically nearly every statement is true, and only knowledge of a witness means anything. In the upper row the extractor takes $2^{151}$ steps. If a witness is easier to find than that, an extractor could ignore the prover and still meet the theorem, and $B$ is not sized to make it hard. For a relation whose witnesses have work factor $2^{128}$, counting the extractor's time against that gives 45.1, 40.2 and 38.7 bits in the first three columns, and no bound in the fourth.

**The estimate for decoding.** It has no constant factor, and it counts an operation over $\mathbb{K}$ as one step against $W$. Every entry of the table needs a fast decoder: with elimination in $(120\nu)^{2.81}$ steps, [all of them are vacuous](../../code/recursion/depth-tolerant-merge/bounds.out). The constant matters too. A factor of 2 makes the 39.8 at $L=2^8$ vacuous, one of 10 does so for 38.8 and 38.7, and one of $2^7$ for 40.3 and 40.2. The entry 48.5 survives a factor of $2^{16}$, as 47.8, but not one of $2^{17}$. At that entry the decoder also holds $\nu=2^{50.7}$ pairs, or $2^{56}$ bytes.

**The honest parties' work.** $T$ is the time of the whole game, honest provers included, and the solver's time grows with $QT$. Making 4,096 leaves, merging them and sealing [takes](../../code/recursion/depth-tolerant-merge/graphs_times.out) about 1,330 s, or $2^{41.8}$ cycles. We allow $2^{25}$ queries for it, of which the work bits take about $2^{24}$ on average. Now count bits only for the steps and queries that an attacker adds to this. With $Q=T$ a step is a hash call, so take it to be $2^7$ cycles. Then, [by the same program](../../code/recursion/depth-tolerant-merge/bounds.out), the entries for one such object lose under 0.1 bit, and for $L=2^8$ of them 39.8 becomes 36.6. If a step were one cycle, the upper row would still not move for one object. But 40.3 and 38.8 would become 38.7 and 35.7, and 40.2 and 38.7 for a witness of hardness $2^{128}$ would become 38.5 and 35.5. For all leaves of $L$ objects the upper row would give 43 bits at $L=2^4$ and 33 at $2^7$, and be vacuous at $2^8$.

## F. Hiding, completeness and the prototype

### Hiding

**Assumption (hiding).** Leaves can be simulated, given a PRF, Module-LWE with hints on the blinder and error rows, and enough min-entropy in the digests, which idealizes $h$.

[Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) show how Module-LWE with hints lets a proof leak some of its randomness. Our candidate simulator, which [runs in the prototype](../../code/recursion/depth-tolerant-merge/leaf_test.out), samples with zero shift. It draws $t_j$ and $G_j$ for $j\ge 1$, and every $`\mathsf{h}_{ij}`$ but $`\mathsf{h}_{00}`$, uniformly. It then solves (L3) and (L4) for $t_0$, $`u_{0,e}`$, $`\mathsf{h}_{00}`$ and $G'$, and programs both queries. For one column, the 26 blinder rows meet at most 960 exact equations, from the $U_i$, and the 11 noisy ring equations of the commitment. That is an LWE instance of dimension 2,368, and the hint narrows its deviation from 100 to 65. [We estimate](../../code/recursion/depth-tolerant-merge/hiding.py) block size 680, or a classical cost of $2^{199}$, against 624 for the LWE instance of ML-DSA-65.

A hybrid argument over the columns of $n$ leaves would multiply the advantage by $4n$, which is $2^{14}$ at $n=4{,}096$. Programming $q_1$ adds a term, even if $d_1$ has all its 168 bits of min-entropy. With 11 tries a leaf and $Q$ queries made before the leaves, it is about $11nQ2^{-168}$ for classical queries. For quantum queries Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) bounds it by $`\frac{3}{2}\cdot 11n\sqrt{Q}\,2^{-84}`$, which is about $2^{-36}$ at $n=4{,}096$ and $Q=2^{64}$.

Our leaf gives up its witness if its randomness is replayed. Suppose that the 32 fresh bytes are fixed, and that two builds of the prover, given the same inputs, draw the same mask but reach different challenges. Subtracting their responses cancels the mask, and leaves $`z-z'=\sum_{j\ge 1}(c_j-c'_j)W_j`$, one linear equation in the four columns. Four such equations with an invertible matrix of differences give all four columns, and with them the witness, as [a test](../../code/recursion/depth-tolerant-merge/leaf_test.out) confirms. Hashing the prover's executable into the PRF's key makes two builds draw different masks, but only if the hash covers all the code that draws them, shared libraries included.

This is a familiar risk of derived randomness. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) cause the same reuse by faults in deterministic lattice signatures, and [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) analyze how far hedging with a nonce helps. [Lin, Tibouchi, Yu and Zhang](https://eprint.iacr.org/2024/1709) show that when Falcon's sampler is run twice on one input, small floating-point differences can be enough to reveal the key.

### Completeness

A proof has to pass algebraic checks, range tests that a fresh challenge redraws, and bounds on the norms of its own pages. For a fold, the lemma covers the algebraic checks and the ranges on the $v_j$, whatever accepted bodies it absorbs, and the tests on $z$ under a further hypothesis. Its chances are per try, as long as the try's query is new. Counted nonces do not ensure that against someone who makes the inputs and can predict the merger's messages.

**Lemma 8 (completeness).**

- (a) The honest prover of Section B satisfies (L3) and (L4) at all challenges with $\nu_0\ne 0$.
- (b) Let an admissible program have no claims but those of Section C. Let the tops that a fold absorbs pass the decider at non-degenerate records, and let the copies be their entries. Then the honest node satisfies (K4), (K5) and the bounds on all $g$, at all non-degenerate challenges.
- (c) In the setting of (b), a fresh $\rho_1$ passes all the ranges on the $v_j$ with probability at least 0.57.
- (d) In the setting of (b), suppose that $\mathsf{T}$ and the two wire columns of a node slot, and the two quotient columns of a leaf slot, have squared norms that add to at most $150\cdot 10^6$. Then a fresh $c$ gives both $\Vert Z_1\Vert^2\le S^{(1)}$ for the upper plane of $z$ and $`\Vert z\Vert_{\infty}<8000`$ with probability at least 0.08.

*Proof.* (a) The three equations of (L3) hold by the definition of the messages, as $A_L$ and $`\mathsf{u}_e`$ are $R^{+}$-linear. For (L4), take the first coordinate of $`\mathsf{h}_{jj}`$, which is given in the proof of Theorem 1(iv). On bit rows the terms in $`\mathsf{k}_i`$ cancel, which leaves $G_j+\nu_0^{-j}(\sum_l\tau_{j,l}\langle E_l(W_j)\rangle+s_j\varsigma+\mathrm{ct}\,U_0(W_j))$. On lanes 1 to 114, $E_l(W_j)$ is $`\tilde{x}_{j,l}`$ if $\varsigma=1$ and $`E_l(J)-\tilde{x}_{j,l}`$ if $\varsigma=0$. In both cases the chain's terms add to $`\sum_l\tau_{j,l}\langle E_l(J)-\tilde{x}_{j,l}\rangle`$, and the powers $\tau^{34},\tau^{35},\tau^{36}$ cancel in the sum over $j$.

(b) The decider's caps let all digits, bits and quotients be filled in, and put every gated column within its bounds: four quarters make a whole. So every claim is true. With true copies all geometric quotients and kernels are polynomials, so $\Phi$ is a polynomial, of degree below $3m$ by (P4). The rest is as in Lemma 9(a) of [the forgetting merge](module-sis-forgetting-merge.md).

(c) Lemma 9(b) there bounds the failure by 0.182 for a node's response and by 0.0058 for any other item. Two node slots are the worst case, with two responses and ten pages.

(d) We repeat the proof of Lemma 9(c) there. A node slot contributes at most $300\cdot 10^6+S^{(1)}+150\cdot 10^6$ to $\Omega$, a leaf slot less, and the eight columns of bits at most $128m$ each. The cells of $Z_1$ have size at most 125 and those of $`M'_c`$ at most 128 in a node slot, and those of $Z_2$ and $Z_x$ at most 128 in a leaf slot. All others have size at most 32. [The two failures](../../code/recursion/depth-tolerant-merge/margins.py) are at most 0.878 and 0.039. ∎

The hypothesis of (d) and the remaining tests concern values that an oracle answer or a uniform matrix has mixed. We argue them heuristically, taking digits and words to be uniform, with [these margins](../../code/recursion/depth-tolerant-merge/margins.out). The three columns of (d) then take at most 120 million. A full page takes 57 million, against its bound of 65, and $Z_0$ with the five pages at most 290, against 300. A leaf's lower planes are 9 or more standard deviations inside their caps. The decider does not test the hypothesis of (d), and an adversary chooses the bodies that it offers, so it is not proved that tops which pass the decider can always be folded. The word test forces a retry at 12% of nodes and 7% of leaves. In [5,807 folds](../../code/recursion/depth-tolerant-merge/graphs.out) none failed. No page passed 57.2 million, and $Z_1$ took at most 6 million, against 9.95. A leaf takes [11 tries on average](../../code/recursion/depth-tolerant-merge/leaf_test.out), most of them lost to the rejection step.

Merging stops at the cap on nodes. Disjoint objects with no cut and no repeat, on $n$ leaves in all, have at most $n/4$ nodes, so merges without overlaps or cuts reach the cap only beyond 4,096 leaves. Overlaps and cuts can reach it sooner: one of our graphs has [883 nodes on 2,560 leaves](../../code/recursion/depth-tolerant-merge/graphs.out). And a valid object can be padded with nodes until it fills the cap, and then nothing can be folded with it. A merger sees the graph, and can decline an object with many more nodes than a quarter of its distinct leaves.

### The prototype

[The prototype](../../code/recursion/depth-tolerant-merge) has the leaf, the node, the objects with their encodings and the final proof. Its oracles are BLAKE3 in keyed mode, which no circuit computes. Its deciders and Verify use exact arithmetic, its identifiers hash the programs, and it enforces the cap on nodes. It draws $\psi$ from a table of 128-bit thresholds, cut at size 63. That is [within $2^{-103}$](../../code/recursion/depth-tolerant-merge/margins.out) of the exact distribution. The proofs of Sections C and D use the distribution of $\psi$ only in Lemmas 3 and 5, so this adds about $112K2^{-103}Q$ to the bound, which is below $2^{-35}$ throughout the table of Section E. The term $\kappa_0$ is below $2^{-52}$ there, and neither changes an entry. So, with its oracles taken as random, Theorems 3 and 4 cover it, provided that its programs are admissible and satisfy (S1) and (S2), and that its final proof follows the protocol, layout and parameters of Section G. [Cheating provers](../../code/recursion/depth-tolerant-merge/node_test.out) with an invalid body are refused at the node, one and two folds above it, and in the final proof. A valid body that only the stricter decider refuses fails as a top, and can pass under a parent. When we drop or weaken one check, claim or hash input at a time, the tests notice in [257 of 262 cases](../../code/recursion/depth-tolerant-merge/mutants.out). Four of the others need a degenerate answer of the oracle, and one drops a test that another implies.

The provers use floating-point transforms, and the leaf's sampler and rejection step use double precision. That bears on hiding and not on soundness.

## G. The final proof

The final proof replaces the last top's 545 kB body by 48 kB. We already have claims that say that a node's body is valid, namely those of a node slot. So the final proof plays the top's parent, with the verifier supplying the true record. As it is never merged again, it can use Merkle trees, from which we extract without rewinding.

The difficulty is that the claims are modulo $q$, while the cheap way to commit to small digits is to pack their bits into a binary field, where sums lose their carries. The way across is through the exponent, as in BitZ by [Bloemen et al.](https://eprint.iacr.org/2026/2141) and in [our product lane](../signing/product-lane-signature-proof.md). To show that two bits satisfy $3b_1+5b_2=8$ over the integers, take a generator $\varpi$ of the binary field's multiplicative group and show that $\varpi^{3b_1}\varpi^{5b_2}=\varpi^8$. Each factor is affine in its bit, as in $\varpi^{3b}=1+b(\varpi^3+1)$. So an integer sum becomes a product that sumchecks can prove, provided that it stays below the order of $\varpi$.

The protocol first reduces all the claims to one linear claim on bits, shrinks its coefficients so that the sums fit, and crosses by the exponent. The ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504) turns the result into a claim on the packed bits. That is opened through a series of ever smaller commitments, as in Ligerito by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187).

### The statement

Letters in this section are local. We use $`\mathbb{K}=\mathbb{F}_q[\mathsf{t}]`$, the binary field $`\mathbb{F}=\mathrm{GF}(2^{128})=\mathbb{F}_2[\varpi]`$ with $\varpi$ primitive, and the prime $p'=2^{110}-21$. Fix a top, which is a node. Its record $\mathrm{rec}$ here includes its point $a$, and $\mathrm{ch}$ is the chain block of the answer to its $q_3$.

**The table** that the prover commits to has the rows of $Z_0$, $Z_1$, five pages, $\mathsf{T}$ and two wire columns, with 1,634 bit rows and 240 auxiliary rows. The bit rows are the used rows of the two bit columns, whose other rows are 0, and the auxiliary rows form one more column. Columns are padded with zeros to $2^{11}$ rows.

A constant *plane table* gives the cells of row $\rho$ a width of $`p_{\rho}`$ bits: 8 on $Z_1$, 7 on pages, 1 on bit rows and 6 otherwise. A *place* $x=(\rho,d)$, for $`d<p_{\rho}`$, holds bit $d$ of the row's 128 cells as one word $`w_x=\sum_{v<128}b(x,v)\varpi^v\in\mathbb{F}`$. Cell $v$ of row $\rho$ is $`\sum_d2^db((\rho,d),v)-2^{p_{\rho}-1}`$, without the offset on bit rows. The $N=89{,}906$ places have fixed distinct numbers below $2^{17}$, with $b=0$ at other numbers, and $`\sum_x2^{d(x)}<2^{20.6}`$. Range checks thus come free: any list of words spells integer cells of size at most 128, with bits on the bit rows.

**The clear part** lists the bases that are read from the top's pages, $e_1,e_2,e_3$, and the squared norms $E_j$ of the seven gated columns. The verifier tests $h(e_n)=d_n$, the word test on $e_n$, and $0\le E_j\le S_j$, where $S_j$ is the bound in item (a) of the node-slot claims.

**The sealed claims** are the node-slot claims with the top as child, changed as follows.

- The verifier computes the copy, and the $`\mathsf{X}_n`$ tied to $\mathsf{I}$, from $\mathrm{rec}$, with 0 for the symbol $s$ and the link query's $u$. Item (a) ties the clear bases to the pages. Each geo or ker factor is the true polynomial in its first base, from Lemma 4(b) and (c) of [the forgetting merge](module-sis-forgetting-merge.md).
- The symbol claim, the bit test and all claims on hash lanes (XOR triples, word equations, outputs against digest words) are dropped, and $e_n$ is the clear value.
- Commitments are replaced by the products that they stand for: $A(Z_0+64Z_1)$ in claim 1 of item (b), and $A'M$ in item (e). Row $i$ has weight $\sigma^i$ and is evaluated at $X=\xi$, with quotients in auxiliary rows.
- The autocorrelations read $`\sum_iW_{j,i}(\xi)W_{j,i}(1/\xi)=E_j+\sum_{l=1}^{127}g_{j,l}(\xi^l+\xi^{-l})`$, with the $`g_{j,l}`$ in auxiliary rows.

Under fresh challenges $\varrho=(\tau,\xi,\sigma,\nu_0,\kappa)$, they add up to $\Pi_s(\varrho)=\sum_e\tau^e(\Sigma(\text{term})-\text{constant})$, which should be 0.

The list of claims that the final proof uses must have two properties, which can again be read off the list, and which [the same program](../../code/recursion/depth-tolerant-merge/program_test.out) tests.

- (S1) It includes the sealed claims. All its claims have distinct exponents $e$, with terms and constants free of $\tau$. The equations under one exponent are separated as in (P1). Where a quotient by $\xi^{128}+1$ occurs, these are powers of $\sigma$ alone, with one quotient each. Finally, $\xi^{320}\Pi_s$ is a polynomial of degree below $2^{13}$, whose coefficients depend only on the table, $\mathrm{rec}$ and the clear part.
- (S2) $\Pi_s$ is a public constant plus a sum of terms over the rows $`i<2^{11}`$. Each term is a public weight times at most two *linear forms* $`\lambda_k(i)=\langle\pi_k,W_{j(k),i}\rangle`$, with public $\pi_k\in\mathbb{K}^{128}$ and $`k<130`$.

**Lemma 9 (sealed claims).** Let the program be admissible, and assume (S1) and non-degenerate challenges in $\mathrm{rec}$. If the clear tests pass and all sealed claims hold as identities in $\varrho$, then the pages with $Z_0+64Z_1$ form a valid body for $\mathrm{rec}$.

*Proof.* Integral columns are tight. A squared norm is at most $`2^{14}\cdot 128m<q`$, and the coefficient of $\xi^0$ makes it congruent to $E_j\in[0,S_j]$, so it equals $E_j$. With $\sqrt{S^{(0)}}+64\sqrt{S^{(1)}}\le\beta$ this is (K1). Reduction modulo $\xi^{128}+1$ gives the equation for $Az$ in (K4) and the true prehashes, which is all that the proof of Theorem 2 takes from the commitments. That proof's paragraph on digests gives (K2), with $h$ now tested outside the circuit. The ties make the clear bases those of the body, so every lifted term sums to its native value. The paragraph on a true copy of a node then gives (K3), the rest of (K4), and (K5) with its waiver. Validity reads no symbol. ∎

### The protocol

**Sumchecks.** Over either field, $\mathrm{eq}(r,x)=\prod_i(r_ix_i+(1-r_i)(1-x_i))$, and a tilde marks a multilinear extension. A *sum round* is a round of sumcheck, and an *eq round* is its variant for a sum weighted by $\mathrm{eq}$, as in Section B of [our lemmas on folding](sampling-folding-encoding-lemmas.md). In a round of degree $a$, a false claim stays false for all but $a$ challenges; for sum rounds this holds over $\mathbb{K}$ too.

**Codes.** Each Merkle tree $l=0,\ldots,J$ has a Reed–Solomon code on $n_l$ distinct points of $\mathbb{F}$, its *positions*. A message has length $k_l=2^{\mu_l}\ge 2$ and is read as a polynomial of degree below $k_l$ in a fixed basis, whose values $\mathrm{Enc}$ lists. An *oracle* $u$ holds, at each position, one value for each of several columns.

Fix a threshold $A_l\le n_l$ with $A_l^2>n_l(k_l-1)$. The list $\Lambda(u)$ holds the tuples of messages that agree with $u$ on a common set of $A_l$ or more positions. By the Johnson bound (Lemma 1 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md)), its size is at most

```math
\ell_l=\lfloor n_l(A_l-k_l+1)/(A_l^2-n_l(k_l-1))\rfloor.
```

In this section the *fold* at $z$ is $u[z]=u^0+z(u^0+u^1)$, where $u^0$ and $u^1$ each hold half of the columns. Call $z$ *exceptional* if $u[z]$ is a codeword on some set of $A_l$ or more positions on which $u$ is not. Correlated agreement says that this is rare. At most $b_l$ values are exceptional, where $b_l$ is the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), in the form that [we prove](../short-proofs/johnson-correlated-agreement.md) (parts 1 and 3), for two words and $(n,D,A)=(n_l,k_l-1,A_l)$. Having many columns costs nothing here, as [Jo](https://eprint.iacr.org/2026/891) shows for any linear code.

Below, the prover sends and the verifier checks. An arrow draws uniform challenges, and $\to_g$ adds $g$ work bits that must vanish.

0. *Commit.* Send the clear part, and the oracle $u_0$ that encodes the words as columns $f_c$ of length $k_0$, for $`c<2^{\omega}`$. Each place has its own fixed column and coordinate. Absent columns are zero, and unused coordinates get weight 0.
1. *One linear claim.* $\to\varrho$, refused if $\xi=0$. Eleven cubic sum rounds over the rows, on $\Pi_s(\varrho)=0$, end at $r$. Send the values $`\tilde{\lambda}_k(r)`$ and check the claim on them. $\to\vartheta$, and add them with weights $\vartheta^k$. Seven quadratic sum rounds over the lanes end at $`r_{\lambda}`$. Put $`\epsilon_v=\mathrm{eq}(r_{\lambda},v)`$. As these sum to 1, the offsets move to the right side, which leaves $`\sum_{x,v}2^d\alpha_{\rho}\epsilon_vb(x,v)=\gamma_0`$ with public $`\alpha_{\rho},\gamma_0\in\mathbb{K}`$.
2. *Limbs.* For each $a\in\mathbb{K}$ fix one $\hat{a}\in\mathbb{Z}[Y,U]$, of degrees at most 2 and 1 and with coefficients in $[0,2^{26})$, whose image under $Y\mapsto\mathsf{t}$, $U\mapsto 2^{26}$ is $a$. Put $`\hat{\alpha}_x=2^d\hat{\alpha}_{\rho}`$. Send $`\Theta=\sum\hat{\alpha}_x\hat{\epsilon}_vb(x,v)`$ as 15 integers in $[0,2^{96})$, and check that its image is $\gamma_0$. $`\to_{g_{\upsilon}}\upsilon\in\mathbb{F}_{p'}^2`$. Let $\eta_x\in[0,p')$ be the residue of $`\hat{\alpha}_x(\upsilon)`$.
3. *Exponent.* Send the integers $m_v=\sum_x\eta_xb(x,v)$. Check that $0\le m_v\le 2^{128}-2$, and that $`\sum_v\hat{\epsilon}_v(\upsilon)m_v\equiv\Theta(\upsilon)`$ modulo $p'$. A product tree has the leaves $`V_{17}(x,v)=1+b(x,v)(\varpi^{\eta_x}+1)`$ on $2^{17}$ places, with $\eta_x=0$ on padding, and the layers $`V_i(x',v)=V_{i+1}(x'0,v)V_{i+1}(x'1,v)`$. $\to r'\in\mathbb{F}^7$, and the claim is $`\tilde{V}_0(r')=\sum_v\mathrm{eq}(r',v)\varpi^{m_v}`$. For $i=0,\ldots,16$, run $i+7$ quadratic eq rounds, send the two factors, check their product, and $\to$ a point on the line through them. This ends in $`\sum a_x\,\mathrm{eq}(r'',v)\,b(x,v)=\gamma`$, with public $a_x,\gamma\in\mathbb{F}$. Quadratic sum rounds over $x$ or $v$ may follow, and keep this form.
4. *Switch.* Send $s_v=\sum_xa_xb(x,v)$ and check that $\sum_v\mathrm{eq}(r'',v)s_v=\gamma$. $\to\theta\in\mathbb{F}^7$. Let $\varphi_j$ take the coefficient of $\varpi^j$, and put $\varphi=\sum_j\mathrm{eq}(\theta,j)\varphi_j$. The claim is now on words: $\sum_x\varphi(a_x)w_x=\sum_v\varpi^v\varphi(s_v)$.
5. *Columns.* Run $\mu_0$ quadratic sum rounds over the coordinates of a column, ending at $r_0$. Send $`y_c=\tilde{f}_c(r_0)`$ and check the claim on them. $`\to_{g_c}\chi\in\mathbb{F}^{\omega}`$. Folding at all the $\chi_i$ gives one vector $f^{(1)}$, a folded oracle $`\bar{u}_0`$ and the claim $\tilde{f}^{(1)}(r_0)=\sum_c\mathrm{eq}(\chi,c)y_c$.
6. *Levels.* Level $l=1,\ldots,J$ starts from a linear claim about $`f^{(l)}\in\mathbb{F}^{k_{l-1}}`$. Send the oracle $u_l$ that encodes its $`k_{l-1}/k_l`$ blocks. $`\to_{g_o}\zeta\in\mathbb{F}^{\mu_{l-1}}`$, and send $\tilde{f}^{(l)}(\zeta)$. $`\to_{g_q}t_{l-1}`$ independent positions $i$, each with the claim $`\mathrm{Enc}f^{(l)}[i]=\bar{u}_{l-1}[i]`$. $\to\iota$, and add the $`t_{l-1}+2`$ claims by its powers. Quadratic sum rounds over the block index, each with $g_f$ work bits, fold the vector, its weight and the oracle, giving $f^{(l+1)}$ and $`\bar{u}_l`$.
7. *End.* Send $f^{(J+1)}$ and check the claim on it. $`\to_{g_q}t_J`$ positions, and check them against $`\bar{u}_J`$.

**Layout.** The protocol is compiled with a random oracle $G_s$, under domain tags that no other query uses, and each input parses in one way. An oracle is sent as the root of a binary Merkle tree of fixed depth, with 216-bit values and separate tags for leaves and inner nodes. Leaf $i$ holds the values at position $i$, and the verifier recomputes the path for each drawn position.

The transcript is a chain of 256-bit states from a fixed initial state, and a call holds the last state and at most one root. All parameters, the plane table, $\mathrm{id}$, $\mathrm{ch}$, the clear part and the first root enter before the first challenge, and every message and nonce enters before the next. Each arrow has a call of its own: its challenges, its work bits and the next state answer one input, which holds the nonce (several tags on one input count as one call). The parameters are constants of the verifier.

A cut leaves $q_3$ and $\mathrm{ch}$ unchanged, so an object can be cut after it is sealed and keep its final proof.

### Soundness

A challenge has *round error* $\varepsilon$ if the transcript before it defines a *bad set* for it of probability at most $\varepsilon$. As in the work of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753), the extractor runs backward from the last message and needs no error correction.

**Theorem 4 (final proof).** Let the program be admissible, and let the final proof's list of claims satisfy (S1) and (S2).

(a) For a record with non-degenerate challenges, an extractor that interpolates each column once returns a valid body from every accepted transcript that avoids the bad sets, with these round errors.

| Challenge | Error |
| --- | --- |
| $\varrho$; a cubic round; $\vartheta$; a round over lanes | $2^{13}$, 3, 130 and 2 times $\ell_0/\vert\mathbb{K}\vert$ |
| $\upsilon$ | $`6\ell_02^{-g_{\upsilon}}/p'`$ |
| $r'$ or $\theta$; a round of steps 3 and 5; a point on a line | 7, 2 and 1 times $\ell_0/\vert\mathbb{F}\vert$ |
| $\chi$ | $\omega(b_0+\ell_0)2^{-g_c}/\vert\mathbb{F}\vert$ |
| $\zeta$ at level $l$ | $`\binom{\ell_l}{2}\mu_{l-1}2^{-g_o}/\vert\mathbb{F}\vert`$ |
| $\iota$ at level $l$ | $`(t_{l-1}+1)\ell_l/\vert\mathbb{F}\vert`$ |
| a fold at level $l$ | $(b_l+2\ell_l)2^{-g_f}/\vert\mathbb{F}\vert$ |
| the positions in tree $l$ | $(A_l/n_l)^{t_l}2^{-g_q}$ |

(b) Let the protocol be compiled with the layout above, and let all round errors be at most $2^{-108}$. Take the game of Section D with $Q\ge 3$ classical queries. Then a fixed function of the history reads a body for each accepted final proof. The probability that Chained and non-degeneracy hold and some body read is not valid is at most

```math
\kappa_0=Q2^{-108}+2Q^22^{-216}+4Q^22^{-256}.
```

With the reading time counted in $T$, Theorem 3 applies to sealed objects with this $\kappa_0$.

*Proof.* (a) At each stage the *candidates* are the list $\Lambda$ of the current, partly folded oracle. A candidate is *live* if the current claims and sent values are true of it, and otherwise *dead*. At the start, live means that all sealed claims hold. We show that, outside the bad sets and with all checks passed, each live candidate has a live predecessor one stage earlier. A star marks a value that is true of the candidate, and $g$ work bits divide a probability by $2^g$.

Until $\chi$ is drawn the candidates are $\Lambda(u_0)$, each its own predecessor. So we show that a dead one stays dead, and take the union over at most $\ell_0$ of them.

*Step 1.* By (S1), $\xi^{320}\Pi_s\ne 0$, so $\Pi_s(\varrho)\ne 0$ except with probability $2^{13}/|\mathbb{K}|$. By (S2) the summand has degree 3 in each row variable. If the check passes on a false claim, some sent value is false, and the error of the batch is a nonzero polynomial in $\vartheta$. The batch is $`\sum_v\sum_j\pi'_j(v)\tilde{W}_j(r,v)`$ with public $`\pi'_j`$. So the rounds over lanes leave $`\gamma_0\ne\gamma_0^{*}`$, with $`\alpha_{\rho}=\tilde{\pi}'_j(r_{\lambda})\,\mathrm{eq}(r,i)`$ for row $i$ of column $j$.

*Step 2.* The ring map $\mathbb{Z}[Y,U]\to\mathbb{K}$ sends $`\Theta^{*}`$ to $`\gamma_0^{*}`$, so $`\Theta\ne\Theta^{*}`$. A coefficient of $`\Theta^{*}`$ lies in $[0,6\cdot 2^{52}\cdot 128\cdot 2^{20.6})\subset[0,2^{96})$. So $`\Theta-\Theta^{*}`$ is still nonzero modulo $p'$, and it has degree at most $4+2$.

*Step 3.* The true sums have $`\sum\hat{\epsilon}_v(\upsilon)m_v^{*}\equiv\Theta^{*}(\upsilon)`$. So unless $\upsilon$ is a zero of $`\Theta-\Theta^{*}`$, they fail the check, and some $`m_v\ne m_v^{*}`$. Both lie in $[0,2^{128}-2]$, as $`Np'<2^{127}`$. Hence $`\varpi^{m_v}\ne\varpi^{m_v^{*}}=V_0(v)`$, and the error at $r'$ is a nonzero multilinear polynomial. In each layer, $`\tilde{V}_i`$ at a point is the eq-weighted sum of the products, and the eq rounds keep it false. A pair with a false product has a false entry, so the error along the line has at most one zero. As eq weights sum to 1, a claim on $`\tilde{V}_{17}`$ has the stated form.

*Steps 4 and 5.* Some $`s_v\ne s_v^{*}`$. Each $\varphi_j$ is additive with values in $`\mathbb{F}_2`$, so $`\sum_v\varpi^v\varphi_j(s_v^{*})=\sum_x\varphi_j(a_x)w_x`$. The new claim's error is therefore $\sum_j\mathrm{eq}(\theta,j)D_j$, with $`D_j=\sum_v\varpi^v\varphi_j(s_v+s_v^{*})`$. Some $D_j\ne 0$, because the $\varpi^v$ are a basis. The rounds and the check of step 5 then leave some $`y_c\ne y_c^{*}`$.

*Folds.* Suppose that $z$ is not exceptional, and that a member of $\Lambda(u[z])$ agrees with $u[z]$ on a set $S$ with $|S|\ge A_l\ge k_l$. Then $u$ is a codeword on $S$. The member of $\Lambda(u)$ that interpolates it folds to the given one, by uniqueness, and is its predecessor. For $\chi$, expose the coordinates in turn. Each is exceptional for at most $b_0$ values, and for each dead member $`\sum_c\mathrm{eq}(\chi,c)(y_c+y_c^{*})`$ vanishes with probability at most $\omega/|\mathbb{F}|$. In a round of step 6, the fold of a dead member is live for at most two values.

*Levels.* Read each member of $\Lambda(u_l)$ as one vector. Call $\zeta$ bad if two members have the same value there. Otherwise at most one member $f^{\circ}$ has the sent value. Call the positions bad if $\mathrm{Enc}f^{\circ}$ agrees with $`\bar{u}_{l-1}`$ on all of them, but on fewer than $`A_{l-1}`$ in total. Call $\iota$ bad if the sum is true of a member for which one of the claims is false. A member that is live after $\iota$ is then $f^{\circ}$, lies in $`\Lambda(\bar{u}_{l-1})`$ and meets the incoming claim, so it is its own predecessor. At the end, $f^{(J+1)}$ plays the part of $f^{\circ}$ and is live by the check.

*The extractor.* From $f^{(l+1)}$, compute its set $S$ of agreement with $`\bar{u}_l`$, and interpolate each column of $u_l$ on $k_l$ points of $S$. All predecessors through the folds agree with their oracles on $S$, so this gives the live one. At $l=0$ apply Lemma 9.

(b) Fix the attacker's randomness and all random oracles but $G_s$. A *clash* is a fresh tree value or state that equals an earlier one, the initial state, or an input of its kind in the same or an earlier query. A query supplies at most three such targets of 216 bits and two of 256 bits. So clashes have probability at most $\frac{3}{2}Q(Q+1)2^{-216}+Q(Q+2)2^{-256}$, which is within the last two terms.

When a challenge is first asked for, read its transcript from the queries so far. Follow the states back to a call that holds the initial state, which gives all earlier messages and challenges. Follow each root down to the fixed depth, putting zeros where a query is missing or has the wrong kind or length. Take the record of the first $q_3$ whose answer holds $\mathrm{ch}$, among those whose chain blocks lead back to earlier queries. It is determined by the queries so far and the fixed oracles. If a state or the record is missing, or the record is degenerate, let the bad set be empty. The answer is fresh, so it is bad with probability at most $2^{-108}$.

Without clashes, a tree value or state in an input is output by at most one query, and that query is older. So no reading of a chain or tree changes later, and the calls of Verify resolve to themselves. By Chained, $\mathrm{ch}$ was answered before its first use in a final proof, and names the record that Verify derives. So each accepted final proof is read from the history as an accepted transcript with no bad challenge, and (a) applies. For the last claim, Lemma 5 already pays for Chained and non-degeneracy, so this is the reading that Section D asks for. ∎

**Parameters.** We use two trees, with $A_l$ set to 1.05 and 1.08 times $`\sqrt{n_lk_l}`$ and 22 columns in the first tree, and we set the work bits to $g_{\upsilon}=8$, $g_c=20$, $g_o=0$, $g_q=22$ and $g_f=16$.

| Tree $l$ | $n_l$ | $k_l$ | $A_l$ | $t_l$ | $\ell_l$ | $\log_2b_l$ |
| --- | --: | --: | --: | --: | --: | --: |
| 0 | $2^{20}$ | $2^{12}$ | 68,813 | 22 | 153 | 37.0 |
| 1 | $2^{19}$ | $2^8$ | 12,513 | 16 | 280 | 35.6 |

[Every round error](../../code/recursion/depth-tolerant-merge/seal_params.out) in the table of Theorem 4 is then at most $2^{-108}$, and [the proof takes](../../code/recursion/depth-tolerant-merge/seal_test.out) 48 kB. Reading a body is cheap. The first oracle has $22\cdot 2^{20}<2^{25}$ values to fold, and fast interpolation of $2^{17}$ words takes about $2^{17}\cdot 17^2$ times a small constant, so we estimate $2^{30}$ field operations in all. That body is valid, which is all that Theorem 3 needs, though it may not pass the stricter decider: validity allows a quotient gate $0/0$.
