# The sieve cascade: straight-line extraction from a tower of proofs

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, replaces the proofs of many payments with one short proof. With hashes, a natural way to do that is a *tower*, a fixed stack of proofs. The first layer proves that every wallet's proof verifies, the second proves that the first verifies, and so on. Only the top layer is published in full. The others are *hidden*: their Merkle openings appear only as the witness of the layer above.

The difficulty is to argue that whoever made the tower knew the wallet proofs. The usual extractor for a hash-based proof models the Merkle hash as a random oracle, and reads the witness from the log of the prover's queries. It is *straight-line*: it watches one run and never rewinds. But in a tower the next layer computes that hash in a circuit, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments cannot prove general statements about their own random oracle. So one hash is usually treated as both oracle and circuit, which is the random-oracle heuristic of [Chapter 7](../../07-recursion.md). Can we extract from hidden layers without treating their trees that way?

We give the two jobs to two hashes. Hidden trees use a fixed hash $h$, of which we ask only collision resistance. A random oracle $G$ supplies the challenges and is never computed in a circuit. Then we make the prover show its witness to $G$ anyway, with a proof of work that it can hardly finish without hashing enough pieces of the witness to determine it. We call this a *sieve*, because the extractor must sift those pieces from whatever else the prover has asked.

Theorem 1 shows that the sieve extracts, and Theorem 2 that a tower with a sieve in each hidden layer has a straight-line extractor. Both cover classical attackers. Theorem 2 needs each hidden layer to be *pinned*, which roughly means that its early messages fix its witness. Section E proves this for modified forms of two protocols of these notes, one for a first layer that holds a block and one for the layers above it.

The extractor returns accepted wallet proofs, so an attack on a ledger with these block proofs becomes an attack on a ledger that checks every wallet proof itself. Getting from those proofs to the spends behind them is a separate step, and it keeps a heuristic: it treats the wallet proofs' own hash as an oracle, although the first layer computes that hash. Section F gives that step for non-recursive wallet proofs whose circuits avoid their own hash. It also gives a variant that stays in one model, never treating a hash as both oracle and circuit, for a few hundred bytes per payment.

Sieves are short. For a block of 7,500 payments whose wallet proofs take 111 kB each when written out in full, the first layer's witness is 850 MB. Its sieve publishes [7.1 kB](../../code/recursion/sieve-cascade-extraction/sieve.py), and the tower's three sieves publish 9.6 kB in all. With our circuit for the wallet proof's verifier (Assumption 1 in Section G), we compute 40 kB for the whole block proof with the smaller proving budget of Section G, and estimate 2 s to verify it when all the wallet circuits are of one size class. A *heuristic tower*, which has no sieves and [accepts the heuristic](short-proof-tower.md), would take 24 kB. A single *flat proof* over all the wallet proofs, which hides no trees, would take 130 kB. Our saving over it is only 3.5% of the 2.6 MB of payment data that the block keeps on chain, so the interest here lies mostly in the extraction.

## The idea

**Make the prover hash its witness.** A few kilobytes cannot hold 850 MB, so the extractor will have to find the witness in the log of $G$. Write the witness as an array of $m$ rows and $k$ columns, and extend each row to length $n$ with a Reed–Solomon code. Any $k$ of the $n$ columns now determine the witness, so we want the prover to feed at least $k$ of them to $G$.

We set it a puzzle. Hashing a column assigns it to one of $n$ bins. The prover starts from a counter, whose hash names a bin. It picks a column from that bin and hashes it onto the chain so far, which names the next bin, and so on. If a bin is empty, the chain dies. The goal is a chain of 30 columns whose hashes also have 28 prescribed bits equal to zero.

A prover that has hashed every column finds one per bin on average, so a counter yields one full chain on average, and about $2^{28}$ counters solve the puzzle. A prover that has hashed only a tenth of the columns loses a factor of ten at each of the 30 steps. It needs $10^{30}\approx 2^{100}$ times as many counters, or about $2^{128}$. So if $k$ is just under $n/10$, a solution is good evidence that the log holds $k$ columns. These are the parameters with which we start on the 850 MB witness.

The prover publishes the 30 columns without Merkle paths. Each is a linear function of the witness, so the layer can prove that they are right along with everything else that it proves.

This puzzle is the Telescope construction of [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655). They use it for straight-line extraction from an encoded witness, following [Ganesh et al.](https://eprint.iacr.org/2022/1618), who build on [Fischlin](https://doi.org/10.1007/11535218_10)'s proofs of work (CRYPTO 2005). In those works each symbol can be checked on its own. Our bare columns cannot, and that raises a new problem.

**Sift out the junk.** A malicious prover can bury the true columns under any number of false ones. So the last hash of the chain also returns a random vector $\rho$, which *folds* the $m$ rows into one. Take two rows, read as polynomials $p$ and $q$, and let $\rho=(1,\lambda)$. Suppose that the extractor knows the fold $p+\lambda q$. It keeps a logged column $(a,b)$ for the point $x$ only if

```math
a+\lambda b=(p+\lambda q)(x).
```

The true column always passes. A false one passes for at most one value of $\lambda$, and the extractor reads only the columns that were logged before $\lambda$ was drawn. Error correction removes the few that slip through. The test is a linear *fingerprint*. [Hendricks, Ganger and Reiter](https://doi.org/10.1145/1281100.1281122) (PODC 2007) use such fingerprints to check the pieces of dispersed data, and related checks appear in the schemes of [Nazirkhanova, Neu and Tse](https://eprint.iacr.org/2021/1544) and of [Evans, Mohnblatt and Angeris](https://eprint.iacr.org/2025/034).

**Sieve the fold.** How does the extractor learn the fold? It is just another witness, $m$ times shorter, so we sieve it in turn. With four rows, six levels of this cascade take 850 MB down to a *tail* of 208 kB, and publish 105 columns in all. The extractor runs the cascade backward: the tail sifts the last level, the result sifts the level before, and so on.

Even the tail need not be published. It can be one more hidden message of its layer, and so part of the next layer's witness, which has a sieve of its own. The top layer needs no sieve. No circuit checks it, so its trees can use $G$ and the usual extractor applies. Extraction starts there and works down.

**Fix the witness first.** All of this supposes that there is a definite witness for columns to be true or false about, before the puzzle starts. The layer has committed to one, but with $h$, which leaves no log. Fortunately the extractor never opens that commitment. Only the analysis needs to know what is inside, and it can define the contents as the openings that the prover is likeliest to give. A prover that often gives others can be run twice to find a collision in $h$. So there is rewinding, but only in the collision finder. It costs a square root in the bound, which is why our hidden trees have 512-bit digests.

## A. Model

We write $`[n]=\{1,\ldots,n\}`$ and $\langle\rho,s\rangle=\sum_i\rho_is_i$.

**Two hashes.** $G$ is a classical random oracle, and no proved statement evaluates it. Every input starts with a *type*, which fixes the format of the input and the finite set from which the answer is drawn uniformly. Reading any part of an answer counts as one query. Inputs that fit no format are answered like any other and play no further role.

The function $h$ is a fixed hash with $\sigma$-bit output, and circuits may contain it. We assume collision resistance only against the explicit collision finders of Section D. A finder has *work factor* $W$ if it succeeds in time $t$ with probability at most $t/W$. Time includes any precomputation on $h$, since a finder runs the attacker's code, and that code could hold a collision of the fixed hash.

**The experiment.** All parties, verifiers included, form one randomized process, the *experiment*, which makes at most $Q\ge 3$ distinct queries. A query is *fresh* when first asked, and repeats are answered from the log. The *history* is the sequence of all randomness and all whole answers drawn so far. Some answers begin with *grinding bits*, which a prover must make zero by trying nonces, and we draw these before the rest of the answer. A machine may draw the blocks of a long answer on first use and remember them, since this does not change their distribution.

**Parameter sets.** The protocol fixes a finite family of *identifiers* $\mathsf{id}$, independent of $G$. An identifier names the network and everything that a verifier uses besides the statement and the proof. That includes the wallet proofs' verifier, circuits and hash, the number of layers, and every shape, field, basis, point set and grinding level. All identifiers share $h$. The prover's only choice of parameters is $\mathsf{id}$, and every type names it, so Sections B and C apply to each identifier and layer separately.

**Tags.** Our extractor depends on the order of queries, and tags enforce that order. Some answers contain a uniform $\tau$-bit *tag*, and an input may *name* at most two tags. A *clash* is a fresh answer whose tag equals an earlier tag, or equals a tag named in that query or an earlier one.

**Lemma 1 (tags).** A clash has probability at most $2Q^2/2^{\tau}$. Without a clash, if a logged query $y$ names the tag of a logged query $y'$, then $y'$ was asked first and no other query has that tag.

*Proof.* The $i$-th answer must avoid at most $(i-1)+2i$ values, and $`\sum_{i\le Q}3i\le 2Q^2`$ for $Q\ge 3$. If $y'$ were fresh no earlier than $y$, its tag would already have been named, which is a clash. Two equal tags are a clash too. ∎

## B. The sieve cascade

### Words and columns

Let $F$ be a finite field. The cascade has $r$ levels, $i=0,\ldots,r-1$. Each level has its own values of the following positive integers, and we drop the level's subscript when it is clear.

| Symbol | Meaning |
|-|-|
| $m\ge 2$ and $k$ | The rows and columns of the level's array |
| $n\le\vert F\vert$ | The length of the code, and the number of bins |
| $u$ | The length of a chain |
| $g$, $\gamma$ and $w=g+\gamma$ | The bits that must be zero at the start of a chain, at its end, and in all |
| $c$ and $d=c2^w$ | A search may try $d$ counters, which give $c$ solutions on average |

The *word* of level $i$ is an $m\times k$ array $U_i$ over $F$. Fix a basis of $`F[X]_{<k}`$ and $n$ distinct points of $F$. The map $\mathrm{Enc}$ reads each row as a polynomial and evaluates it at the points, and $`\mathrm{Enc}(U)_j\in F^m`$ is column $j$ of the result.

The input $D\in F^N$, padded with zeros, is $U_0$. Each level ends by drawing a vector $\rho\in F^m$, and the fold $\rho U_i\in F^k$, padded and reshaped, is $`U_{i+1}`$. The last fold $U_r$ is the tail.

An *element* is a purported column with its position: a pair $\mathsf{e}=(j,s)\in[n]\times F^m$. Each element must have exactly one valid encoding. Other strings, including those with stray padding bits, fit no format. Proposition 1 will show that extraction fails without this rule.

### One level

A level starts from a tag $`\mathsf{st}_i`$ and makes five types of query, each of which also names the level. The values $S$ and $`\mathsf{c}_l`$ are tags too. No tag is ever sent, since the verifier recomputes them.

| Query | Answer | Purpose |
|-|-|-|
| $`(\mathsf{salt},\mathsf{st}_i,\varsigma)`$, $\varsigma\in[16]$ | $S$ | Opens one of sixteen attempts |
| $(\mathsf{bin},S,\mathsf{e})$ | $B(\mathsf{e})\in[n]$ | Assigns an element to a bin |
| $(\mathsf{root},S,v)$, $v\in[d]$ | $`z_0\in\{0,1\}^g`$, $b_0\in[n]$, $`\mathsf{c}_0`$ | Starts a chain from the counter $v$, and names its first bin |
| $`(\mathsf{link},l,S,\mathsf{c}_{l-1},\mathsf{e}_l)`$, $`1\le l<u`$ | $b_l\in[n]$, $`\mathsf{c}_l`$ | Adds an element, and names the next bin |
| $`(\mathsf{fin},S,\mathsf{c}_{u-1},\mathsf{e}_u)`$ | $`z\in\{0,1\}^{\gamma}`$, $`\rho\in\{1\}\times F^{m-1}`$, $`\mathsf{st}_{i+1}`$ | Adds the last element, and draws the fold |

A bin, root, link or $\mathsf{fin}$ query is *under* the answer $S$ of a salt query if it has the same identifier, layer and level, and has $S$ in its $S$ slot. Each query holds at most one element, so every piece of junk costs the prover a query.

A *level certificate* is a tuple $`(\varsigma,v,\mathsf{e}_1,\ldots,\mathsf{e}_u)`$, and its elements are the *hits*. It is *pre-valid* if $z_0=0$ and each hit lies in the bin named just before it, that is, $`B(\mathsf{e}_l)=b_{l-1}`$ for all $l$. It is *valid* if also $z=0$. For $c\le 8$ it takes $u(m\log_2|F|+\lceil\log_2 n\rceil)+w+7$ bits. A *certificate* consists of $r$ level certificates, which form its *clear part*, and a claimed tail $`\hat{U}_r`$.

### The three algorithms

**The prover** is given $`\mathsf{st}_0`$ and $D$. At level $i$ it takes a salt and hashes all $n$ columns of $\mathrm{Enc}(U_i)$ into bins. For each root $v=1,2,\ldots$ with $z_0=0$ it searches depth first, where the children of a node are the columns in the bin that the node names. It stops at the first valid chain and folds. If all $d$ roots fail, it takes the next salt.

**The verifier** reads only the clear part, makes $2u+2$ queries per level, and rejects unless every level is valid. It cannot tell whether the hits are columns of anything, so it outputs *claims* $\Gamma$ for someone else to check:

- every hit $(j,s)$ of level $i$ has $`s=\mathrm{Enc}(U_i(D))_j`$;
- $`\hat{U}_r=U_r(D)`$.

Here $U_i(D)$ is $D$ folded by the certificate's vectors $\rho$. Encoding and folding are linear, so the claims are equations $\phi(D)=y$, where each $\phi$ is an $F$-linear functional fixed by the clear part and its oracle answers.

**The extractor** $\mathcal{E}$ is given the log, $`\mathsf{st}_0`$ and the certificate, and it neither queries nor programs $G$. It holds a fold $\hat{f}\in F^k$, at first $`\hat{U}_r`$, and does the following for $i=r-1,\ldots,0$.

1. Collect the distinct elements in queries under the $S$ of level $i$, up to and including the certificate's $\mathsf{fin}$ query.
2. Keep $(j,s)$ if $`\langle\rho,s\rangle=\mathrm{Enc}(\hat{f})_j`$.
3. Drop every position $j$ that has two or more kept values.
4. Decode each row uniquely on the remaining positions. The resulting array, without its padding, is the next $\hat{f}$, or at level 0 the output.

### What it means to extract

The sieve binds nothing by itself. An outer protocol must narrow the word to a few candidates before the sieve starts, and must then enforce that $\Gamma$ is true of one of them. The *pinned-word game* keeps only that much of the outer protocol.

The game is played for one identifier and layer, which fix the sieve's parameters and types. Certain *pinning queries* have answers that contain a tag. A function $\mathrm{Cand}$ maps the history, up to and including a fresh answer of this kind, to a list of at most $K$ words. It may be any function, and need not be efficient. The experiment outputs any number of pairs, each a tag $`\mathsf{st}_0`$ of a logged pinning query and a certificate, and runs the verifier on them. It *wins* if, for some pair, the verifier accepts, $\Gamma$ is true of a member $D$ of that query's list, and $\mathcal{E}$ does not return $D$.

## C. Why the sieve extracts

A prover has two ways to defeat the extractor. It can finish a chain after logging too few true columns, or it can get so much junk past the fingerprint that decoding fails. The first is the calculation that we made with a tenth of the columns. The second takes more care, because every valid chain comes with its own $\rho$, and a prover that has several can choose the one that suits its junk.

There is a trade-off that works in our favor. Suppose that the prover has logged $t$ true columns. Decoding survives $t-k$ pieces of junk. If $t$ is barely above $k$, a little junk would do, but then the $d$ roots are very unlikely to lead to any valid chain. If $t$ is near $n$, there are a few valid chains, but nearly $n-k$ pieces of junk must pass at once. To cover everything in between, we need a tail bound on the number of chains for each $t$.

**Lemma 2 (forest count).** Put $t$ balls independently and uniformly into $n$ bins, and let $\mu=t/n$. Take $d$ roots, each alive with probability $2^{-g}$. Every alive root, and every descendant at depth below $u$, draws a uniform bin and has one child per ball in it. All draws are independent. Let $Z$ count the nodes at depth $u$. For any integer $L\ge 1$ and any $x_0>0$, put $`x_{l+1}=\mu((1+x_l)^L-1)/L`$. Then for every $f$,

```math
\Pr[Z\ge f]\le\frac{n\mu^{L+1}}{(L+1)!}+\exp\big(c2^{\gamma}x_u-f\ln(1+x_0)\big).
```

*Proof.* Some bin has more than $L$ balls with probability at most $n\binom{t}{L+1}n^{-L-1}$, which is below the first term. So fix a placement in which every load is at most $L$. The trees are then independent branching processes, and a node's number of children $\xi$ lies in $[0,L]$ and has mean $\mu$.

Let $`\psi(y)=\mathbb{E}\,y^{\xi}`$. The map $\xi\mapsto(1+x)^{\xi}$ is convex, so it lies below its chord $1+(\xi/L)((1+x)^L-1)$, and therefore $`\psi(1+x_l)\le 1+x_{l+1}`$. For an alive root with $Z'$ nodes at depth $u$, the expectation $\mathbb{E}(1+x_0)^{Z'}$ is the $u$-fold iterate of the increasing map $\psi$ at $1+x_0$, so it is at most $1+x_u$. Hence $\mathbb{E}(1+x_0)^Z\le(1+2^{-g}x_u)^d\le\exp(c2^{\gamma}x_u)$, and Markov's inequality gives the second term. ∎

**Lemma 3 (fingerprint).** For $\delta\ne 0$ in $F^m$ and uniform $`\rho\in\{1\}\times F^{m-1}`$, we have $\langle\rho,\delta\rangle=0$ with probability at most $1/|F|$.

*Proof.* As a function of $(\rho_2,\ldots,\rho_m)$, the product is a nonzero constant or a non-constant affine form. ∎

Now divide the range of $t$ into intervals. For each level fix integers $`k\le t_0<t_1<\ldots<t_A=n`$, and use Lemma 2 to choose reals $f_a$ and $\delta_a$ with $\Pr[Z\ge f_a]\le\delta_a$ at $t=t_a$. Put

```math
\varepsilon_{\mathrm{hit}}=2^{-w}\Big(\frac{t_0}{n}\Big)^u,\qquad\varepsilon_{\mathrm{many}}=\sum_{a=1}^A\delta_a,\qquad\varepsilon_{\mathrm{dec}}=\frac{2^{-\gamma}}{|F|}\sum_{a=1}^A\frac{f_a}{t_{a-1}-k+2}.
```

Each is an error per query. The first is for finding a valid chain among only $t_0$ true columns, the second for having unusually many chains to choose from, and the third for spoiling the decoding with junk. Let $`\varepsilon_{\mathrm{sv}}`$ be the largest of the three, over all levels.

**Theorem 1 (the sieve extracts).** Fix an identifier and a layer, and let $\bar{Q}$ be the expected number of fresh queries of its five types. The experiment wins the pinned-word game without a clash with probability at most $`K\bar{Q}\varepsilon_{\mathrm{sv}}`$. So it wins with probability at most

```math
KQ\varepsilon_{\mathrm{sv}}+\frac{2Q^2}{2^{\tau}}.
```

The obstacle in the proof is that the prover chooses its columns adaptively, after seeing where earlier ones fell. We remove that freedom by numbering the true columns in the order in which they appear, and drawing the oracle's answers in advance for the numbers. Whichever column the prover asks about fifth falls into the bin drawn for number five.

*Proof.* Stop the experiment at the first clash. Fix $\eta\le K$ and consider only wins through the $\eta$-th member of a list. A union bound over $\eta$ gives the factor $K$.

*True and junk elements.* All the queries below have types that name the identifier and layer of the game, and the others play no role. Call a query *linked* if its tags lead back to a candidate word, in the following sense.

- A salt query of level 0 is linked if it names the tag of an earlier pinning query whose list has an $\eta$-th member.
- A root query is linked if its $S$ is the tag of an earlier linked salt query of its level.
- A link or $\mathsf{fin}$ query is linked if its $\mathsf{c}$ is the tag of an earlier linked query of the preceding type, with the same $S$.
- A salt query of level $i+1$ is linked if it names the tag of an earlier linked $\mathsf{fin}$ query of level $i$.

Tags are distinct, so a linked query has one chain of ancestors. A linked salt query therefore has a *true word* $U(S)$, namely the list member folded by the vectors $\rho$ on that chain. This word is a function of the history before $S$ is drawn, and no earlier query names $S$. The elements $`(j,\mathrm{Enc}(U(S))_j)`$ are *true* under $S$, and all others are *junk*. Number the true elements $1,2,\ldots$ by their first appearance in a query under $S$.

*Answers drawn in advance.* For every log position $\iota\in[Q]$ and every level, draw independent uniform *cells* $`Y_{\iota}[q]`$ and $`X_{\iota,v}[q_1\cdots q_l]`$, for all $v\in[d]$, $0\le l\le u$ and $q,q_1,\ldots,q_l\in[n]$. Suppose that query $\iota$ turns out to be a linked salt query with answer $S$. Then we answer the bin query of true element $q$ from $`Y_{\iota}[q]`$, and root query $v$ from $`X_{\iota,v}[\,]`$. We answer a linked link or $\mathsf{fin}$ query from $`X_{\iota,v}[q_1\cdots q_l]`$ if its chain has root $v$ and true elements $q_1,\ldots,q_l$. All other queries get new randomness.

A cell determines its query, because an element has one encoding and, by induction on $l$, the preceding query and its tag are unique. So no two fresh queries read the same cell, the history decides which cell is read next, and the experiment has its original distribution. Since $\mathrm{Cand}$ reads only the history, we also have the following fact.

> (∗) For any set $\mathcal{X}$ of cells, the history up to the first query that reads a cell of $\mathcal{X}$ is a function of the other cells and the remaining randomness.

The cells settle which chains exist, whether or not anyone finds them. Call $(v;q_1,\ldots,q_u)$ *pre-valid* under $\iota$ if the $z_0$ part of $`X_{\iota,v}[\,]`$ is zero and the bin part of $`X_{\iota,v}[q_1\cdots q_{l-1}]`$ equals $`Y_{\iota}[q_l]`$ for all $l\le u$. Call it *valid* if also the $z$ part of its last cell, $`X_{\iota,v}[q_1\cdots q_u]`$, is zero.

For a query $y$ that reads a last cell, let $t_y$ and $J_y$ count the true and the junk elements seen under $S$ up to and including $y$. The entries $q_l$ of its tuple are all at most $t_y$. Let $N_y$ count those of the $J_y$ junk elements that pass the fingerprint, meaning that $`\langle\rho,s-\mathrm{Enc}(U(S))_j\rangle=0`$ for the $\rho$ of $y$. We now bound three bad events.

*Thin* is the event that a root query $(S,v)$ is asked and some tuple in $[t_0]^u$ is valid for it. The root query is the first to read any cell of $`X_{\iota,v}`$. So by (∗) those cells are independent of $`Y_{\iota}`$ and of the event that the query is asked, taken together. A tuple prescribes values in $u+1$ distinct cells, even if it repeats an entry, so it is valid with probability $2^{-w}n^{-u}$. There are $t_0^u$ tuples. So Thin has probability at most $`\varepsilon_{\mathrm{hit}}`$ times the expected number of root queries.

*Many* is the event that some query $\iota$ is a linked salt query and, for some $a$, at least $f_a$ tuples with entries in $[t_a]$ are pre-valid under $\iota$. By (∗) the first condition is independent of all the cells of $\iota$. The count is the $Z$ of Lemma 2, with balls $`Y_{\iota}[1],\ldots,Y_{\iota}[t_a]`$. So Many has probability at most $`\varepsilon_{\mathrm{many}}`$ times the expected number of salt queries.

For the third event, say that $y$ has *scale* $a$ if its tuple is pre-valid and $`t_{a-1}<t_y\le t_a`$. Its *rank* is its place, in log order, among the queries with the same $S$ and scale. *Decoy* is the event that some $y$ of scale $a$ and rank below $f_a$ has $z=0$ and $N_y>t_y-k$, which implies $`N_y\ge t_{a-1}-k+2`$.

Apply (∗) to a single last cell. Whether it is read, and the scale, rank and junk of the query that reads it, are all determined without it. By Lemma 3, $N_y$ then has mean at most $J_y/|F|$. The parts $z$ and $\rho$ are independent, so by Markov's inequality this query causes Decoy with probability at most

```math
\frac{2^{-\gamma}J_y}{(t_{a-1}-k+2)\,|F|}.
```

Now sum over last cells. Each $S$ and $a$ contribute fewer than $f_a$ terms, and each $J_y$ is at most the final amount of junk under $S$. A query has one $S$ slot and at most one element, so it adds to that amount for at most one $S$. Hence Decoy has probability at most $`\varepsilon_{\mathrm{dec}}`$ times the expected number of queries that hold an element.

Root queries, salt queries and queries that hold an element are disjoint, so the three events have total probability at most $`\bar{Q}\varepsilon_{\mathrm{sv}}`$.

*Decoding.* Assume that none of them occurs and that there is no clash. Suppose that the verifier accepts and that $\Gamma$ is true of the $\eta$-th member $D$. By Lemma 1 the verifier's salt, root, link and $\mathsf{fin}$ queries form one linked chain, whose true words are the $U_i(D)$. All the hits are true, so each level ends in a query $y$ with a valid tuple.

Without Thin, $t=t_y$ exceeds $t_0$, so $y$ has a scale $a$. Distinct queries of that scale have distinct pre-valid tuples with entries in $[t_a]$, so without Many the rank of $y$ is below $f_a$. Without Decoy, then, $N_y\le t-k$.

By downward induction on the level, $\hat{f}=\rho U_i$. So $`\mathrm{Enc}(\hat{f})_j=\langle\rho,\mathrm{Enc}(U_i)_j\rangle`$, and $\mathcal{E}$ keeps the $t$ true elements and $N_y$ junk ones. Suppose that $e_1$ of the true positions also hold kept junk, and are dropped, and that $e_2$ other positions hold exactly one kept value. Then $e_1+e_2\le N_y$. There remain $t-e_1+e_2$ positions, with at most $e_2$ errors per row, and

```math
(t-e_1+e_2)-2e_2\ge t-N_y\ge k.
```

So the code punctured to those positions has distance above $2e_2$, and unique decoding returns $U_i$. ∎

### The honest prover's work

**Lemma 4 (completeness and cost).** Let $D$ be fixed before $`\mathsf{st}_0`$ is drawn, and exclude clashes. Let $L\ge 1$ be an integer with $\varphi=1-uL2^{-\gamma}/2>0$. The honest prover's claims are true of $D$, and one salt fails with probability at most $e^{-c\varphi}+n/(L+1)!$. Given that every bin's load is at most $L$, a salt takes at most $1+n+2^w(1+u2^{-g})/\varphi$ queries on average.

*Proof.* Use the cells with $t=n$, so that $\mu=1$, and fix a placement with loads at most $L$. Let $x_l$ be the probability that a node $l$ steps above depth $u$ has a valid descendant, so that $x_0=2^{-\gamma}$ and $`x_{l+1}=1-\mathbb{E}(1-x_l)^{\xi}\le x_l`$. We have $(1-x)^{\xi}\le 1-\xi x+\binom{\xi}{2}x^2$ and $\mathbb{E}\binom{\xi}{2}\le L/2$. Therefore $`x_{l+1}\ge x_l(1-Lx_0/2)`$, and $x_u\ge x_0\varphi$.

The $d$ roots are independent, and each succeeds with probability at least $2^{-w}\varphi$, which gives the failure bound. A root costs one query and, if it is alive, one per node, with one node per depth on average. Whether a root is tried depends only on earlier roots, and at most $2^w/\varphi$ are tried on average. ∎

The lemma shows what splitting the $w$ zero bits achieves. The $g$ bits at the start dispose of most roots in one query, and the $\gamma$ bits at the end keep $\varphi$ near 1. The sieves of Section G take $c=6$ and $g=\lceil\log_2 u\rceil+2$, and with $L=41$ they have $\varphi>0.999$. A salt then fails with probability at most 0.25%, and all sixteen with probability at most $2^{-138}$. A salt costs at most $n+1.26\cdot 2^w$ queries on average.

### Why the rules are needed

Simple attacks on our sieve show that its rules matter, and that this extractor needs chains about as long as Theorem 1 asks.

**Proposition 1 (the rules are needed).**

- (a) If $D'-D$ lies in the kernel of every functional of $\Gamma$, then $\Gamma$ is true of both words or of neither. So the word must be pinned before $`\mathsf{st}_0`$ is drawn.
- (b) If $\mathcal{E}$ reads past the $\mathsf{fin}$ query, then $n$ more queries make it fail always.
- (c) If every column has a second accepted encoding that $\mathcal{E}$ treats as distinct, then $n$ more queries make it fail always.
- (d) Given loads at most $L$, a prover that uses only $k-1$ columns at one level finds a valid chain with probability at least $2^{-w}((k-1)/n)^u\varphi$ per root, and $\mathcal{E}$ fails on that chain.

*Proof.* Part (a) is linearity. For (b), run the honest prover, and on seeing $\rho$ choose $\delta\ne 0$ with $\langle\rho,\delta\rangle=0$. Query $(j,s_j+\delta)$ for every column $s_j$. Now every position has two kept values and is dropped. For (c), query the second encodings before the search, with the same effect. For (d), the proof of Lemma 4 with mean $\mu=(k-1)/n$ gives $`x_{l+1}\ge\mu x_l(1-Lx_0/2)`$, and $\mathcal{E}$ is left with fewer than $k$ positions. ∎

By (d), $`\varepsilon_{\mathrm{hit}}`$ is tight for this extractor up to the factor $(t_0/(k-1))^u/\varphi$, which for $\varphi$ near 1 is close to 1 whenever $t_0-k+1$ is small beside $k/u$.

Types must name the parameter set for a similar reason. The test of validity never uses $k$, the basis or the points. If types left them out, one clear part would be valid for several shapes, and $K$ would grow by their number.

A heuristic count shows what the field size and the limit of $d$ roots are for. A prover can log junk in groups of $n-k+1$ elements, each group displaced from the true columns along one direction, so that the whole group passes whenever $\rho$ is orthogonal to that direction. With about $Q/n$ groups and $c$ valid chains to choose from, it wins with probability near $cQ/(n|F|)$. So $\log_2|F|$ cannot fall below about $\log_2(Q/n)$. At $Q=2^{128}$ that is 101 to 104 bits over the levels of the first sieve of Section G, for which Theorem 1 asks 112. If $d$ were unbounded, the prover could spend half its queries on finding more chains, and win with probability near $Q^2/(2^{w+2}n|F|)$. The field would then need about 200 bits.

## D. Towers of hidden layers

It remains to build the outer protocol. Each layer starts from a public-coin *oracle proof*, an interactive proof in which the prover sends long strings and the verifier reads a few positions of each. We leave a gap for the sieve after some round $p$, and ask that the rounds up to $p$ already narrow the witness to a short list. As in round-by-round soundness, a cheating prover can escape from the list only by hitting a small set of bad challenges in some round.

**Definition 1 (pinned oracle proof).** Let $\mathcal{R}$ be an efficiently decidable relation, independent of $G$, whose witnesses are words $D\in F^N$. Consider an oracle proof with rounds $i=1,\ldots,R$, each a string $m_i$ followed by a uniform challenge $\chi_i$, and possibly with a last message. Suppose that it has this form.

- After round $`p<R`$, both parties receive the functionals and clear values that a sieve verifier outputs. The string $`m_{p+1}`$ is read in full and contains the claimed tail, which completes $\Gamma$.
- Some rounds are *clear*: their strings will be published as they are. The positions read from the other strings depend only on the statement, the functionals, the challenges and the clear messages.
- The proof is complete for witnesses of which $\Gamma$ is true.

The proof is *pinned*, with list size $K$ and errors $\varepsilon_i$, if there are functions $\mathrm{List}$ and $`\mathcal{B}_i`$, not necessarily efficient, with these properties.

- $\mathrm{List}(x,m_1,\chi_1,\ldots,m_p,\chi_p)$ is a list of at most $K$ witnesses for $x$.
- Every prefix $(x,m_1,\chi_1,\ldots,m_i)$, together with $\Gamma$ if $i>p$, defines a *bad set* $`\mathcal{B}_i`$ of challenges, of density at most $\varepsilon_i$.
- On every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the claims $\Gamma$ are true of a member of $\mathrm{List}$.

We call round $p$ the *pin*. The definition asks for no efficient way to find the list, since recovering the witness is the sieve's job.

### The tower

A tower has layers $\ell=1,\ldots,\Lambda$, and layer $\ell$ proves a statement $`x_{\ell}`$ of a relation $`\mathcal{R}_{\ell}`$. All of a layer's query types name $\mathsf{id}$ and $\ell$. As a subscript or in a type, $\ell$ stands for the pair $(\mathsf{id},\ell)$.

**A hidden layer**, with $`\ell<\Lambda`$, commits to each string $m_i$ that is not clear with a Merkle tree under $h$. The tree has a fixed shape with $`n_{\ell,i}`$ nodes. We think of each node as holding a string: a symbol of $m_i$ at a leaf, and the digests of its children's strings at an inner node. The commitment $\mu_i$ is the digest of the root's string. A message that is read in full has $`n_{\ell,i}=1`$, and a clear round has $\mu_i=m_i$ and $`n_{\ell,i}=0`$.

The challenges come from $G$, chained by tags. The query $`(\mathsf{init},x_{\ell})`$ returns $`\mathsf{tag}_0`$. The query $(\mathsf{round},i,\mathsf{ptr},\mu_i,\nu_i)$, with a nonce $\nu_i$, returns $`g_{\ell,i}`$ grinding bits and then $\chi_i$ and $`\mathsf{tag}_i`$. It *passes* if the grinding bits are zero. Where $`g_{\ell,i}`$ is not an integer, as in Section G, it passes if the first part of the answer falls below a threshold. The proofs use only that this part is drawn first and passes with probability at most $`2^{-g_{\ell,i}}`$. The pointer $\mathsf{ptr}$ is $`\mathsf{tag}_{i-1}`$, except where the sieve is spliced in: the sieve runs on the layer's witness with $`\mathsf{st}_0=\mathsf{tag}_p`$, and round $p+1$ has $`\mathsf{ptr}=\mathsf{st}_r`$.

The layer publishes every $(\mu_i,\nu_i)$ and the clear part of its sieve, so anyone can derive all its challenges outside the circuit. It keeps back the *body*, which consists of the last message and exactly one string for each node on a path from a read position to a root. The tail is in the body, as part of $`m_{p+1}`$. The predicate $`\mathrm{Check}_{\ell}`$ accepts a body if every string hashes to its slot in the parent's string, or to $\mu_i$ at the root, and the oracle proof's verifier accepts.

**The next layer** proves that there is such a body. Its statement $`x_{\ell+1}`$ is computed outside the circuit, and may be any string that, with $\mathsf{id}$, determines $`\mathrm{Check}_{\ell}`$ without reference to $G$. The witnesses of $`\mathcal{R}_{\ell+1}`$ are the accepted bodies, encoded injectively as words of a fixed length, and digests that can be recomputed may be left out. To fix the size of a body, we can sample one position from each of a fixed set of ranges, or cap its nodes, as in [the tower of Keccak layers](keccak-layer-tower.md). The relations may evaluate $h$ and any other fixed function.

**The top layer** $\Lambda$ is any argument for $`\mathcal{R}_{\Lambda}`$, in its own domain of $G$, that has a straight-line extractor in the following sense. The extractor reads the log up to each verification, and returns a witness for every accepted proof of the run, under every $\mathsf{id}$, except with probability $`\kappa_{\mathrm{top}}(Q)`$. Lemma 4 of [aggregation with challenges outside the circuit](native-challenge-aggregation.md) proves this for Merkle trees under $G$, given round-by-round knowledge soundness. Theorem 2 of [the tower of Keccak layers](keccak-layer-tower.md) covers that tower's last layer. It is stated for one proof, but the bad events that its proof bounds are events of the whole run. So one bound covers every accepted proof, and $`\kappa_{\mathrm{top}}(Q)=Q\varepsilon'+1.5Q^2/2^{256}`$. Here $\varepsilon'$ is that layer's largest round error after grinding, over all identifiers.

**The verifier** derives all the challenges, and requires that every round passes and every sieve is valid. It then computes $`x_2,\ldots,x_{\Lambda}`$ and verifies the top layer. It may first expand the proof by any deterministic procedure with access to $G$, such as a search for the low bits of nonces, and those queries count toward $Q$. Completeness follows layer by layer from Lemma 4, unless the prover runs out of salts or nonces.

### The extractor

The extractor $\mathrm{Ext}$ runs at each accepted proof, in order, and at most $`N_{\mathrm{max}}`$ times. It first extracts the top layer's witness, which is an accepted body of layer $\Lambda-1$. Then it does the following for $\ell=\Lambda-1,\ldots,1$, each time holding an accepted body of layer $\ell$.

1. If a witness is already stored under the key $`(\mathsf{id},\ell,x_{\ell})`$, which determines the relation and the statement, use that.
2. Otherwise read the tail from the body and run $\mathcal{E}$ on the current log. Test the output against $`\mathcal{R}_{\ell}`$, and store it if it is a witness. If it is not, the extraction fails.

The *extended experiment* is the experiment with $\mathrm{Ext}$ running alongside. It samples $G$ lazily, and stops at the first clash or failed extraction.

Storing witnesses keeps the extractor from reading the log again and again. Without a clash, each $S$ that a verifier uses descends from one $\mathsf{init}$ query, and $\mathcal{E}$ runs at most once per key, so every logged element is read at most once. If the experiment takes time $T$, the extended experiment therefore takes time

```math
T^{+}\le T+\theta Q+N_{\mathrm{max}}t_E.
```

Here $\theta$ bounds the cost per query: sampling and recording the answer, indexing it by its tag or digest and its $S$ slot, and $m-1$ products in $F$. The cost per proof is at most $t_E$, which covers the top extraction, with one lookup in that index for each node of its trees, the tests of the relations, and at each level one encoding and $m$ decodings of length at most $n$.

### What a hidden tree contains

Definition 1 speaks of whole strings $m_i$, but a hidden layer's prover gives us only a digest and, through the body, a few paths. To say what the string is, we freeze the experiment just after the digest is fixed and before its challenge is drawn. We look at all the ways in which the run could go on to defeat the extractor, and take the likeliest contents of each node.

**Forks.** A round query is *linked* if its pointer is the tag of the right earlier query, within the same identifier and layer. For round 1 that is an $\mathsf{init}$ query. For round $p+1$ it is the last query of a chain of salt, root, link and $\mathsf{fin}$ queries that runs through all levels and starts at a linked passing query of round $p$. For any other round $i$ it is a linked passing query of round $i-1$.

A *fork* $\mathsf{s}$ of type $(\ell,i)$ is a history that ends when the grinding bits of a fresh linked query of that type have been drawn and the query passes. Let $V(\mathsf{s})$ be the event that the run passes through $\mathsf{s}$, and let $`Q_{\ell,i}`$ be the expected number of fresh queries of the type. Grinding makes forks scarce: summed over the forks of one type,

```math
\sum_{\mathsf{s}}\Pr[V(\mathsf{s})]\le Q_{\ell,i}2^{-g_{\ell,i}}.
```

Let $`\mathsf{U}_{\ell}`$ be the event that the extended experiment stops because $\mathcal{E}$ failed at layer $`\ell<\Lambda`$. These events are disjoint, since the run stops once. A run is *useful* for a fork $\mathsf{s}$ of layer $\ell$ if $`\mathsf{U}_{\ell}`$ holds and the failing proof uses the query of $\mathsf{s}$. By Lemma 1 the failing proof uses exactly one fork in each round of that layer. So for each round, $`\mathsf{U}_{\ell}`$ is the disjoint union over $\mathsf{s}$ of the events that the run is useful for $\mathsf{s}$. In all of them the extractor holds an accepted body of layer $\ell$.

**Tables.** We fill in the *table* $`\Pi_{\mathsf{s}}`$ from the root down. For a node $v$ and a string $\omega$ in the format of that node, let $P_v(\omega)$ be the probability, given $V(\mathsf{s})$, that the run is useful and its body has $\omega$ at $v$ and agrees with $`\Pi_{\mathsf{s}}`$ at all nodes above $v$. The entry $`\Pi_{\mathsf{s}}(v)`$ is the string that maximizes $P_v$, with ties broken by a fixed order. The leaves of the table spell out a message.

Let $`\mathrm{Diff}_i`$ be the event that some $`\mathsf{U}_{\ell}`$ holds and the body differs, at some node of round $i$, from the table of the fork used. If that happens often, then two runs from the same fork often disagree, which gives a collision. This step and the tables come from Theorem 5 of [the tower of Keccak layers](keccak-layer-tower.md). Put

```math
Q_i=\sum_{\ell}Q_{\ell,i},\qquad\Sigma_i=\max_{\ell}\,n_{\ell,i}2^{-g_{\ell,i}},
```

where $\ell$ runs over all identifiers and hidden layers that have a round $i$.

**Lemma 5 (two runs).** Let the finder $`\mathsf{B}_i`$ run the extended experiment. If some $`\mathsf{U}_{\ell}`$ occurs, it runs it once more, with the same history up to the fork used in round $i$ and new randomness after that, and compares the two bodies. Both runs see the same answers to the queries before the fork, including any blocks of those answers that are first read later. The finder always stops within time $2T^{+}$, if we count keeping the history and comparing two bodies in $\theta$ and $t_E$. If it finds a collision of $h$ with probability $a_i$, then

```math
\Pr[\mathrm{Diff}_i]\le\sqrt{Q_i\Sigma_ia_i}.
```

*Proof.* Order the nodes so that parents come first, and fix a fork $\mathsf{s}$ of round $i$ and a node $v$. For $`\omega\ne\Pi_{\mathsf{s}}(v)`$, let $p_v(\omega)$ be the probability, given $V(\mathsf{s})$, that the run is useful, that $v$ is the first node at which its body differs from the table, and that the body has $\omega$ there. Let $`\pi_v=\sum_{\omega}p_v(\omega)`$. A body that contains $v$ contains all the nodes above it, so such a run agrees with the table above $v$, and $p_v(\omega)\le P_v(\omega)$.

Suppose that the first run has this event with the string $\omega$. Given $V(\mathsf{s})$, the second run is independent of the first. It is useful, agrees with the table above $v$, and has a string other than $\omega$ at $v$, with probability

```math
\sum_{\omega'}P_v(\omega')-P_v(\omega)\ \ge\ \sum_{\omega'}P_v(\omega')-P_v(\Pi_{\mathsf{s}}(v))\ \ge\ \pi_v.
```

The two strings then hash to the same slot of the parent's entry in the table, or to the $\mu_i$ in $\mathsf{s}$, so they are a collision.

The events of the first run are disjoint over pairs $(\mathsf{s},v)$. Therefore

```math
a_i\ge\sum_{\mathsf{s},v}\Pr[V(\mathsf{s})]\,\pi_v^2,\qquad\text{while}\qquad\Pr[\mathrm{Diff}_i]=\sum_{\mathsf{s},v}\Pr[V(\mathsf{s})]\,\pi_v.
```

The weights have total $`\sum_{\mathsf{s},v}\Pr[V(\mathsf{s})]\le\sum_{\ell}n_{\ell,i}Q_{\ell,i}2^{-g_{\ell,i}}\le Q_i\Sigma_i`$, and Cauchy–Schwarz gives the bound. ∎

### The tower extracts

**Theorem 2 (straight-line extraction from a tower).** Let every hidden layer be pinned, with list size $`K_{\ell}`$ and errors $`\varepsilon_{\ell,i}`$. Let $\varepsilon$ be the largest of the values $`2^{-g_{\ell,i}}\varepsilon_{\ell,i}`$ and $`K_{\ell}\,\varepsilon_{\mathrm{sv},\ell}`$, over all identifiers, hidden layers and rounds, and let $a_i$ be as in Lemma 5. Then $\mathrm{Ext}$ returns a witness of $`\mathcal{R}_1`$ at every accepted proof, without rewinding, except with probability

```math
\kappa\le\kappa_{\mathrm{top}}(Q)+Q\varepsilon+\frac{2Q^2}{2^{\tau}}+\sqrt{Q\sum_i\Sigma_ia_i}.
```

If the finders have work factor $W$, the last term is at most $\sqrt{2QT^{+}\Sigma/W}$, where $\Sigma=\sum_i\Sigma_i$.

*Proof.* A failure is a clash, a failure at the top, or one of the events $`\mathsf{U}_{\ell}`$. Fix $\ell$. We use the tables to turn a run into a transcript of the layer's oracle proof, and that transcript to win the pinned-word game.

*Tabled prefixes.* The round queries among the ancestors of a fork $\mathsf{s}$ of round $i$ give forks $`\mathsf{s}_1,\ldots,\mathsf{s}_i=\mathsf{s}`$, all of them prefixes of $\mathsf{s}$. Take the statement from the $\mathsf{init}$ ancestor, and each $m_j$ from $`\Pi_{\mathsf{s}_j}`$ or, for a clear round, from the query itself. Take $`\chi_1,\ldots,\chi_{i-1}`$ from the history, and for $i>p$ take the functionals and clear values from the sieve chain among the ancestors. This *tabled prefix* is a function of $\mathsf{s}$, and so is its bad set $`\mathcal{B}_i`$, while $\chi_i$ is uniform given $V(\mathsf{s})$. Call the fork *lucky* if $`\chi_i\in\mathcal{B}_i`$. Some fork of type $(\ell,i)$ is lucky with probability at most $`Q_{\ell,i}2^{-g_{\ell,i}}\varepsilon_{\ell,i}`$.

*The pinned-word game.* Let the round-$`p`$ queries of layer $\ell$ be the pinning queries. At a fork, let $\mathrm{Cand}$ be $\mathrm{List}$ applied to the tabled prefix and $\chi_p$, and elsewhere let it be the empty list. This is a function of the history up to the answer, as the game requires. If $`\mathsf{U}_{\ell}`$ occurs, the extended experiment outputs the tag $`\mathsf{st}_0`$ and the certificate, with the tail taken from the body.

*Conclusion.* Suppose that $`\mathsf{U}_{\ell}`$ holds with no lucky fork and no $`\mathrm{Diff}_i`$. The body in hand, whether stored or new, is a witness for $`x_{\ell+1}`$, so $`\mathrm{Check}_{\ell}`$ accepts it. The tabled transcript agrees with the body at every position read. So it is accepted with the body's last message, and its tail is the tail in the body. By Definition 1, $\Gamma$ is true of a member $D$ of $\mathrm{Cand}$. But $D$ is a witness and the output of $\mathcal{E}$ is not, so the game is won without a clash.

Theorem 1 bounds the probability of that by $`K_{\ell}\bar{Q}_{\ell}\,\varepsilon_{\mathrm{sv},\ell}`$, where $`\bar{Q}_{\ell}`$ is the expected number of fresh sieve queries whose types name $\ell$. All the $`Q_{\ell,i}`$ and $`\bar{Q}_{\ell}`$ count disjoint types, so they sum to at most $Q$, and lucky forks and won games together cost at most $Q\varepsilon$. Lemma 5 and Cauchy–Schwarz over $i$ bound the events $`\mathrm{Diff}_i`$ by the last term. With work factor $W$, each $a_i$ is at most $2T^{+}/W$. ∎

No term is multiplied by the number of blocks, identifiers or layers. Outside $\Sigma$, the number of blocks and the height of the tower enter only through the extractor's time $`N_{\mathrm{max}}t_E`$. The number of payments enters through the layers' parameters, such as the tree sizes in $\Sigma$, and grinding can offset those. Since the bound takes maxima over identifiers, it is no better than that of the weakest one that verifiers accept.

The sum $\Sigma$ can still grow as identifiers and layers are added, since their large trees may fall in different rounds. A single finder in place of the $`\mathsf{B}_i`$ removes this growth. Put $`\Sigma'_{\ell}=\sum_in_{\ell,i}2^{-g_{\ell,i}}`$. After $`\mathsf{U}_{\ell}`$, this finder chooses round $i$ with probability $`p_{\ell,i}=n_{\ell,i}2^{-g_{\ell,i}}/\Sigma'_{\ell}`$ and reruns from the fork used in that round, so it too stops within time $2T^{+}$. By the proof of Lemma 5 it succeeds with probability $`a\ge\sum p_{\ell,i}\Pr[V(\mathsf{s})]\,\pi_v^2`$, where the sum is over all types $(\ell,i)$, their forks $\mathsf{s}$ and their nodes $v$. Over the same terms, $`\sum\Pr[V(\mathsf{s})]/p_{\ell,i}\le\sum_{\ell,i}Q_{\ell,i}\Sigma'_{\ell}`$. So by Cauchy–Schwarz the last term may be replaced by $`\sqrt{Qa\max_{\ell}\Sigma'_{\ell}}`$. If this finder has work factor $W$, then $\Sigma$ may be replaced by $`\max_{\ell}\Sigma'_{\ell}`$, which is never larger.

The finders play every party, honest secrets included, and face no outside challenger. So their second run is free to reset even a signer that keeps state.

The last term is the price of asking only for collision resistance. With $Q$ near $T^{+}$ and $\Sigma$ near 1, it approaches 1 when $T^{+}$ is about $\sqrt{W}$. The birthday attack already limits $W$ to about $2^{\sigma/2}$, so a work factor then guarantees at most about $\sigma/4$ bits. To come close to 128 bits, Section G takes 512-bit digests and assumes $W=2^{255}$.

## E. Which layers are pinned

Theorem 2 asks that every hidden layer be pinned. Two protocols in these notes are, after small changes. The layers of [the tower of Keccak layers](keccak-layer-tower.md) serve for every hidden layer above the first. The first layer of a block is far larger, and we take it from [our flat proof for many blocks](flat-block-seal.md).

### The upper layers

A Keccak layer proves that a vector of bits $\mathsf{w}$ satisfies a *layered relation*: a circuit of XOR and AND gates, with linear equations on its output wires. The prover commits to $\mathsf{w}$ and answers one challenge, which fixes the bits. The verifier then batches all the equations into a single linear claim about the outputs. Round by round, that claim is traded for another, until it is a claim about $\mathsf{w}$ itself and can be checked against the commitment.

This suits a sieve well. The bits are fixed early, so the pin is already there. And the sieve's claims $\Gamma$ are linear, so they can join the batch. We only have to put off the batching until the sieve has run.

Here is what we need to know about the protocol. It comes from Lemmas 1 to 6, 8 and 9 of that page and the proof of its Theorem 1, whose table gives the *listed errors*. The *discrepancy* of a claim is the difference of its two sides, and all fields in this section have characteristic 2.

**Fact 1 (the Keccak layer).** Take a layered relation with witness bits $\mathsf{w}$, output wires $\mathsf{x}(\mathsf{w})$ that include the constant 1, and linear equations on $\mathsf{x}$. The prover commits to a string in round 1, honestly an encoding of $\mathsf{w}$, and sends a response in round 2. The protocol then takes one claim $\langle A,\mathsf{x}\rangle=\mathsf{v}$ over a field $E$ and passes it through *reducing rounds*, each of which replaces the claim. The last of these is round $R-1$, and round $R$ opens columns of the string.

- (i) The prefix $(m_1,\chi_1,m_2)$ determines an outcome. It is *regular* if the string decodes to an array of bits, whose first bits we call $`\mathsf{w}^{*}`$. Otherwise it is *far* or a *pole*, the two ways in which decoding can fail. The challenge of round 2 contains a random vector that catches a pole.
- (ii) There are bad sets $`\mathcal{B}_1`$ and $`\mathcal{B}_R`$, and for a pole also $`\mathcal{B}_2`$ and $`\mathcal{B}_{R-1}`$, whose densities are at most the listed errors, whatever claim enters round $R-1$. An accepted transcript that avoids them is regular, and its last claim is true of the array.
- (iii) For fixed bit vectors, and any coefficients and messages, a reducing round turns a false claim into a true one with at most the listed error. Honest messages keep true claims true. In round $R-1$ the new discrepancy is $\delta+\sum_j(\delta_j^{2^j}+\vartheta_j\delta_j)+\gamma'\delta'$, where $\delta$ is the old one, $\delta_j$ and $\delta'$ are the errors in the message, and $\vartheta_j$ and $\gamma'$ are uniform in that round's field.
- (iv) A uniform vector $\alpha$ over $E$ batches the equations into a claim $`(A_0,\mathsf{v}_0)`$. Its discrepancy at $`\mathsf{w}^{*}`$ is a linear form in $\alpha$, and is the zero form exactly when $`\mathsf{w}^{*}`$ is a witness.
- (v) Given $A$, the challenges and the clear messages, the verifier's decision is an affine system over $`\mathbb{F}_2`$ in $\mathsf{v}$, the other messages and the opened columns.
- (vi) A system of Keccak sponge calls with affine equations is a layered relation. Its witnesses correspond bijectively to the message blocks that satisfy the system, and each bit of a block is a linear form in $\mathsf{x}$. With the constants replaced, the proof also holds for SHAKE256's rate of 1,088 bits and capacity of 512.

Theorem 1 there stops watching once $`\mathsf{w}^{*}`$ is a witness, and leaves the bad sets of the reducing rounds empty. We need more, because a prover that has committed to a real witness may still send false hits or a false tail. The same argument gives it.

**Lemma 6 (any entering claim).** Let $(A,\mathsf{v})$ be any function of the transcript before the first reducing round. Then rounds 1, 2 and $R$ and the reducing rounds have bad sets, each defined by its prefix and of density at most the listed error, such that an accepted transcript that avoids them is regular and has $(A,\mathsf{v})$ true of $`\mathsf{w}^{*}`$.

*Proof.* Keep the sets of (ii). For a regular outcome, evaluate the circuit at $`\mathsf{w}^{*}`$, whether or not it is a witness. The wires and the array then consist of bits fixed before $\chi_2$. If the claim entering a reducing round $i$ is false, let $`\mathcal{B}_i`$ be the challenges that make the new claim true. All other sets are empty.

Part (iii) gives the densities. In particular, in round $R-1$ with $\delta\ne 0$, the new discrepancy is $\delta$ if the message has no errors, and otherwise a non-constant affine form in the challenge.

By (ii), an accepted transcript that avoids all the sets is regular and ends in a true claim. If $(A,\mathsf{v})$ were false, the first reducing round with a true new claim would have $`\chi_i\in\mathcal{B}_i`$. ∎

**The modified layer.** The sieve works on a word over $F$, which we assemble from the circuit's bits. Fix a basis $(\omega_b)$ of $F$ over $`\mathbb{F}_2`$, and put

```math
D(\mathsf{w})_c=\sum_b\omega_b\,\pi_{c,b}(\mathsf{x}).
```

Here the $`\pi_{c,b}`$ are linear forms, fixed by the statement, such that $\mathsf{w}\mapsto D(\mathsf{w})$ maps the witnesses of the layered relation onto those of $\mathcal{R}$.

Round 2 is the pin, $p=2$, and its challenge is only the vector that catches a pole. The sieve runs next, and a new round 3 sends the tail. That completes the claims $`\sum_c\phi_{t,c}D_c=y_t`$ of $\Gamma$. They are over $F$, while the layer's claim is over $E$, so we batch them and carry the result across with a random linear map. The challenge of round 3 consists of $\alpha$, a uniform $\beta_t\in F$ for each claim, and a uniform $`\mathbb{F}_2`$-linear map $\Theta:F\to E$. The reducing rounds then start from

```math
A=A_0+\sum_{c,b}\Theta\Big(\omega_b\sum_t\beta_t\phi_{t,c}\Big)\pi_{c,b},\qquad\mathsf{v}=\mathsf{v}_0+\Theta\Big(\sum_t\beta_ty_t\Big).
```

**Proposition 2 (the upper layers are pinned).** The modified layer is pinned, with $K=1$, with $\varepsilon_3\le 1/|F|+1/|E|$, and with its other errors unchanged. If $h$ is a Keccak sponge, its check is again a system of sponge calls with affine equations. Whenever $`\mathrm{Check}_{\ell}`$ is such a system, the modified layer can prove $`\mathcal{R}_{\ell+1}`$, with the body as $D$.

*Proof.* Let $`\mathrm{List}=\{D(\mathsf{w}^{*})\}`$ if the outcome is regular and $`\mathsf{w}^{*}`$ is a witness, and let it be empty otherwise. Write $`\delta_t=\phi_t(D(\mathsf{w}^{*}))+y_t`$ for the discrepancy of claim $t$. The values $`\pi_{c,b}(\mathsf{x})`$ are bits and $\Theta$ is additive, so the discrepancy of $(A,\mathsf{v})$ at $`\mathsf{w}^{*}`$ is that of $`(A_0,\mathsf{v}_0)`$ plus $\Theta(\sum_t\beta_t\delta_t)$. This gives completeness.

If the outcome is regular and $\Gamma$ is true of no member of $\mathrm{List}$, let $`\mathcal{B}_3`$ be the challenges that make this discrepancy zero. Otherwise let it be empty. If $`\mathsf{w}^{*}`$ is not a witness, the discrepancy is uniform over the choice of $\alpha$, by (iv). If it is a witness, then some $\delta_t\ne 0$. So $\sum_t\beta_t\delta_t$ is uniform in $F$, and $\Theta$ of a nonzero value is uniform in $E$. This bounds $\varepsilon_3$.

Take the other bad sets from Lemma 6. An accepted transcript that avoids all the sets is regular, and its discrepancy is zero. As $`\chi_3\notin\mathcal{B}_3`$, the claims $\Gamma$ must be true of the member of $\mathrm{List}$.

The coefficients $A$ depend only on public data, and $\mathsf{v}$ is affine in the bits of the tail, so (v) still holds. Finally, the bits of a body are bits of message blocks, at places fixed by $`x_{\ell+1}`$, so by (vi) they are linear forms in $\mathsf{x}$. They need not be linear in the committed bits. ∎

So these layers can be stacked, and a tower whose hidden layers are all of this kind meets the hypothesis of Theorem 2.

### The first layer

Such a tower cannot hold a block. A Keccak layer's verifier takes time linear in the witness, and the circuits that verify a block of 7,500 payments commit to about $2^{35}$ bits (Section G). For the first layer we take the *seal* of [one proof for many blocks](flat-block-seal.md), an oracle proof that a verifier $V_0$ accepts a wallet proof for each statement in a list. It suits a sieve for the same reason as a Keccak layer: its first two messages fix the committed bits. And its verifier reads one circuit for each class of wallet proof, however many instances there are.

We recall what we need, in that page's notation. The seal works over $\mathrm{GF}(2^{\kappa})$. It commits to a vector $f$ with entries $f[eU+u]$, where $`e<N`$ is an instance and $`u<U`$, and the entries of instance $e$ pack a bit string $w_e$. So from here on $N$ counts instances, and is not the length of a word. An entry of a list is either $(1,x)$, a *real* entry, or 0.

**Fact 2 (the seal).** Take a format and a parameter string that come from Construction 1 there and whose algorithms have no access to $G$, with levels that meet the conditions of Lemma 5 there, and keep all segments.

- (i) Steps 1 and 7 are a pinned opening (Definition 3 and Lemma 5). The committed string, the pins and their answers define a vector $`f^{*}`$. The open phase runs on any claim $(A,\mathsf{v})$ that depends on what came before it, and an accepted transcript that avoids its bad sets has $`\langle A,f^{*}\rangle=\mathsf{v}`$.
- (ii) The challenge that ends step 1 and those of steps 2 to 5 have bad sets, of the densities listed in Theorem 1, with this property. If they are avoided, the statement check and the checks of these steps pass, and the claim after step 5 is true of the bits $`w^{*}`$ of $`f^{*}`$, then every $`w_e^{*}`$ is consistent for its class and starts with its entry of the list.
- (iii) In a round of step 6, the new discrepancy is $\delta+\varrho\delta'$ for the challenge $\varrho$, and the old claim is true if $\delta=\delta'=0$ (Lemma 3). After the last round the claim is $`(A_{\Phi_0},\mathsf{v})`$, and $`A_{\Phi_0}`$ depends only on the parameters, the classes and the challenges.
- (iv) The wallet proof $\pi(w)$ is a fixed part of $w$, the same for all classes. Let $\mathrm{cl}(x)$ be defined. If $w$ is consistent for that class and starts with $(1,x)$, then $V_0(x,\pi(w))=1$. Every accepted $(x,\pi)$ extends to such a $w$ with $\pi(w)=\pi$. The string $w=0$ is consistent for every class.
- (v) The verifier reads the weights of the opened claim only after all levels have folded them. The seal's shapes are all aligned, and so the entry at $eU+u'k_J+t$ goes into entry $t$ of the folded weights with a coefficient $`\bar{a}_e\bar{b}_{u'}`$ that depends only on the challenges (Lemma 6).

**The word.** Let the sieve's field $F$ be the seal's. Let $V_0$ read proofs as strings of $`\kappa U_{\pi}`$ bits, and insert unread bits in $w$ so that $\pi(w)$ fills the places $`u_0\le u<u_0+U_{\pi}`$. The proof of Construction 1 does not depend on where such bits lie, and the length of $w$ grows by their number. The identifier names the format and the parameter string. The statement $x_1$ consists of the header and the lists, and is rejected unless every class in the header lies in $`\{1,\ldots,n_c\}`$, as step 1 requires, and it passes the conditions on classes and zero entries in the seal's statement check. So each real entry has the class of its instance. A word is an $`N\times U_{\pi}`$ array $D$. It is a witness of $`\mathcal{R}_1`$ if row $e$ is a proof that $V_0$ accepts for each real entry $(1,x)$, and zero for each other entry. For any $f$, let $D(f)$ have the entries $f[eU+u_0+u]$ in the rows of real entries, and zeros elsewhere.

We lay the sieve out *by digits*. Write $e$ and $u$ in mixed radix, so that each $m_i$ is the radix of one digit $a_i$, of $e$ or of $u$, and let $e''$ and $u''$ be the digits left over. At level $i$ the row is $a_i$. The column is the number with the digits $`a_{i+1},\ldots,a_{r-1},e'',u''`$, and the basis of $`F[X]_{<k}`$ is the monomial one. Nothing is padded, and the tail is an array $`\hat{U}_r[e'',u'']`$.

**The modified seal** differs from the seal in four ways.

1. The lists are not sent, and the verifier computes the subtotals of step 2 itself.
2. Round 1 sends the committed string and draws the pins. Round 2 sends their answers and has an empty challenge. It is the pin, $p=2$, and the sieve runs after it. A new round 3 sends the tail, and has the challenge that ends step 1.
3. The last challenge of step 6 also holds a uniform $\beta_t\in F$ for each row $t$ of each hit, and two uniform vectors $\beta'$ and $\beta''$ over $F$, indexed by $e''$ and $u''$. Weigh the claim for row $t$ by $\beta_t$, and that for entry $(e'',u'')$ of the tail by $`\beta'_{e''}\beta''_{u''}`$. Their sum is a claim $\langle B,f\rangle=y$ about $D(f)$. Step 7 opens $`(A_{\Phi_0}+B,\mathsf{v}+y)`$.
4. A level's $n$ positions are divided into $q$ strata of sizes $n^{(1)},\ldots,n^{(q)}$, each a complete subtree of the level's Merkle tree, and one position is drawn uniformly from each.

The rounds of steps 2 to 6 are clear, and so is the first fold of each level.

**Proposition 3 (the first layer is pinned).**

- (a) The modified seal is pinned for $`\mathcal{R}_1`$, with $K=1$. Round 2 has error 0, the last round of step 6 has error $2/|F|$, and the query round of a level has error $((a^{*}-1)/q)^q/\prod_in^{(i)}+1/|F|$, where $a^{*}$ is the $a$ of the seal's Lemma 5. The other errors are the seal's.
- (b) If $h$ is a Keccak sponge, its check is a system of sponge calls with affine equations, with a number of calls that depends only on the identifier.
- (c) With $H$ hits, the claims $\Gamma$ cost the verifier $`O((H+1)(N+U_{\pi}))`$ products in $F$, and one for each entry of the tail, beyond the seal's own work.

*Proof.* (a) The positions read depend only on the challenges. For completeness, let $D$ be a witness of which $\Gamma$ is true. By (iv), extend the row of each real entry to a consistent $w_e$, and put $w_e=0$ elsewhere. Then $D(f)=D$, so $\langle B,f\rangle=y$, and the seal is complete.

By (i), $`f^{*}`$ is a function of $(m_1,\chi_1,m_2)$. Let $`\mathrm{List}=\{D(f^{*})\}`$ if every $`w_e^{*}`$ is consistent and starts with its entry, and let it be empty otherwise. By (iv), its member is a witness.

Keep the bad sets of (i) and (ii). The first set of (ii) goes to round 3, and is defined by $x_1$ and $`w^{*}`$. Strata change only the probability that all $q$ positions fall in a set of at most $a^{*}-1$, which is at most the stated term by the inequality of arithmetic and geometric means. The term $1/|F|$ is that of the seal's Lemma 5, for the random sum of the opened claims. In step 6, a challenge of a round before the last is bad if it turns a false claim true, which has probability at most $1/|F|$ by (iii). In the last round, let $\delta_t$ and $`\Delta_{e'',u''}`$ be the discrepancies at $`D(f^{*})`$ of the claims for the hits and for the tail. They are fixed by the prefix, since the tail was sent in round 3. The claim that enters step 7 has the discrepancy

```math
\delta+\varrho\delta'+\sum_t\beta_t\delta_t+\sum_{e'',u''}\beta'_{e''}\beta''_{u''}\Delta_{e'',u''}.
```

This is a polynomial of degree at most 2 in the challenge, whose monomials are distinct. If it is not the zero polynomial, let the bad set be its zeros, which have density at most $2/|F|$ by the Schwartz–Zippel lemma. Otherwise let it be empty.

Take an accepted transcript that avoids all the sets. By (i) the discrepancy above is zero, so the polynomial is zero. Hence $\Gamma$ is true of $`D(f^{*})`$, and the claim before the last round is true. Going back through step 6, the claim after step 5 is true, and by (ii) $\mathrm{List}$ has the member $`D(f^{*})`$.

(b) The checks of steps 3 and 5 and the value $\mathsf{v}$ read only the statement, clear messages and challenges. The value $y$ is affine over $F$ in the tail. In the opening, the verifier's values are sums of entries of messages and opened columns, with coefficients that depend only on the challenges, and its one test is that the last vector has the right inner product with the folded weights. So the decision is affine over $F$, and hence over $`\mathbb{F}_2`$, in the hidden strings. Since each stratum is a complete subtree, the number of nodes on the $q$ paths does not depend on the positions.

(c) Take a hit of level $i$ at the point $\xi$. Entry $D[e,u]$ reaches row $a_i$ of that column with the coefficient $`\xi^{c}\prod_{j<i}\rho_{j,a_j}`$, where $\rho_j$ is the fold of level $j$ and $c$ is the column. Since $c$ is a sum of digits times fixed weights, $\xi^c$ is a product with one factor per digit. The weight $\beta_t$ of the row is a function of $a_i$. So the hit adds to $B[eU+u_0+u]$ a product $\psi(e)\psi'(u)$, where $\psi$ vanishes off the real entries and $\psi'$ outside $`[0,U_{\pi})`$. The tail adds one more, from $`\beta'_{e''}\beta''_{u''}\prod_j\rho_{j,a_j}`$. By (v), such a product adds $`(\sum_e\bar{a}_e\psi(e))\sum_{u'}\bar{b}_{u'}\psi'(u'k_J+t-u_0)`$ to entry $t$ of the folded weights. The tables of $\psi$ and $\psi'$ and these sums take $`O(N+U_{\pi})`$ products. The weights of the tail in $y$ take one product each. ∎

Construction 1 of the seal applies to every efficient verifier with proofs of bounded length, in a format that is large enough. So if $h$ is a Keccak sponge, a tower of the modified seal under the layers of Proposition 2 meets the hypothesis of Theorem 2 for any such verifier that does not query $G$. The relation $`\mathcal{R}_1`$ covers the whole of $V_0$, including the claims about the wallet circuit's constraint matrices. [Our recursive verifiers](../short-proofs/blake3-leaf-proof.md) defer those claims with challenges computed in the circuit, while the seal settles them with challenges from $G$. The figures for a block in Section G, bits of security included, rest on an assumption: that the small circuit which we built for $V_0$ is exact, with admissible sets and the lengths that we report (Assumption 1). Proposition 3 applies to that circuit only through it.

## F. The ledger

Because the extractor never rewinds, it can sit between an attacker and a ledger, and replace each block proof by the wallet proofs behind it as the block arrives. We make this precise with two games.

In both, an efficient challenger plays the ledger, the honest wallets and the validators, and ends by outputting a bit, such as whether value was created. It may hold secrets and evaluate any fixed function, including the wallet proofs' hash $H_0$, but it never queries $G$. It hands every honest wallet proof to the attacker, which therefore runs the honest block provers too. All parties may query a further random oracle $\Omega$, for proof of work, which no relation evaluates.

The attacker makes at most $`N_{\mathrm{max}}`$ submissions. Each consists of a list $x$ of statements with its $\mathsf{id}$, an opaque string, and some evidence. The challenger receives $\mathsf{id}$, $x$, the string and one bit, and the games differ only in that bit. Let $`(x;D)\in\mathcal{R}_1`$ if $D$ lists one wallet proof per statement, each accepted under $H_0$ by a verifier that depends only on $\mathsf{id}$ and that statement.

- In the *real game*, the evidence is a tower for $`\mathcal{R}_1`$, and the bit is its verifier's decision.
- In the *unaggregated game*, the bit says whether the evidence is itself such a $D$.

The opaque string stands for the block proof's bytes wherever the rest of the ledger meets them. So headers, proof of work and the names of blocks may hash those bytes, but must not interpret them.

**Corollary 1 (removing the block proofs).** Let every hidden layer be pinned. For every attacker in the real game there is one in the unaggregated game that takes time at most $T^{+}$, does not rewind, and makes the same queries to $\Omega$, such that the probabilities of output 1 differ by at most $\kappa$.

*Proof.* The new attacker runs the old one, samples $G$ lazily and relays everything. It verifies each submitted tower, and passes on the output of $\mathrm{Ext}$, or a non-witness if the tower is rejected. All the bits agree until an extraction fails. Apply Theorem 2 to the attacker, the challenger and the verifier together, with the fresh answers of $\Omega$ as randomness in the history. The finders sample those answers themselves, and $T$ includes that cost. ∎

This covers supply integrity, double spending, theft and distinguishing games alike, as far as the unaggregated ledger is secure at time $T^{+}$. An honest-majority bound carries over if it counts queries to $\Omega$ and ignores the delay $t_E$, but not if it counts time. An attacker with more work than the whole chain can replace it, so beyond that point we can guarantee only that each chain is valid on its own.

The tower reveals nothing that the wallet proofs do not. The block prover computes it from them, efficiently and with no other secret, and both games hand them to the attacker. The choice of $\mathsf{id}$ can single out only the block prover. But the hits put linear combinations of the wallet proofs' bytes on chain, so those proofs must stay zero-knowledge for good. [Our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), as built, hides its witness computationally.

### From wallet proofs to spends

Corollary 1 leaves us with a ledger that checks Fiat–Shamir proofs under the concrete hash $H_0$. There are two ways to get the spends behind them.

**Idealize a second hash.** Once the towers are gone, we can model $H_0$ as a random oracle and extract again, by Theorem 2 of [aggregation with challenges outside the circuit](native-challenge-aggregation.md). This needs non-recursive wallet proofs with round-by-round knowledge soundness and special honest-verifier zero knowledge. Neither their relation nor the challenger may evaluate $H_0$. Our BLAKE3 wallet proof does not qualify, because its statement uses the same compression function as the proof.

This step is heuristic, since layer 1 computed $H_0$ in a circuit. Nor can the two steps share one model. With $H_0$ an oracle throughout, the tower would be a succinct argument about oracle computations, which [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out for general relations. What we gain is that only two hashes are ever idealized, $G$ and $H_0$, however tall the tower. Ordinary recursion, analyzed in the same way, needs a different idealized hash for the wallet proofs and for every level above them. A flat proof also needs only two, so our gain over it is in bytes alone.

**Keep the wallets' challenges on chain.** The same page has a scheme in which each payment leaves a *stub* on chain, one digest per round, so that validators can derive its challenges from $G$. Its block proof shows only that the openings behind those digests are good. That relation is free of $G$, so a tower can prove it. Proposition 3 supplies its first layer, with that page's Check as $V_0$ and, as each statement, a whole *record* of that page, which holds the wallet's statement, its stub and the challenges.

**Corollary 2 (spends in one model).** Take Theorem 1(a) of [aggregation with challenges outside the circuit](native-challenge-aggregation.md), and let a tower with pinned hidden layers prove the relation of its block proof. The theorem then holds with the block proof's two error terms replaced by $\kappa$, with $T$ replaced by $T^{+}$, and with the block proof's extraction time replaced by that of a lookup.

*Proof.* That theorem uses two things about the block proof. A post-processing of each run returns, for each wallet proof, either checked openings or nothing. And on the first run, all accepted block proofs are extracted except with the block proof's error. So make $\mathrm{Ext}$ part of the run, let the run continue without extraction if $\mathrm{Ext}$ stops, and read the openings from its store. The relation does not depend on $G$, and the wallet proofs' queries have types of their own. ∎

This is the only result on this page that reaches the spends in a single model. The theorem that it starts from already does so with a block proof that is published whole, so here too the tower can gain only bytes. A stub of ten 512-bit digests, with their nonces and a 16-byte salt, takes about 670 bytes, so 7,500 of them take 5.0 MB and dwarf any of the block proofs of Section G. With that page's shorter digests, which need only resist multicollisions, a stub still takes 368 bytes.

The corollary inherits that theorem's limits. The spends are extracted after the run by rewinding, which excludes signers with state or a budget. The step from spends to supply integrity or spend authority needs the ledger's own accounting, the algorithm $B_3$ of Corollary 6 there. Rewinding also costs the ledger's own hashes about half their bits of collision resistance. Section J there evaluates the theorem for several widths of hash, with generic hash strengths and estimated decoding times.

## G. Parameters and costs

We size a tower for 7,500 payments per block, i.e. 100 payments per second at one block every 75 s. Every payment comes with [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), which in its main shape takes at most 91,376 bytes and 1,466 hash calls to verify. So the tower is that of Corollary 1. We do not size the tower of Corollary 2, whose $V_0$ is [a different check](native-challenge-aggregation.md), with 1,760 hash calls in its prototype and the equivalent of 2,839 with 512-bit nodes. The sieve figures come from Theorem 1. For the layers we use models of their sizes, evaluated on the circuit that [the seal](flat-block-seal.md) sets up for this verifier.

**Assumption 1 (the circuit).** The seal's gate form of depth 4 for the 1,466-call verifier is exact, and has admissible sets and the lengths below. This is part of Assumption 1 there.

That circuit has [5.33 Mbit](../../code/recursion/flat-block-seal/gate_form.out), with $j=4$, $\nu_l=22$, $n_y=1$ and $n_z=53$. It reads the proof in *long form*, as the inputs of the verifier's hash calls, which take 110,832 bytes. We let $V_0$ be the verifier of long forms, each of which gives a proof of the usual form and can be computed from one. A long form fills 6,927 field elements, and we take $`U_{\pi}=6{,}928`$ and $U=43{,}008$.

The tower has $\Lambda=4$ layers. Layer 1 is the modified seal of Proposition 3, layers 2 and 3 are those of Proposition 2, and layer 4 is the last layer of [the tower of Keccak layers](keccak-layer-tower.md), with 256-bit trees under $G$. Hidden trees are binary, with 512-bit digests and one SHAKE256 call per node, and tags have $\tau=384$ bits.

A prover that works harder can use longer codes and grind more, and so publish less. We consider two *budgets*. Budget S gives layer 1 the seal's middle budget of 1,030 core-seconds, and layers 2 to 4 $2^{32}$ hashes. Budget M gives them its high budget of 8,250 core-seconds and $2^{38}$ hashes.

### The first layer

[A script](../../code/recursion/sieve-cascade-extraction/first_layer.py) searches the aligned shapes with $N=7{,}680$ instances for the fewest hash calls in the check, and verifies the conditions and errors of the seal's Lemma 5 in exact rationals. It prices work as the seal's cost model does, in units of 30 ns, and charges two units for a Keccak permutation, which [takes 53 ns in a batch of eight](../../code/recursion/sieve-cascade-extraction/keccak_rate.out). Here is the shape at S, which ends in a vector of 168 elements.

| Level | Rows $r$ | Row length $k$ | $\log_2n$ | Positions $q$ | Grinding of the root, folds and query | Calls in the check |
|-|-|-|-|-|-|-|
| 0 | 64 | 5,160,960 | 27.4 | 40 | 29, 20, 26.9 | 1,252 |
| 1 | 30 | 172,032 | 26.4 | 23 | 29, 20, 25.7 | 624 |
| 2 | 32 | 5,376 | 25.2 | 16 | 29, 20, 26.7 | 425 |
| 3 | 32 | 168 | 24.5 | 12 | 29, 20, 25.6 | 318 |

The fields are those of the seal's profile P1, with 128 bits for $F$ and 192 for $F_0$. The sumcheck rounds of steps 4 and 5 and the last round of step 6 err with probability $2/|F|$, so each is ground by one bit. The layer has 250 rounds. Of these, 27 send a digest, and the others send 8.0 kB in the clear. With the last vector and the tail of its sieve, the check makes 4,168 calls, on a body of 406 kB. At 12,800 bits per call, layer 2 has a witness of $2^{25.7}$ bits. At M the roots are ground by 33 bits, and the check makes 3,546 calls on 359 kB.

### The sieves

At each level we choose $m$, $u$ and $w$. We put $c=6$, $g=\lceil\log_2 u\rceil+2$ and $t_0=k+64$, or $k+128$ for the two upper sieves at S. Then $n=\lceil t_02^{(128-w)/u}\rceil$ makes $`\varepsilon_{\mathrm{hit}}\le 2^{-128}`$. The points $t_a$ double $t-k$ until $t$ reaches $n/4$, and then multiply $t$ by 1.1, in at most 35 steps. We set both terms of Lemma 2 to $2^{-137}$, so that $`\varepsilon_{\mathrm{many}}<2^{-130}`$. Finally the field must be large enough for $`\varepsilon_{\mathrm{dec}}\le 2^{-128}`$. The upper sieves take 108 to 114 bits. The first has 128 because it shares the seal's field. At S that leaves it 16 bits to spare, so 112 would do.

Here is the first sieve at budget S, as [a script](../../code/recursion/sieve-cascade-extraction/sieve.py) computes it. Its word has $7{,}680\cdot 6{,}928$ elements, or 851 MB. It has $m=4$ and $w=28$, and takes four of its six digits from the instance and two from the place in the proof. Its 105 hits leave a tail of $30\cdot 433$ elements, or 208 kB.

| Level | 0 | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|-|
| Columns $k$ | 13,301,760 | 3,325,440 | 831,360 | 207,840 | 51,960 | 12,990 |
| $\log_2 n$ | 27.0 | 26.2 | 25.5 | 24.8 | 24.0 | 23.7 |
| Hits $u$ | 30 | 22 | 17 | 14 | 12 | 10 |
| $`\log_2\varepsilon_{\mathrm{dec}}`$ | −144.6 | −145.3 | −145.7 | −146.9 | −146.8 | −146.8 |

As the word shrinks, the prover can afford a code of lower rate, from about a tenth down to about a thousandth. Each hit is then worth 10 bits in place of 3.3, and the chains get shorter. At budget M this sieve has $w=32$, and needs only 73 hits.

A sieve grows slowly with its word. For about the same work at S, it takes 1.9 kB for 100 payments, 3.7 kB for 910 and 7.1 kB for 7,500. The upper sieves have small words: sieve 2 starts from the body of layer 1, and sieve 3 from at most 136 bytes for each of the 1,002 calls that check layer 2 at S, or 136 kB. They use $w=24$ at S and $w=30$ at M. Their fields are small, and so are [those of layers 2 and 3](../../code/recursion/sieve-cascade-extraction/tower_errors.out), which have 115 and 110 bits at S and 104 and 108 at M. So round 3 of Proposition 2 needs up to 19 bits of grinding at S, and 25 at M, to bring its error down to $2^{-128}$.

### The block proof

The table [adds up the bytes](../../code/recursion/sieve-cascade-extraction/bits.py).

| | S | M |
|-|-|-|
| Layer 1 | 9,775 | 9,848 |
| Sieve 1 | 7,089 | 4,958 |
| Sieve 2 | 1,186 | 756 |
| Sieve 3 | 1,310 | 899 |
| Layers 2 to 4 | 19,836 | 17,625 |
| Allowance | 350 | 350 |
| Total, kB | 39.5 | 34.4 |

The row for layers 2 to 4 comes from [a parameter search](../../code/recursion/sieve-cascade-extraction/tower.py), which charges for hashing the tails and for the nonces of round 3, and [a second script](../../code/recursion/sieve-cascade-extraction/tower_errors.py) checks that the first and last rounds err with probability at most $2^{-128}$ after grinding. The allowance is for checks that the search omits. On three heuristic towers whose [prototypes](keccak-layer-tower.md) take 14.1, 14.5 and 15.1 kB, the search gives 15.1, 15.2 and 15.6 kB.

### What the bound guarantees

To keep the square root in Theorem 2 small, grinding has to make up for the size of the trees. The four trees of layer 1 have $2^{29.3}$ nodes at S and $2^{32.5}$ at M, and all the rounds of that layer add 1.23 and 0.72 to $\Sigma$. Layers 2 and 3 have one tree each, of at most $2^{22.8}$ and $2^{27.6}$ nodes, and we grind their roots by 27 bits at S and 33 at M. Any other round that sends a digest would add 1 to $\Sigma$, so we grind those by at least 10 bits, and allow for forty of them in layers 2 and 3. Then $\Sigma$ is at most 1.4 at S and 0.8 at M, for one identifier.

The next table gives the *bits* that Theorem 2 guarantees in the random-oracle model: the $\log_2 T$ at which its bound reaches 1/2, rounded down. [We compute them](../../code/recursion/sieve-cascade-extraction/bits.py) with $Q=T$, $T^{+}=3T$, $\varepsilon=2^{-128}$, $`\kappa_{\mathrm{top}}=Q2^{-128}+1.5Q^2/2^{256}`$ and these values of $\Sigma$.

| Digest bits | Assumed bound on a finder's success in time $t$ | Bits at S | At M |
|-|-|-|-|
| 512 | $t/2^{255}$ | 124 | 124 |
| 384 | $t^2/2^{384}$ | 124 | 124 |
| 384 | $t/2^{191}$ | 92 | 93 |
| 256 | $t^2/2^{256}$ | 82 | 83 |
| 256 | $t/2^{127}$ | 60 | 61 |

The first row is our choice. The quadratic rows assume the birthday bound itself, which is stronger than a work factor and can be applied because our finders always stop within a fixed time. With it, 384-bit digests do as well as 512-bit ones, and save 1 kB. With a work factor, a guarantee of 256 bits would take digests of over 1,000 bits.

For a ledger we must add the attacker's advantage in the unaggregated game. If we assume that to be at most $T^{+}/2^{128}$, the first row becomes 123 bits at both budgets.

Taking $T^{+}=3T$ counts a lookup in the log as one step, however large the log. With $T^{+}=128T$, each entry of the table falls by at most 4 bits. The table also leaves out the extractor's time per proof, $t_E$. The top layer's extractor takes about $\eta ren$ field operations in the notation of Theorem 2 of [the tower of Keccak layers](keccak-layer-tower.md), which is $2^{39.4}$ at S and $2^{43.1}$ at M. We charge each encoding or decoding in a sieve $n(\log_2n)^2$ operations, and 4 ms for testing each wallet proof. Then $t_E$ is $2^{40.8}$ and $2^{43.9}$. For up to $2^{32}$ proofs that matters only in the last row. It falls to 58 and 56 bits after $2^{24}$ proofs, or forty years of blocks, and to 50 and 48 after $2^{32}$.

### Against the alternatives

The heuristic tower has the same first layer and the same budgets, with 256-bit digests, five children per node and no sieves. The flat proof is the seal published whole, with its trees under $G$ and [its parameters chosen for size](../../code/recursion/flat-block-seal/least_blocks.out). It has only layer 1's budget, which favors the towers a little.

| Block proof, kB | S | M |
|-|-|-|
| Heuristic tower | 24 | 23 |
| Tower with sieves | 40 | 34 |
| Flat proof | 130 | 100 |

So at budget S the theorem costs 15 kB over a heuristic tower. The three sieves take 9.6 of them, and the rest comes from the wider digests and the tails. On the other side, a flat proof is about three times as long.

A whole block gains much less. The tower adds nothing to a payment, but at the 342 bytes of a body in [the registry design](../systems/registry-specification.md), the 7,500 already take 2.6 MB. The 90 kB that we save on a flat proof at S are 3.5% of that.

The flat proof also needs no assumption on $h$, and [its bound](flat-block-seal.md) gives 126 bits. The sizes in the table are for one block, but consecutive blocks that can wait may share a proof. With the same budget per block, 20 blocks at S [share a flat proof of 152 kB](../../code/recursion/flat-block-seal/least_blocks.out), and 15 blocks at M one of 115 kB, or under 8 kB a block. A tower could be shared in the same way.

### Time

**Verifying.** At S the sieves cost the verifier 324 queries, and the claims of sieve 1 about 1.5 million products in $F$. The time goes into two things. One is the seal's pass through the circuit of each class of wallet proof, which [takes about 0.5 s](../../code/recursion/flat-block-seal/timings.out). The other is the Keccak layers, whose verifiers are linear in their 68 Mbit of witness. The [prototypes of towers over large witnesses](keccak-layer-tower.md) take 19 to 22 ns per bit, which makes 1.3 to 1.5 s. So we estimate about 2 s with one class, and 0.5 s more for each further class.

A flat proof has no Keccak layers. On links faster than 0.5 to 0.6 Mbit per second, its extra 90 kB are quicker to fetch than those layers are to check. The tower saves storage rather than time. Rejecting an invalid proof costs a full run too, so the block's header must bind the proof's bytes.

**Proving.** [We estimate](../../code/recursion/sieve-cascade-extraction/bits.py) about 1,300 core-seconds per block at S, against a block interval of 75 s, and 19,000 at M. The layers and the eleven sieve levels must run in sequence, though each can use many cores.

At S, layer 1 takes 1,030 core-seconds at the seal's model speed, which is close to an ideal count of operations, and the hashing in layers 2 to 4 takes 130. The three sieves encode 22 GB and make about $2^{31}$ queries, and their search reads at random from an encoded word, which at the first level has $2^{27}$ columns of 64 bytes, or 9 GB. At the seal's price for encoding and two units, or 60 ns, per query, that is 175 core-seconds.

The estimate leaves out some work. The price per query is for hashing in batches. It charges nothing for filing the columns in bins, or for the random reads, which [about one query in eight](../../code/recursion/sieve-cascade-extraction/sieve.out) makes in the first sieve at S. The demo of Section I, which hashes one query at a time and keeps a log, [spends](../../code/recursion/sieve-cascade-extraction/cascade_times.out) 0.5 to 0.6 µs per query outside encoding in its honest runs. Nor do we charge for the arithmetic of the reducing rounds in layers 2 to 4. For scale, [prototype towers](keccak-layer-tower.md) over witnesses of $2^{25}$ and $2^{26.5}$ bits take 43 to 98 core-seconds in all, hashing included.

## H. Limits, open questions and related work

**One party proves the whole block.** It must gather all the wallet proofs and finish the tower before mining can start. Any change to the list of payments redoes layer 1 and everything above it, so we cannot merge two towers or cut a payment out of one. Nor can we verify a tower inside another proof, since its verifier queries $G$. Could the first layer be spread among strangers? [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) give a barrier to distributing straight-line extractable proofs, but theirs concerns secret witnesses, and ours is public.

**A real hash must stand in for $G$.** That step is heuristic, as in any Fiat–Shamir proof. [Bartusek et al.](https://eprint.iacr.org/2019/997) show, under strong assumptions, that it can fail for a proof whose trees use a contrived collision-resistant hash. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) make it fail with a circuit that computes the challenge hash. So we would build $G$ from a primitive that no circuit contains, which in Section G rules out Keccak and the wallet proofs' BLAKE3.

**Is there a sieve for quantum attackers?** Our extractor needs the order of the queries, by Proposition 1(b), and we do not know how to read an order from queries made in superposition. A quantum prover might also compute its chain coherently and leave few columns behind. These would be obstacles to the proof rather than forgeries. Still, [Ambainis, Rosmanis and Unruh](https://eprint.iacr.org/2014/296) show that, relative to an oracle, neither Fischlin's extraction nor the classical binding of commitments carries over to quantum attackers. A first step would be a sieve whose extractor ignores order. Flat proofs are better placed: [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove them secure with a quantum random oracle, and [ours](flat-block-seal.md) extracts the wallet proofs from a quantum attacker, given correct circuits.

**Are the upper sieves needed?** We could keep only sieve 1, let it run until its tail is short enough to publish, and extract the layers above it by nested rewinding. Would such a tower be shorter for the same guarantee? What it would give up is an extractor that never rewinds, and an error that does not grow with the tower's height.

**Could a sieve be shorter?** Proposition 1(d) bounds the chains only level by level, and only for our extractor.

**Related work.** Straight-line extraction has a rich literature. [Kondi and shelat](https://eprint.iacr.org/2022/393) make Fischlin's proofs of work cheaper by asking for collisions rather than preimages, [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) extend them to protocols with many rounds, and [Badertscher et al.](https://eprint.iacr.org/2024/1549) build succinct, universally composable proofs from an oracle that is never programmed. [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) extract by correcting erasures rather than errors, which is akin to our sifting. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when circuits may call the oracle and its arguments have straight-line extractors.

[The Linea prover](https://eprint.iacr.org/2022/1633) leaves challenges out of the circuit while it recurses on itself, as does [Chen](https://eprint.iacr.org/2025/1905). In [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072), the first GKR challenge is derived outside the circuit, from a short commitment to its inputs.

Lemma 5 is a forking argument. [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) use rewinding to analyze succinct arguments built on vector commitments, [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) carry such an analysis through Fiat–Shamir, and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) study what rewinding must cost. [Rotem and Segev](https://eprint.iacr.org/2021/971) improve on the forking lemma's square root with an assumption much like the quadratic ones of Section G.

## I. Lean and code

**Lean.** [The Lean proofs](../../lean/recursion/sieve-cascade-extraction/) check several counting steps and inequalities, while the oracle games and probability arguments that join them are proved only here. Lemma 3 is `fingerprint`. For Theorem 1, `cells_count` and `thin_bound` give the union bound for Thin, with one alphabet for all cells and without the zero bits, and `decode_step` is the decoding step for one row. In Lemma 4, `spot_bound` is the step from one root to all. The two inequalities of Lemma 5 are `fork_first` and `fork_sum`.

**The demo.** [A program](../../code/recursion/sieve-cascade-extraction/) implements the prover, verifier and extractor of a sieve on its own, without any layer around it. It is a variant of Section B: it works over a quadratic extension of a 64-bit prime field, publishes its tail, and has $c=7$, 256-bit tags, no level or identifier in its types, and a decoder that uses at most $k+128$ positions. Its $G$ is one Keccak permutation per query.

With $m=4$, $n=2^{20}$ and $w=20$, it takes a word of 4 MiB through seven levels and 99 hits to a certificate of 6,863 bytes. On one core an honest run [takes](../../code/recursion/sieve-cascade-extraction/cascade_times.out) 16 to 18 s to prove, 0.1 ms to verify and 17 to 18 s to extract.

Extraction still succeeds when the prover logs $n$ junk elements at each level before the fold is drawn, and $n$ more after, which is over 14 million in all. As Proposition 1 predicts, late junk defeats an extractor that ignores order, and second encodings defeat one that allows them. A prover that uses columns outside the code gets a valid certificate with false claims, which an outer protocol would have to catch.

At toy sizes we can also watch the rare events. A prover with few columns finds chains at about the rate of the formula for $`\varepsilon_{\mathrm{hit}}`$. Junk in groups of $n-k$ elements never defeats the extractor, while groups of $n-k+1$ do so in 16% of runs, against 19% by the heuristic count of Section C.
