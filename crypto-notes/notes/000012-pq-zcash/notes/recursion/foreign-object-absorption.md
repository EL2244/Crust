# Lower bounds on the hash calls needed to check an object against its digest

A [recursive proof](../../07-recursion.md) often has to take in a large object, such as a set or a polynomial, that an earlier proof named by a short digest. The digest may come from a *stranger*, someone who shares no secret or session with the prover. In Ragu, the proof system of [Tachyon](../../01-tachyon.md), the digest is a point on a curve, and a step opens or folds it with scalar multiplications. With hashes, the digest is the root of a Merkle tree or of some other graph of hashes, and the step recomputes part of that graph in its circuit. Each compression that it recomputes is a *hash call*, and has to be proved.

We study the simplest form of this task. The prover supplies the whole object, and the step must check that it is the one behind the digest, which is more than checking one member. How few calls can be enough?

Take a set of 8,192 field elements of 255 bits, at 128-bit security. Rehashing it takes 4,096 calls. Opening 32 random paths in a binary Merkle tree over its Reed–Solomon encoding takes 415, provided that the digest is *honest*, meaning known to have been computed correctly. One might hope that a cleverer graph would bring this down to a handful.

We show that if each hash takes in at most two other hashes and 512 bits of data, then every verifier needs at least 127 calls, in any graph small enough to compute. The bound rises to 156 if the graph has $2^{17}$ nodes, like that tree, and the verifier has *fixed wiring*: it starts at the root, and each later call goes to a child of the node of a fixed earlier call, as along Merkle paths. These figures are for a protocol with no proof of work, whose Fiat–Shamir challenge can be retried for one query (Lemma 2(b)). All our bounds are in the classical random-oracle model, with an independent oracle at each node, for security against attackers who have unlimited computation and pay only for queries.

## The idea

### A verifier that stays among a few nodes can be fooled

Let the object be a line, that is, a polynomial of degree at most 1, and hash its values at four points into a Merkle tree. The verifier is handed a line, opens one random path, and compares the leaf with that line. An attacker bets on the first path, and claims another line through the same first point. If that path is drawn, the attacker supplies the old hashes of its two siblings. They are the wrong hashes for the new line, but the verifier could find that out only by recomputing one of them.

To turn this into an argument about every verifier, imagine a second hash function, which sends the new inputs of those two siblings to their old outputs. Under that function, the old root is the true root of the new line, and the attacker is an honest prover. The two functions differ only at the siblings. So a verifier that makes no call there sees an honest run, whatever else it checks. We call this *planting* (Lemma 1). It follows the pattern of [Barak and Mahmoody's](https://eprint.iacr.org/2008/033) lower bound for signatures.

With a larger object, the attacker can bet on much more than one path. If the object has $k$ bits and each node absorbs $b$ of them, then a little under $k/b$ nodes still leave room for a second object that agrees with the first on all of them. For our set and $b=512$, this *budget* is $K=3{,}894$ nodes. Security has become a guessing game: the attacker picks $K$ nodes, and wins if the verifier stays among them.

How hard can the verifier make this game? Suppose that each node has at most $a$ children, a number that we call the *fan-in*. A step from a node to one of its children then gives the attacker at most $\log_2 a$ more bits to guess. So $\lambda$ bits of security should take about $\lambda/\log_2 a$ calls. Theorem 3 makes this count rigorous, for calls in any order and pattern.

### Long paths must meet again

In a graph of realistic size, the attacker does better than guessing step by step. Follow a path for 23 steps through a binary graph of $2^{17}$ nodes. There may be $2^{23}$ routes, but they can end in only $2^{17}$ places, which makes 64 routes to each on average. The attacker guesses just the end, which we call a *core*, and keeps 24 random samples of the routes that lead there. Whatever the verifier's distribution, this catches the whole stretch at least as often as a guess of

```math
\log_2\left(2^{17}+2^{23}/24\right)\approx 18.9\text{ bits},
```

which is 0.82 bits per call. At that rate, 128 bits take 156 calls, and 24 samples for each of 156 calls just fit in the budget. Theorem 1 extends this from one path to any fixed wiring.

The more samples the attacker can afford, the longer a stretch it covers with one guess. With nearly as many samples as the graph has nodes, a guess of 17 bits would cover about 34 steps. This suggests that the simple count is off by a factor of 2, and asymptotically it is. For long objects, graphs of nearly linear size and verifiers that work down from the root, $(2+o(1))\lambda/\log_2 a$ calls are necessary, and for an honest digest a walk on an expander achieves that. Section F has the exact conditions.

## What the bounds come to

The table is for the same set, at 128-bit security with 256-bit hashes. If retrying a challenge costs $2^{20}$ queries instead of one, the bounds of Theorem 1 become 134, 85 and 68. Section G has other fan-ins and the scripts.

| Fan-in $a$; data bits per node $b$ | 2; 512 | 3; 768 | 4; 1,024 |
| --- | --- | --- | --- |
| Nodes $N$ | $2^{17}$ | 88,573 | 87,381 |
| Calls needed by any verifier (Theorem 3) | 127 | 81 | 65 |
| Needed with fixed wiring (Theorem 1) | 156 | 100 | 79 |
| Needed with *typed* fixed wiring, in which data displaces a child (Theorem 2) | 200 | 118 | 89 |
| Needed in a complete tree, with a fixed limit on the calls at each depth (Lemma 3(c)) | 367 | 213 | 155 |
| Achieved by that tree, for an honest digest (Proposition 3) | 415 | 243 | 177 |

A verifier that hashes the top of a tree whole and lets a multiplexer pick where each path starts, or that calls random nodes without their parents, does not have fixed wiring. For it we rely on Theorem 3 and the bounds for trees.

The last two rows show that opening random paths is close to the best use of these trees. The general bounds leave room for another graph to do two or three times better. Whether one does is open.

An *unchecked root*, which a stranger may have computed wrongly, costs more in our constructions. [Loading a stored vector](../short-proofs/stored-polynomial-oracle.md) of 8,192 elements takes 465 calls, against 406 if the root is checked outside the circuit. These figures are for error $2^{-135}$ and include transcript hashing. Their graph is not the binary tree of the first column, because its leaves and its top levels are hashed by chained calls, which take a previous output beside their 512 bits (Section G). The larger job of verifying a whole child proof takes about 1,470 calls in [our binary-field proof system](../zero-knowledge/hiding-binary-iop.md). From that system's timings, we estimate that a hundred calls take 4 to 14 ms to prove.

Section E extends the bounds to openings of a polynomial at a fresh point, and to linear folds if each object has its own oracles. They are bounds per graph, so several polynomials hashed into one graph incur them only once. And bounded fan-in is a hypothesis, which does not follow from the width of a hash's input. Section D points to non-explicit schemes that need fewer calls by giving it up.

## A. The model and the game

Logarithms are to base 2 unless written $\ln$, and $`(n)_j=n(n-1)\cdots(n-j+1)`$. Symbols introduced inside a statement or proof are local to it.

### Hash graphs

A *hash graph* is a finite acyclic directed graph with $N$ nodes, a root $r$, and a list of *children* for each node. Each node $v$ has its own uniformly random function $H_v$ between finite sets. A further random function $G$, independent of these, models transcript hashing, challenges and the hashing of every other object.

The *object* $S$ is uniform on a set of $2^k$ elements, where $k$ need not be an integer. The *producer*, who hashes it, has randomness $\omega$, uniform on a finite set, and we write $W=(S,\omega)$. Working up from the sinks, the producer computes each node's input and output,

```math
x_v=\varphi_v\big(W,(y_u)_{u\text{ child of }v}\big),\qquad y_v=H_v(x_v).
```

The functions $\varphi_v$ are fixed, and may encode the object in any way. We ask only that, for every choice of the children's outputs, $\varphi_v$ takes at most $2^{b_v}$ values as $W$ varies, with $b_v\le b$. A *data node* is one with $b_v>0$. A public salt that is independent of $W$ is handled by fixing it.

The *digest* is $d=(y_r,z)$, where $z=\zeta(W,y_r,G(y_r))$ is a string of $\ell$ bits. For example, $z$ may hold evaluations of the object at points derived from the root. It may not be $G(S)$, which would bind $S$ with no call at all by making rehashing free.

### The link game

A prover $P(W)$ wants to convince a verifier $V(d,S')$ that the claimed object $S'$ is the one behind the digest $d$. Both may be randomized and use all the oracles. Here $V$ stands for all later circuits and final checks together, so postponing a call does not save it. It reads $S'$, all messages and $G$ for free. A *call* is a query of $V$ to some $H_v$, and the node $v$ is the call's *name*.

In an *honest run*, $W$, $H$ and $G$ are uniform, $S'=S$, the prover makes $T_P$ queries, and $V$ accepts with probability $1-\gamma>0$. Let $\mu$ be the distribution of the sequence $R$ of names called in an honest run, given that it accepts. We also write $R$ for the set of these names. Our hypotheses on the verifier's calls concern only the support of $\mu$.

An attacker receives $W$, outputs $S'$, and plays the prover against $V(d,S')$ with the honest digest $d$. It wins if $V$ accepts and $S'\ne S$. A malicious producer has more freedom than this attacker, so our lower bounds hold for unchecked roots too. The attacker is charged only for queries. Curve commitments, whose binding is computational, therefore lie outside the model. So do designs that use the hash as more than a black box, or whose validators read and rehash the object outside the circuit.

The game is about binding a whole object, and a predicate of the object can be much cheaper to check. Take a sorted binary tree with one of 8,192 elements in each leaf, checked once outside the circuit. A path has $1+13$ calls, so membership takes 14, and exclusion, by two neighboring leaves, at most 28. Tachyon's inclusion and exclusion openings are predicates of this kind. Its set unions and folds check whole objects, and Section E relates their hash-based counterparts to the game.

### Wirings

In a circuit, the pattern of calls is usually fixed, although their names are random. Along a Merkle path, for example, each call names one of the children of the node before it.

We say that $V$ has *fixed wiring* $(q,\pi,E,a)$ if $R=(R_1,\ldots,R_q)$ and three conditions hold.

- The first name $R_1$ is constant.
- For each $i>1$ there are an earlier call $`\pi(i)<i`$ and sets $C_i(v)$ of at most $a$ names, such that $`R_i\in C_i(R_{\pi(i)})`$.
- Calls outside the set $`E\subseteq\{1,\ldots,q\}`$ never name a data node.

Put $e=|E|\ge 1$. One may always take $E$ to be all calls. The map $\pi$ arranges the calls in a tree, the *wiring tree*. The usual wiring is *parent-closed*: $R_1=r$, and $C_i(v)$ is the set of children of $v$. A call to a fixed node, such as a salt computed from the object, also fits a fixed wiring, with $|C_i(v)|=1$.

Often a hash input has $a$ slots, and data fills at least one whole slot, which leaves fewer for children. Accordingly, a wiring is *typed* if it is parent-closed, siblings in the wiring tree have distinct names, every called node has at most $a$ children, and every node named by a call in $E$ has at most $a-1$. With such slots, the last condition holds if the calls in $E$ always name data nodes.

### Covers

The attacker's bet is a set $O$ of nodes. Its *interior* $\tau$ consists of the nodes reachable from $r$ along paths inside $O$. Its *boundary* $F$ consists of the children of members of $\tau$ that lie outside $O$. If $r\notin O$, then $\tau$ is empty and $`F=\{r\}`$. So every child of a member of $\tau$ is in $\tau\cup F$, and $F\cap O=\emptyset$. In the example of the line, $\tau$ was the first path and $F$ was its two siblings.

At security level $\lambda$, the budget is

```math
K=\lfloor(k-\ell-\lambda-12)/b\rfloor.
```

A *cover* is a random set $O$ whose interior always has at most $K$ data nodes. Its *value* is the probability that the verifier misses its boundary,

```math
p=\Pr[R\cap F=\emptyset]\ge\Pr[R\subseteq O],
```

where $R\sim\mu$ is independent of $O$. Let $`2^{-\beta^{*}}`$ be the largest value of any cover, so that $`\beta^{*}`$ is the number of bits that the attacker has to guess. Section B shows that a secure scheme needs $`\beta^{*}`$ to be large, and Sections C and D show that it is small when the calls are few.

## B. From covers to attacks

Planting needs one thing that the example passed over. The verifier is only promised to accept honest runs with a *uniform* object and oracles, so the new object and the imagined oracles must be uniform too. We get this by swapping two answers of each oracle on the boundary, where the example overwrote one. The old world and the new are then symmetric.

**Lemma 1 (planting).** For every cover of value $p$, an attacker with $T_0=2N+T_P+1$ queries wins with probability at least $(1-\gamma)p-2^{-\lambda-12}$.

*Proof.* Fix $O$ and $G$. Given outputs $`y=(y_v)_{v\in\tau\cup F}`$, the *label* of $W$ is everything that the interior and the digest see of it:

```math
\big((\varphi_v(W,y))_{v\in\tau},\ \zeta(W,y_r,G(y_r))\big).
```

There are at most $2^{\ell+bK}$ labels. The attacker evaluates the graph at $W$, which gives all $x_v$ and $y_v$, and draws $W'=(S',\omega')$ uniformly among the inputs with the same label as $W$. It then evaluates the graph at $W'$, keeping the old output $y_v$ at each $v\in\tau\cup F$ and using $H_u$ at the other nodes. Call the new inputs $`x'_v`$. Let $H'$ be $H$ with the values of $H_v$ at $x_v$ and $`x'_v`$ swapped, for each $v\in F$.

(i) *The honest evaluation of $W'$ under $H'$ has inputs $`x'_v`$, and outputs $y_v$ on $\tau\cup F$.* Use induction from the sinks. Outside $\tau\cup F$ the oracle is unchanged. For $v\in F$, we have $`H'_v(x'_v)=H_v(x_v)=y_v`$. For $v\in\tau$, equal labels give $`x'_v=x_v`$, and $`H'_v=H_v`$. Since $r\in\tau\cup F$ and the label contains $z$, the digest of $W'$ under $H'$ is $d$.

(ii) *$`(W',H')`$ is uniform.* Consider the map $(W,W',H)\mapsto(W',W,H')$ on triples with equal labels. By (i) the image has the same $y$, so it is again such a triple. Applied to the image, the second evaluation uses $y$ on $\tau\cup F$ and $`H'_u=H_u`$ elsewhere, so it returns the $x_v$ and swaps back. The map is therefore an involution. The probability of a triple is a constant divided by the size of its label class, which the map preserves. Hence $(W',H')$ has the distribution of $(W,H)$, for every $O$ and $G$.

(iii) *The verifier accepts often.* The attacker claims $S'$ and runs $P(W')$ with the oracles $H'$ and $G$. If $V$ also used $H'$, this would be an honest run, independent of $O$. With probability $(1-\gamma)p$ that run accepts and calls no name in $F$. It then coincides step by step with the real interaction, because $`H'_v=H_v`$ for $v\notin F$.

(iv) *The new object is almost always different.* For fixed $W$, the first evaluation asks each oracle once, so its outputs are independent and uniform, and $y$ is independent of $W$. Given $y$, the inputs $W$ and $W'$ are independent draws from the class of their label $c$. So

```math
\Pr[S'=S]=\sum_c\Pr[c]\sum_s\Pr[s\mid c]^2\le\sum_c\max_s\Pr[s,c]\le 2^{\ell+bK-k}\le 2^{-\lambda-12}.
```

Subtracting this from the probability in (iii) gives the lemma. ∎

How small a secure scheme must make $p$ depends on the price of a second try. If each try costs a whole attack, we can exclude only values above about $T_0/2^{\lambda}$. Under Fiat–Shamir, the attacker can usually plant once and then redraw the challenge until the names miss the boundary. A *grinding* step, which is a proof of work of $g$ bits, makes each redraw cost about $2^g$ queries.

**Lemma 2 (what a value excludes).** In (a) and (b), suppose that every attacker with $T$ queries wins with probability at most $T/2^{\lambda}$, for every $T$.

(a) Every cover has $(1-\gamma)p\le(T_0+1)2^{-\lambda}$.

(b) Every cover has $`p<1.002\cdot 2^{g-\lambda}`$, and so $`\beta^{*}>\lambda-g-0.003`$, if the following also hold.

- Some challenge is read from $G(\mathsf{pre},\nu)$, where $\mathsf{pre}$ is the transcript so far and $\nu$ is a nonce of the prover. These points of $G$ are used for nothing else.
- The answer consists of a test that passes with probability $2^{-g}$ and an independent challenge $\chi$. The honest prover takes the first passing nonce.
- For every $W$, all oracles and randomness, and every passing $\nu$, the verifier accepts the honest continuation, which stays within the $T_P$ queries, and its names are a fixed function of $\chi$.
- There are at least $T=2^{12}T_0$ nonces, and $T\le 2^{\lambda-10}$.

(c) If instead an interactive protocol with $\varrho$ rounds has soundness error $\varrho\varepsilon+T^2/2^{\sigma}$ against $T$ queries, then $\varrho\varepsilon\ge(1-\gamma)p-2^{-\lambda-12}-T_0^2/2^{\sigma}$.

*Proof.* Parts (a) and (c) restate Lemma 1. For (b), fix by averaging one set $O$ of value at least $p$. Plant as in Lemma 1, and compute the honest $\mathsf{pre}$ for $(W',H')$. Try up to $T$ nonces until one passes and its names miss $F$, and then continue honestly. The tries are independent, and each succeeds with probability at least $2^{-g}p$. Suppose that this is at least $x=1.002\cdot 2^{-\lambda}$. Then the attack wins with probability at least

```math
1-(1-x)^T-2^{-\lambda-12}\ge xT(1-xT/2)-2^{-\lambda-12}\ge 1.0015\,T2^{-\lambda}-2^{-\lambda-12}.
```

This exceeds $(T+T_0)2^{-\lambda}$, a contradiction. ∎

Each lower bound that we tabulate is the least $q$ at which our upper bound on $`\beta^{*}`$ reaches $\lambda'-0.003$, where $\lambda'=\lambda-g$. For a scheme outside case (b), read $\lambda'=\lambda-\log(T_0+1)$ from (a), or $\lambda'=\lambda-\log\varrho$ from (c), up to $\log(1-\gamma)$ and the small terms. The term $T_0^2/2^{\sigma}$ of (c) is small only if $T_0^2$ is far below $2^{\sigma-\lambda}$, which fails for 128-bit outputs at $\lambda=128$.

At $T_0=2^{20}$, case (b) needs $2^{32}$ nonces. It always needs $T_0\le 2^{\lambda-22}$, so even the lower bounds that do not mention $N$ are proved only for $`N<2^{\lambda-23}`$. The proof of (b) uses the hypothesis only at $T+T_0$ queries. If $T_0\le 2^{\sigma-\lambda-25}$, it has room there for a further term $(T+T_0)^2/2^{\sigma}$, such as collisions add when the producer picks the object.

It remains to find good covers. The simplest choose nodes uniformly at random. In a tree it pays to choose in two rounds, first some subtrees and then some nodes within them.

**Lemma 3 (simple covers).**

(a) *Rate.* If $R$ always has at most $e$ data nodes and $e\le K\le N$, then $`2^{-\beta^{*}}\ge\binom{K}{e}/\binom{N}{e}`$.

(b) *Mixtures.* If each run follows one of $\Omega$ wirings, and $\beta$ bounds $`\beta^{*}`$ for every distribution that follows just one of them, then $`\beta^{*}\le\beta+\log\Omega`$.

(c) *Trees.* Take a complete $a$-ary tree of height $h$ with data only in the leaves, and let every run name at most $r_j$ nodes of depth $j$. Put $m_j=\lfloor K/a^{h-j}\rfloor$. If $`i<j`$, $r_i\le L\le a^i$ and $r_j\le m_j\le La^{j-i}$, then

```math
2^{-\beta^{*}}\ge\frac{\binom{L}{r_i}\binom{m_j}{r_j}}{\binom{a^i}{r_i}\binom{La^{j-i}}{r_j}}.
```

(d) *Trees, any verifier.* In the same tree, fix $\Omega$ triples $(i,j,L)$. Suppose that every *profile* $(r_j)$ with $r_0=1$, $r_j\le a^j$ and $\sum_jr_j\le q$ has a triple for which (c) applies and gives at least $2^{-\beta}$. If every run names at most $q$ nodes, then $`\beta^{*}\le\beta+\log(\Omega+1)`$.

*Proof.* A uniform $m$-subset of an $n$-set contains a fixed $j$-set with probability $`(m)_j/(n)_j=\binom{m}{j}/\binom{n}{j}`$, which does not increase with $j$.

(a) Let $O$ be all nodes without data, together with a uniform $K$-subset of all nodes.

(b) Some wiring has probability at least $1/\Omega$. Use the cover for the distribution conditioned on it.

(c) Draw a uniform $L$-set of nodes of depth $i$, and a uniform $m_j$-set of their descendants of depth $j$. Let $O$ be these and all nodes of other depths. Then $\tau$ has $m_ja^{h-j}\le K$ leaves, and $F$ consists of the undrawn nodes of depth $i$ and the undrawn descendants. Apply the first sentence of the proof to each draw.

(d) The cover of (c) depends only on the triple, and its bound holds for each $R$ with the profile of that $R$. Draw uniformly among these covers and the empty set. The empty set succeeds when $r\notin R$. ∎

[Lean](../../lean/recursion/foreign-object-absorption) proves (a) as `Barrier.rate_cover`, for any finite graph and any distribution of names. It also proves a counterpart for linear data and a verifier that chooses its positions non-adaptively. Suppose that the verifier touches at most $e$ of $N$ positions, with $e\le K\le N$, that each position holds at most $m$ linear functions, and that $Km$ plus the number of fixed evaluations is less than the dimension. Then `Barrier.view_read_pinned` gives a second vector, which agrees with the first on those evaluations, and with at least the probability in (a) on everything that the verifier reads. This is the single-layer case of the counting in Theorem 2 of [the page on stored vectors](../short-proofs/stored-polynomial-oracle.md). The other results of this page are proved on paper.

## C. Core and sample

We now carry the attack on a 23-step stretch over to any fixed wiring. The plan is to cut the wiring tree into pieces, guess the names where pieces meet, and sample each piece $M$ times. Lemma 4 prices an arbitrary cut, and Lemma 5 finds a good one.

Fix a wiring and an integer $M$ with $1\le M\le K/e$. A *cut* marks some calls as *cores*, call 1 among them, and splits the wiring children of each core into *groups*. Each group defines a *piece*: the calls of the group, and all calls reached from them downwards without passing through a core. The core above the group is the piece's *top*, and the cores in the piece are its *bottoms*. Every call but the first lies in exactly one piece. On a single path, a piece is just a stretch that runs from one core to the next, or to the end.

For piece $i$, let $g_i$ be the number of bottoms. Let $2^{A_i}$ bound the number of tuples of names that the piece can take in the support of $\mu$, given the name of its top. Put $w=\log N$ and $\psi(x)=\log(\min(1,2^x)+2^x/M)$.

**Lemma 4 (any cut).** Every cut gives

```math
\beta^{*}\le\sum_i\log\left(\min(N^{g_i},2^{A_i})+2^{A_i}/M\right)=\sum_i\big(g_iw+\psi(A_i-g_iw)\big).
```

*Proof.* We build a cover by assigning names to the cores from the top down, starting with $R_1$. For a piece whose top has been assigned $v$, draw names for its bottoms from $\mu$, conditioned on the top being $v$, and assign them. Then draw $M$ independent tuples of names for the piece from $\mu$, conditioned on the top and these bottoms. Let $O$ be $R_1$ and all the sampled names. Each call adds at most $M$ names, and only calls in $E$ add data nodes, so $O$ is a cover.

Fix $R$ in the support. On piece $i$, let $v_i$ be its name at the top, $B_i$ its names at the bottoms and $P_i$ all its names. The piece *hits* if its drawn bottoms are $B_i$ and some sample is $P_i$. If all earlier pieces hit, then the top was assigned $v_i$, and the draws are fresh. So with probability $\prod_is_i$ all pieces hit and $R\subseteq O$, where

```math
s_i=\mu(B_i\mid v_i)\big(1-(1-p_i)^M\big),\qquad p_i=\mu(P_i\mid v_i,B_i).
```

Since $(1-p)^M\le(1+p)^{-M}\le 1/(1+pM)$, and $P_i$ contains $B_i$,

```math
\frac{1}{s_i}\le\frac{1}{\mu(B_i\mid v_i)}+\frac{1}{M\mu(P_i\mid v_i)}.
```

Now let $R\sim\mu$. Given $v_i$, the mean of $1/\mu(X\mid v_i)$ is the size of the support of $X$, however skewed $\mu$ is. That size is at most $2^{A_i}$ for $P_i$, and at most $\min(N^{g_i},2^{A_i})$ for $B_i$. Jensen's inequality, used twice, gives

```math
-\log\mathbb{E}\prod_i s_i\le\mathbb{E}\sum_i\log(1/s_i)\le\sum_i\log\mathbb{E}[1/s_i].
```

Only marginals of $\mu$ appear, so the pieces need not be independent. ∎

Taking all calls after the first as one piece, with no bottom, gives the *one-piece bound* $`\beta^{*}\le\log(1+a^{q-1}/M)`$, whatever $N$ is.

### Choosing the cut

Each bottom costs $w$ bits to guess. Think of $A_i-g_iw$ as a piece's *surplus*: the bits that are left once its bottoms are paid for. Sampling catches a surplus of up to $\log M$ bits for at most one bit, and never saves more than $\log M$ bits on a piece. A much smaller surplus wastes the samples, and a much larger one misses the chance of a second piece.

So we fix a threshold $t>0$, and aim for surpluses between $t$ and $\bar{t}=t+\alpha$, where $\alpha=\log a$ is the most that one call can add. Put

```math
f(x)=\log(1+2^x/M),\qquad\rho=\max_{x\in\{t,\bar{t}\}}\frac{w+f(x)}{w+x}.
```

A piece with one bottom and surplus $x\ge 0$ holds $w+x$ bits of choice and costs $w+f(x)$. So $\rho$ is the price per bit that we aim for, about 0.82 in the opening example.

One lemma will serve general and typed wirings, with the following notation.

| | General case | Typed case |
| --- | --- | --- |
| Choices $a_v$ for a wiring child of call $v$ | $a$ | $a-1$ if $v\in E$, and $a$ otherwise |
| Choices $\Pi_v(n)$ for $n$ wiring children | $a^n$ | $`(a_v)_n`$ |
| Constant $C$ | $1$ | $\binom{a}{\lfloor a/2\rfloor}$ |

Let call $v$ have $j_v$ wiring children. Given the name of $v$, any $n$ of them take at most $\Pi_v(n)$ tuples of names. In the typed case $j_v\le a_v$, so in both cases $\Pi_v$ does not decrease on $0\le n\le j_v$. The whole wiring holds at most $`A^{*}=\sum_v\log\Pi_v(j_v)`$ bits of choice.

Counting two groups of siblings separately forgets that their names are distinct. For $n+n'\le j_v$, this overcounts by the factor $2^{\delta}=\Pi_v(n)\Pi_v(n')/\Pi_v(n+n')$. It is 1 in the general case and $\binom{a_v}{n'}/\binom{a_v-n}{n'}$ in the typed case, so $1\le 2^{\delta}\le C$.

**Lemma 5 (the cut).** Suppose that $N\ge 2$, and that both $\rho\bar{t}/2-f(\bar{t}/2)$ and $(1-\rho)w$ are at least $\rho\log C$. Then

```math
\beta^{*}\le\rho A^{*}+(1+CA^{*}/\bar{t})f(0).
```

The hypothesis asks that the saving on a piece be enough to pay for the overcount. The second term of the bound is small when there are many samples, since $f(0)=\log(1+1/M)$.

*Proof.* The hypothesis gives $\rho\le 1$. Let $h(x)=\psi(x)-\rho x$ be the amount by which a surplus $x$ overruns the target price. For $x\le 0$, we have $h(x)=(1-\rho)x+f(0)\le f(0)$. For $x\ge 0$, we have $\psi=f$, and $h$ is convex, with $h(0)=f(0)$ and $h(t),h(\bar{t})\le-(1-\rho)w$. Hence:

- (h1) $h\le f(0)$ on $(-\infty,\bar{t}]$;
- (h2) $h\le-(1-\rho)w$ on $[t,\bar{t}]$;
- (h3) $h\le-\rho\log C$ on $[\bar{t}/2,\bar{t}]$, by the hypothesis.

*Cores.* We work up the wiring tree, and place a core whenever the surplus below a call reaches $t$. For a set $J$ of children of $v$, let

```math
Y(J)=\log\Pi_v(|J|)+\sum_{u\in J}c(u),
```

and let $s(v)$ be its value on all the children of $v$. A call $u\ne 1$ is a core exactly when $s(u)\ge t$. Put $c(u)=-w$ for a core, and $`c(u)=s(u)<t`$ otherwise.

By induction, if $J$ is a group under a core $v$, then $Y(J)$ is the surplus $A-gw$ of its piece. Here $A=\log\Pi_v(|J|)+\sum_u\log\Pi_u(j_u)$, summed over the calls $u$ of the piece that are not cores, and $2^A$ bounds the piece's tuples of names. A single child has $`Y<\bar{t}`$, and disjoint sets have $Y(J\cup J')=Y(J)+Y(J')-\delta$. If there are $\Gamma$ cores other than call 1, then $`A^{*}=\Gamma w+\sum_{v\text{ core}}s(v)`$, and the bound of Lemma 4 is $\Gamma w+\sum_J\psi(Y(J))$. We compare these two sums core by core.

*Groups.* If $`s(1)<t`$, put all children of call 1 in one group, so that $\psi(s(1))\le\rho s(1)+f(0)$ by (h1). At every core with $s=s(v)\ge t$, start from single children, and merge two groups as long as the merged surplus is at most $\bar{t}$. Let $Y_1\le\ldots\le Y_n\le\bar{t}$ be the final surpluses. We claim that

```math
w+\sum_i\psi(Y_i)\le\rho(w+s)+\epsilon,
```

with $\epsilon=0$ for $n=1$ and $\epsilon=Cf(0)$ for $n\ge 2$. For $n=1$ this is (h2).

Let $n\ge 2$. Merging the groups one after another shows that $\sum_iY_i=s+\delta_2+\ldots+\delta_n$, with $0\le\delta_i\le\log C$. So the claim reads

```math
\sum_ih(Y_i)+\rho\sum_{i\ge 2}\delta_i\le-(1-\rho)w+\epsilon.
```

The first two groups did not merge, so $Y_1+Y_2>\bar{t}+\delta_2$. Thus $`\delta_2<\bar{t}`$, and $(Y_1,Y_2)$ lies in the triangle with vertices $(\bar{t},\delta_2)$, $(\delta_2,\bar{t})$ and $(\bar{t},\bar{t})$. On this triangle $h(Y_1)+h(Y_2)+\rho\delta_2$ is convex, so it is largest at a vertex. At the first two it equals $h(\bar{t})+f(\delta_2)\le-(1-\rho)w+Cf(0)$, since $1+C/M\le(1+1/M)^C$. At the third it is at most $-2(1-\rho)w+\rho\log C\le-(1-\rho)w$. For $i\ge 3$ we have $Y_i\ge Y_2>\bar{t}/2$, so $h(Y_i)+\rho\delta_i\le 0$ by (h3). This proves the claim. At call 1, which needs no guess, it gives $\sum_i\psi(Y_i)\le\rho s+\epsilon$, because $\rho\le 1$.

*Counting.* It remains to count the cores that pay $\epsilon$. Give each core $v$ the share $\log\Pi_v(j_v)+\sum_u\log\Pi_u(j_u)$, summed over the calls $u$ in its pieces that are not cores. The shares add up to $`A^{*}`$, and the share of $v$ is at least $Y(J)$ for every set $J$ of its children. A core with $n\ge 2$ has two groups with $Y(J_1\cup J_2)>\bar{t}$, so there are at most $`A^{*}/\bar{t}`$ such cores. Adding the inequalities gives the lemma. ∎

### The two bounds

**Theorem 1 (fixed wiring).** Let $V$ have fixed wiring $(q,\pi,E,a)$, and take an integer $M$ with $1\le M\le K/e$ and a threshold $t>0$. If $(1-\rho)w\ge f(0)$, then

```math
\beta^{*}\le\left(\rho+\frac{f(0)}{\bar{t}}\right)(q-1)\alpha+f(0).
```

For $m=\log M>\alpha$ and $t=m-\alpha$, we have $\rho\le(w+1)/(w+m-\alpha)$.

*Proof.* In the general case, $C=1$ and $`A^{*}=(q-1)\alpha`$. With $h$ as in the last proof, convexity gives $h(\bar{t}/2)\le(f(0)-(1-\rho)w)/2\le 0$, so the hypothesis of Lemma 5 holds. For $t=m-\alpha$, we have $f(t)\le f(\bar{t})=1$. ∎

If we do not know which calls read data, we take $E$ to be all of them and $M=\lfloor K/q\rfloor$. The bound $\rho\le(w+1)/(w+m-\alpha)$ is the source of the factor 2, since its right side approaches $1/2$ when $m$ and $w$ are large and nearly equal.

In a typed wiring, a call that reads data has one child fewer to choose from, and a second branch from a node cannot repeat the first. So the verifier gives up some choice for every call in $E$ but one.

**Theorem 2 (typed wiring).** Let the wiring be typed, with $a\ge 2$, and let the hypothesis of Lemma 5 hold with $C=\binom{a}{\lfloor a/2\rfloor}$. Then

```math
\beta^{*}\le\left(\rho+\frac{Cf(0)}{\bar{t}}\right)A+f(0),\qquad\text{where }A=(q-1)\alpha-(e-1)\log\frac{a}{a-1}.
```

*Proof.* We show that $`A^{*}\le A`$. A call with $j\ge 1$ wiring children has $`(a)_j\le a^j(\frac{a-1}{a})^{j-1}`$ choices for them if it is outside $E$, and $`(a-1)_j\le a^j(\frac{a-1}{a})^j`$ if it is in $E$. Over all such calls, the $j$ add up to $q-1$, and the $j-1$ add up to one less than the number of leaves of the wiring tree. Every call in $E$ is a leaf or is one of these calls, so the exponents of $\frac{a-1}{a}$ add up to at least $e-1$. ∎

Unlike Theorem 1, this theorem does not let us enlarge $E$ freely. Take one uniform path in a complete binary tree with $q$ levels and data in the leaves. With $E$ as all calls, the formula would give $A=0$. Yet $`\beta^{*}\ge q-1-\log K`$, because a path that misses $F$ lies in $\tau$, which has at most $K$ of the $2^{q-1}$ leaves.

A circuit is not typed if a bit chooses whether a call hashes data or a child, or if it puts data in input bits beside the $a$ slots. We know no such scheme that beats Theorem 2 in a graph of the size of our trees.

### Caps

Merkle verifiers often hash a whole *cap*, the top $c$ levels of an $a$-ary tree, which hold no data. Each of $j$ paths then selects its start among the cap's $a^c$ children with a multiplexer. That is a choice among more than $a$ names, so Theorem 1 does not apply directly.

The attacker can keep the whole cap at no cost to its budget, and we can make the wiring fixed by giving each path its own copy of the calls above it. If $q$ calls lie below the cap, and we take them as $E$, the new wiring has $q+j(c-1)+1$ calls. But the copies weaken the bound. At $a=2$ and $N=2^{17}$, with 26 paths, Theorem 1 gives $q\ge 107$ for $c=3$ and $q\ge 61$ for $c=5$. Theorem 3 gives 120 and 96, after subtracting the calls in the cap. Guessing the starts instead, by Lemma 3(b), loses $jc\alpha$ bits. So for these verifiers we rely on Theorem 3 and, in trees, on Lemma 3(c, d).

If the digest lists the $a^c$ outputs in the clear, put a virtual cap without data above them, and count its $(a^c-1)/(a-1)$ nodes as called. When the names miss $F$, all the virtual nodes lie in $\tau$, so the listed outputs lie in $\tau\cup F$ and planting leaves them unchanged. The same bounds follow.

## D. Any verifier

Without a fixed wiring, the verifier may choose its pattern at random, or call nodes whose parents it never calls. There is still a cover that works against every such verifier. Keep each node independently, with probability a little under $1/a$. That keeps a constant fraction of the graph, but only the interior counts against the budget. A kept node has on average fewer than one kept child, so the interior dies out quickly, like a subcritical branching process. Meanwhile each of the verifier's names is kept at a cost of just over $\log a$ bits.

The theorem adds two refinements. It spends some of the budget on keeping the top $J$ levels whole, and it allows a few salts that any node may absorb beside its $a$ children.

**Theorem 3 (any verifier).** Let $Z$ be a set of nodes, the salts, and put $B=1+|Z|$. Let every node have at most $a\ge 2$ children outside $Z$, and let every run name at most $q$ nodes, in any order and pattern. Take $1\le J\le q$, $c>1$ and $`0<\eta<1`$, and put $p_0=(1-\eta)/a$ and $\Lambda=p_0^{q-J}$. If

```math
B\frac{a^J-1}{a-1}+q+\frac{c\,p_0}{\eta}\big(Ba^J+(a-1)q\big)\le K,
```

then $`2^{-\beta^{*}}\ge(1-1/c)\Lambda/(1+J\Lambda)`$.

*Proof.* The *level* of a node is its distance from $`\{r\}\cup Z`$, so level $j$ has at most $Ba^j$ nodes. We mix $J+1$ covers. For $`0\le j<J`$, cover $j$ is the set of nodes of level below $j$. Its boundary lies in level $j$, so it succeeds whenever $R$ misses that level. The main cover takes all levels below $J$, and each other node independently with probability $p_0$. Let $\tau'\supseteq\tau$ be the nodes reachable from $`\{r\}\cup Z`$ inside it. If $|\tau'|>K$, we replace the main cover by the empty set. Use the main cover with probability $1/(1+J\Lambda)$, and each other cover with probability $\Lambda/(1+J\Lambda)$.

Fix $R$. If it misses a level below $J$, the bound holds. Otherwise the set $R'$ of its nodes of level at least $J$ has at most $q-J$ members, and the main cover draws them all with probability at least $\Lambda$. Condition on this. We must show that $\tau'$ is still likely to be small.

Among the nodes of level at least $J$, let $n_1=|\tau'\cap R'|\le q$, let $n_2$ count the rest of $\tau'$, and let $X$ count the children of $\tau'$ outside $R'$. Whether $v$ is a child of $\tau'$ depends only on the draws for its proper ancestors, so $`\mathbb{E}n_2=p_0\,\mathbb{E}X`$. The children of $\tau'$ at these levels number at most $Ba^J+a(n_1+n_2)$, and they include the $n_1$ nodes of $R'$. So

```math
\mathbb{E}n_2\le p_0\big(Ba^J+(a-1)q\big)+(1-\eta)\mathbb{E}n_2.
```

By Markov's inequality, $|\tau'|\le K$ with probability at least $1-1/c$, and then $R\subseteq O$. ∎

Here $a$ counts every output that influences an input. If many outputs are encoded together and absorbed in short slots, then $a$ is large and the theorem is weak. Schemes of that kind can make do with fewer calls. [Coupled short tags](../sets/coupled-short-tags.md), where every 768-bit input depends on all earlier layers of outputs, link our set to a 256-bit digest in 72 calls without grinding, against the 81 that fan-in 3 requires. That is an existence result, since the encoding is not explicit. Asymptotically, Theorem 6 of [the page on binding by spot checks](../short-proofs/spot-check-binding-calls.md) gives $O(\lambda/\log\lambda)$ calls for objects of polynomial length, with a non-uniform scheme that binds the prover to a list of objects.

### Verifiers that work down from the root

Between fixed wirings and arbitrary verifiers lies a natural class. We call $V$ *root-down* if every run names $r$, every other named node is a child of a named node, and every named node has at most $a\ge 2$ children. The order and pattern of the calls may depend on the run.

To use core and sample, the attacker could first guess the pattern. But trees with $q$ nodes have exponentially many shapes, and paying for them would cancel the gain. So it guesses only a *skeleton*, the tree without its short branches, which has far fewer shapes. It covers the short branches by keeping everything within $L$ steps of its samples.

**Theorem 4 (root-down verifiers).** Let $V$ be root-down, with at most $q$ names per run. Take an integer $L\ge 1$ with $M=\lfloor K/(qa^{L+1})\rfloor\ge 1$, and define $f$ and $\rho$ with this $M$. If $(1-\rho)w\ge f(0)$, then

```math
\beta^{*}\le\left(\rho+\frac{f(0)}{\bar{t}}\right)(q-1)\alpha+f(0)+2\log q+2q\,\mathrm{H}\left(\frac{1}{L+1}\right),
```

where $\mathrm{H}$ is the binary entropy.

*Proof.* For each set $R$, fix an ordered spanning tree, rooted at $r$, whose edges go from a node to a child. The skeleton is $r$ together with the nodes of height at least $L$ in this tree. It contains the parent of each of its nodes. Every other node of $R$ is reached from it in at most $L$ steps through named nodes, because that node's highest ancestor outside the skeleton has height below $L$.

We count the skeleton's shapes. Unless it is $r$ alone, each of its leaves has $L$ nodes below it that lie below no other skeleton leaf, so it has at most $l_0=\lfloor q/(L+1)\rfloor\le q/2$ leaves. An ordered tree with $n\ge 2$ nodes and $l$ leaves is fixed by the lengths of the $l$ descents and $l$ ascents of a walk around it, which form two compositions of $n-1$. So there are at most $\binom{n-2}{l-1}^2\le\binom{q}{l_0}^2$ such trees, and the number of shapes is

```math
\Omega\le q^2\binom{q}{l_0}^2\le q^2\,2^{2q\mathrm{H}(1/(L+1))}.
```

Condition on a shape of probability at least $1/\Omega$. The skeleton's names then have a fixed parent-closed wiring with at most $q$ calls. Lemmas 4 and 5 hold for any distribution of names, so they give a random set $O_0$ of at most $Mq$ nodes that contains the skeleton with the probability of Theorem 1. Let $O$ be all nodes reached from $O_0$ in at most $L$ steps, each of which leaves a node with at most $a$ children. Then $|O|\le Mqa^{L+1}\le K$, and $R\subseteq O$ whenever $O_0$ contains the skeleton. ∎

This theorem carries the asymptotic factor 2 over to root-down verifiers (Corollary 1). At the sizes of Section G the count of shapes costs too much, and it [gives](../../code/recursion/foreign-object-absorption/floors.out) less than Theorem 3: 48, 35 and 31 calls at $a=2,3,4$, against 127, 81 and 65.

## E. Extensions

A recursive step may not play the link game exactly. It may open a polynomial at a point, use a graph whose shape depends on the object, fold one claim into another, or check that one value is absent. Planting adapts to each of these.

### Openings at a fresh point

Represent a set by the polynomial whose roots are its elements. The union of two disjoint sets is then a product, which a step can check by opening three polynomials at one random point. An opening gives a single value, so it looks like less work than linking the whole object. But different polynomials rarely agree at a random point, so a verifier of openings is already a link verifier.

**Lemma 6 (openings).** Let $S\mapsto p_S$ be an injective map to polynomials of total degree at most $D$ over a finite field $\mathbb{F}$. Let $V_0(d,x,\theta)$ verify the claim $p_S(x)=\theta$, at a point $x$ that is uniform and independent of $W$, $H$ and $G(y_r)$. Let it have completeness error $\gamma$, and names with distribution $\mu$. For every cover of value $p$, an attacker with $T_0$ queries makes $V_0$ accept a false $\theta$ with probability at least $(1-\gamma)p-2^{-\lambda-12}-D/|\mathbb{F}|$. Lemma 2(b) holds for $V_0$ if $D/|\mathbb{F}|\le 2^{-\lambda-10}$.

*Proof.* Let $V(d,S')$ take $x$, compute $`\theta=p_{S'}(x)`$ without any call, and run $V_0$. This is a link verifier with the same names. The attacker of Lemma 1 fixes $S'$ before it looks at $x$. If $S'\ne S$, then $`p_{S'}(x)=p_S(x)`$ with probability at most $D/|\mathbb{F}|$. The attacker of Lemma 2(b) sees at most $T$ such points, and so loses at most $T2^{-\lambda-10}$. That proof has room for this, since $1.0015-2^{-10}-2^{-24}>1+2^{-12}$. ∎

So our lower bounds hold for each graph that is opened at a fresh point of a large enough field. For $D=8{,}192$, a field of 255 bits is ample at $\lambda=128$, while $\lambda=256$ needs 279 bits.

### Graphs that depend on the object

In a search tree, the object decides the shape of the graph. The attacker must then choose its cover after seeing the object, and keep the shape of the interior as well as its data. We can count the shape as more data: each kept node also reveals its own name and those of its children.

**Proposition 1 (graph depending on the object).** Let names come from a set of size $U$. Let the graph be a function of $W$, with a fixed name for the root, at most $N$ nodes, and at most $a$ children per node. For each name, list of children and children's outputs, let $x_v$ take at most $2^b$ values. For each $W$, let the distribution $\mu_W$ of $R$, given $W$ and acceptance, have a fixed wiring with $q$ calls inside the graph of $W$.

Then Lemma 1 and Theorem 1, with $E$ all calls, hold with $b+(a+1)\log(U+1)$ in place of $b$. That is, if $\beta$ is the right side of Theorem 1's bound for this smaller budget, then an attacker with $T_0$ queries wins with probability at least $(1-\gamma)2^{-\beta}-2^{-\lambda-12}$. Lemma 2(b) holds with names that are a function of $(W,\chi)$.

*Proof.* Let $\nu_W$ be the cover of Lemma 4 for $\mu_W$, or the empty set if $W$ is never accepted. It has at most $Mq\le K$ nodes in all, and value at least $2^{-\beta}$. Draw $O\sim\nu_W$. Add to the label the list of children of each node of $\tau$, so that equal labels give equal $\tau$ and $F$. Draw $W'$ from the class of $W$ with probability proportional to $`\nu_{W'}(O)`$.

Step (i) of Lemma 1 is unchanged. In step (ii), the probability of $(W,W',H,O)$ is a constant times $`\nu_W(O)\nu_{W'}(O)`$, divided by the total weight of the class, and the involution preserves this. So $(W',H',O)$ has the distribution of $(W,H,O)$, and $O$ is independent of the honest run given $W'$. Step (iii) then gives $`\mathbb{E}[(1-\gamma_{W'})2^{-\beta}]`$, where $`\gamma_{W'}`$ is the completeness error given $W'$.

For step (iv), extend the outputs to all names by independent uniform values. The extended tuple is independent of $(W,O)$. Given this tuple, $W$ and $W'$ are independent draws from the posterior given $c=(O,\text{label})$, and $c$ takes at most $2^{\ell}((U+1)^{a+1}2^b)^K$ values.

For Lemma 2(b), replace $\nu_W$ by the point mass on a best set in its support. Then $O$ is also the set chosen for $W'$, and each nonce succeeds with probability at least $2^{-g-\beta}$. ∎

The proposition does not cover graphs that depend on outputs of the hash, such as trees sorted by digest.

### Folds

A *fold* postpones checking. It takes claims about several hashed vectors, and replaces them with one claim about a random combination of those vectors, called an *accumulator*. A final *decider* checks the last accumulator in full. Hashes cannot be added, so the prover hashes the combination afresh, and the step compares the old and new trees at random positions, as [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) propose.

Here the attacker's aim is to pass a false claim, and linearity makes planting easy. If the interior reads fewer linear functions than the vector has coordinates, then some nonzero shift $\xi$ is invisible to it. The attacker presents the root of $S$ with a claim about $S+\xi$.

Precisely, the object is a vector $S\in\mathbb{F}^{\kappa}$, and $x_v$ consists of the children's outputs and $D_vS$, for a linear map $D_v$. An *instance* is a pair $(y_r,c)$, where the *claim* $c$ is true or false of each vector. It is *honest* for $S$ if $y_r$ is the root $y_r(S)$ and $c$ is true of $S$. We attack one input of a step, and let the other inputs of the run be honest and held by the attacker. Now $V$ is the step's verifier together with all later verifiers and the decider, and its messages include the vectors of all later accumulators. Its calls are of two kinds: *opening calls* for our input, whose names form $R$, and *other calls*.

Other objects may be hashed with the same oracles $H_v$, and could then run into a point that planting has changed. The proposition charges a factor $1-\eta$ for this.

**Proposition 2 (folds).** Suppose that $V$ accepts the honest continuation of honest instances, for all oracles and randomness. Suppose that $R$ has distribution $\mu$, and is a fixed function of a uniform challenge $\chi$ drawn after the instances. Define covers with any budget $K$, fix a set $O$ of value $`2^{-\beta^{*}}`$, and let $`\Xi=\{\xi:D_v\xi=0\text{ for all }v\in\tau\}`$. Take any $S$, any $\xi\in\Xi$ and any claim $c$ that is true of $S'=S+\xi$, and define $H'$ as in Lemma 1.

Let $B$ be the event that a point where $H$ and $H'$ differ is asked, either in evaluating another input under $H$, or by one of $V$'s other calls in the honest continuation under $H'$. If $\Pr[B\mid\chi]\le\eta$ for every $\chi$, then an attacker makes $V$ accept $(y_r(S),c)$ with probability at least $`(1-\eta)2^{-\beta^{*}}`$. It needs linear algebra, $2N$ queries and one honest continuation. With separate oracles for each object, $\eta=0$.

Suppose further that every vector has a true claim that contains its value under a given linear map $L$, beside any other entries. Taking $c$ to be such a claim makes it false of $S$ whenever $L\xi\ne 0$. If each $D_v$ has rank at most $n_s$, and $`Kn_s<\kappa`$, then such a $\xi$ exists in both of these cases.

(a) The data are Reed–Solomon symbols, and $L$ evaluates at a point outside the code's domain, in $\mathbb{F}$ or an extension. Moreover, if $L$ evaluates at $n_c\le\kappa-Kn_s$ distinct such points of $\mathbb{F}$, then $L\xi$ takes every value.

(b) The data come from an injective linear encoding of length $n$, and $L$ evaluates the codeword's multilinear extension at a uniform point over a field $\mathbb{E}\supseteq\mathbb{F}$. Here we must except a fraction of at most $\lceil\log n\rceil/|\mathbb{E}|$ of the points.

*Proof.* The inputs on $\tau$ agree, so by step (i) of Lemma 1 the instance $(y_r(S),c)$ is honest for $S'$ under $H'$. Unless $B$ occurs, the other inputs are honest under $H'$ too, so $V$ with $H'$ accepts the honest continuation. The oracles $H$ and $H'$ differ only at names in $F$. So the real run coincides with that one if $B$ does not occur and $R\cap F=\emptyset$. The second event depends only on $\chi$, so both hold with probability at least $`(1-\eta)2^{-\beta^{*}}`$.

For (a), take the polynomial that vanishes exactly at the points read by $\tau$, of which there are at most $Kn_s$. Its second clause is interpolation. For (b), fix a nonzero vector of $\Xi$ before the point is drawn. The multilinear extension of its encoding is a nonzero polynomial of total degree at most $\lceil\log n\rceil$. ∎

A hash-based fold usually counts a claim as true if it holds for some codeword close to the hashed word. This does not rescue the claim above. The root commits to the exact encoding of $S$, so the claim stays false at every decoding threshold above the largest agreement between two codewords.

Lemma 2(b) carries over if $\Pr[B\mid\nu,\chi]\le\eta\le 2^{-11}$ for every nonce $\nu$ and challenge $\chi$. The proof is the same, since the nonce and challenge that the attacker finds are independent of the rest, and $1.0015(1-2^{-11})>1+2^{-12}$. The exceptional points of (b), drawn before $\chi$, add to $\eta$. Because the loss is a factor, $\eta$ need not be anywhere near $2^{-\lambda}$. That matters in recursion, where one circuit hashes both inputs and outputs, so that oracles are shared. Section H sketches a bound on $\eta$ for this case.

An accumulator in WARP, by [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753), has the form of case (b). It holds a root, a multilinear evaluation, and the value of a nonlinear check, which is free to be anything. Whether that scheme, or any other fold that we cite, meets every hypothesis of Proposition 2 is open. If a claim held only the value of the check, we would need the check to vary on $S+\Xi$. And a fresh instance, in which that value is prescribed, is covered only if some $S'$ in $S+\Xi$ satisfies it.

### Certificates of absence

Section A noted that a sorted tree answers exclusion in a few calls, once it has been checked outside the circuit. Suppose instead that the digest is an ordinary chain or tree of hashes over a list, such as the values that an epoch publishes, and that an untrusted builder sorts the list, or files it in buckets, and certifies the result. The verifier must then rehash nearly the whole list. At any position that it does not check, the attacker can swap a member out, and build an honest certificate for the altered list.

Let the object be a list $S=(S_1,\ldots,S_n)$ of words from a finite set, and let $d=y_r$. Call the graph *plain* if each word is part of the input of exactly one node, each node takes at most $c$ words, and the rest of its input consists of its children's outputs and constants. In the *exclusion game*, $V(d,x)$ stands for the verifiers of the certificate and of the proof that $x$ is absent, and $P(S,x)$ for the builder and the spender together. An attacker chooses $S$ and a member $x$ of $S$, and wins if $V$ accepts with the honest digest of $S$.

**Proposition (plain digests).** Let the graph be plain. Draw $H$, $G$, the words of $S$ and $x$ uniformly and independently, and suppose that $V(d,x)$ accepts $P(S,x)$ with probability $1-\gamma$, after at most $q$ calls. Then an attacker with $N+T_P$ queries wins the exclusion game with probability at least $(1-\gamma)(1-cq/n)$.

*Proof.* The attacker draws a uniform list $S$, position $i$ and word $x'$. It puts $x=S_i$, and lets $S'$ be $S$ with $x'$ at position $i$. Let $v$ be the node that takes word $i$, let $x_v$ be its input at $S$, and let $`x'_v`$ be the same input with $x'$ in that slot. Let $H'$ be $H$ with the values of $H_v$ at these two points swapped.

Evaluate the graph at $S'$ under $H'$. No node other than $v$ takes word $i$ or has a changed oracle, and $v$ has input $`x'_v`$ and output $H_v(x_v)$. By induction from the sinks, every output is the same as at $S$ under $H$, and so is $d$. The map $(H,S,i,x')\mapsto(H',S',i,x)$ is its own inverse, so $H'$, $S'$, $i$ and $x$ are uniform and independent.

The attacker evaluates the graph at $S$, and runs $P(S',x)$ with the oracles $H'$ and $G$. If $V$ also used $H'$, this would be an honest run, independent of $i$. Its calls name nodes that take at most $cq$ positions between them. So with probability at least $(1-\gamma)(1-cq/n)$ the run accepts and does not call $v$, and it then coincides with the real interaction. ∎

A complete and sound verifier therefore makes nearly $n/c$ calls. With 512 bits of data per node, that is the 4,096 calls of rehashing our set of 8,192 elements. Here are two ways around the bound. The digest can hash a Reed–Solomon encoding of the list, which is not plain and which a proof can open, but then everyone who computes the digest must encode the list. Or the hash can be a concrete collision-resistant function in place of the oracle, and the builder proves in a circuit that it has rehashed the list, which moves these calls without saving them.

### Several inputs

Let independent objects have separate oracles, and let $V$ make $q_i$ calls with fixed wiring to object $i$. We can attack any one object and treat the others, with their oracles, as part of $G$. So each $q_i$ obeys its own lower bound, and the bounds add.

But a graph that serves several checks is charged only once, and we have no bound on the cost of one more check. A producer can exploit this by interleaving all its polynomials in one tree. In the ternary tree of Section G, each further polynomial adds three symbols to each of the 29 opened leaves, and an extra call takes in two symbols beside the previous output. So further polynomials cost 58 and 29 calls in turn, or about 44 on average, against 243 for a separate tree.

## F. The constant 2

Core and sample suggested that, when samples are plentiful, only half of a verifier's choices count towards security. Here we prove this asymptotically, and give a scheme that matches it.

Opening a tree is wasteful, because each symbol that is checked costs a fresh path from near the root. A walk avoids the trip back. Put a symbol of the encoded object at each vertex of a layered graph, and let each vertex also commit to $D$ successors. The next symbol is then only about $\log_a D$ calls away. To cheat, the attacker needs the whole walk to stay among the few vertices where the two encodings agree.

If those vertices are few enough, each step multiplies our bound on the attacker's success by about $\nu$, the second singular value of the step. An *expander* is a graph with small $\nu$, and by the [Alon–Boppana bound](https://doi.org/10.1016/0012-365X%2891%2990112-F) the best large ones have $\nu\approx 2/\sqrt{D}$. So a step spends $\log D$ bits of choice, and for large $D$ it earns about half as many bits of security. This loss is familiar from [Kahale's](https://doi.org/10.1145/210118.210136) work on expander walks, and it is our factor 2, seen from the side of the scheme.

### Walks and trees

We need two textbook facts: walks on expanders escape small sets, and random shifts make good expanders.

**Lemma 7 (walks).** Take $e\ge 2$ layers of $n_0$ vertices, and let $\mathbb{J}$ be the matrix with all entries $1/n_0$. Join the layers by doubly stochastic matrices $\Phi_i$ with operator norms $\Vert\Phi_i-\mathbb{J}\Vert\le\nu\le 1$. A walk from a uniform start stays in a set of overall density at most $\rho_0$ with probability at most $(\nu+(1-\nu)\rho_0)^e$.

*Proof.* By continuity we may take $\nu>0$. Write $\Phi_i=(1-\nu)\mathbb{J}+\nu\Xi_i$, with $\Xi_i=\mathbb{J}+(\Phi_i-\mathbb{J})/\nu$. The two terms of $\Xi_i$ act separately on the constants and on their orthogonal complement, so $\Vert\Xi_i\Vert\le 1$. Let $Q_i$ project onto the part of the set in layer $i$, which has density $r_i$. Then $`\Vert Q_{i+1}\Phi_iQ_i\Vert\le\nu+(1-\nu)\sqrt{r_ir_{i+1}}`$. The probability of staying is

```math
\langle Q_e\mathbf{1},\ Q_e\Phi_{e-1}Q_{e-1}\cdots\Phi_1Q_1\mathbf{1}/n_0\rangle,
```

and the two end vectors contribute $\sqrt{r_er_1}\le\nu+(1-\nu)\sqrt{r_er_1}$. The product of these $e$ factors is at most the $e$-th power of their mean, and $\sqrt{rr'}\le(r+r')/2$. ∎

**Lemma 8 (graphs).** If $`4n_0\exp(-D\nu^2/4)<1`$, then there are $\xi_1,\ldots,\xi_D\in\mathbb{Z}/n_0$ such that the step $x\mapsto x+\xi_j$, for a uniform $j$, has $\Vert\Phi-\mathbb{J}\Vert\le\nu$.

*Proof.* The matrix $\Phi$ is circulant, so the norm is the largest $|D^{-1}\sum_j\chi(\xi_j)|$ over the nontrivial characters $\chi$. Draw the $\xi_j$ uniformly. By Hoeffding's inequality, the real part exceeds $\nu/\sqrt{2}$ in size with probability at most $2\exp(-D\nu^2/4)$, and so does the imaginary part. Take a union bound. ∎

Walks and trees are analyzed in the same way. Below an honest root, the attacker must supply the true input of every opened node, or find a second preimage. So its only real hope is that the opened symbols all agree with its claim.

**Proposition 3 (schemes for honest digests).** Let outputs have $\sigma$ bits, and let $x_v$ list the children's outputs and some symbols of an encoding of $S$. After $S'$ is sent, $V$ draws $q$ nodes, each the root or a child of another. It checks their supplied inputs from the root down, and compares their symbols with the encoding of $S'$. Suppose that, for all $S'\ne S$, the drawn symbols all agree with probability at most $\varepsilon_0$. Then an attacker with $T$ queries wins with probability at most $\varepsilon_0+(T+q)/2^{\sigma}$.

(a) *Tree.* Let any two encodings agree on at most a fraction $\rho_0$ of the leaves. Draw $t_0$ leaves in independent groups, where each group partitions the leaves into equal parts and draws one uniformly from each part. This gives $\varepsilon_0=\rho_0^{t_0}$.

(b) *Walk.* Take layers as in Lemma 7, with $n_0=a^{h_0}$, and with steps that are uniform over $D=a^{d_0}$ successors. Put one symbol of a Reed–Solomon code of rate at most $\rho_0$ at each of the $en_0$ vertices. A vertex hashes its symbol and the root of an $a$-ary tree over its successors, and one more $a$-ary tree covers the first layer. One walk gives $\varepsilon_0=(\nu+(1-\nu)\rho_0)^e$ with $q=h_0+e+(e-1)d_0$ calls. Its wiring is a typed path, and $N\le 3Den_0$.

*Proof.* Hand the attacker all $x_v$ and $y_v$. A query to $H_v$ at any other point returns $y_v$ with probability $2^{-\sigma}$. If no query does, then every checked input is honest, by induction from the root. For (a), the product of the densities of agreement in a group's parts is at most the corresponding power of their mean. Part (b) is Lemma 7. ∎

The proposition takes the object to be fixed before the attacker's queries, as in the link game, and the draw to be made once. If the draw is hashed from $S'$ and can be retried at each query, $\varepsilon_0$ becomes $(T+1)\varepsilon_0$. If the producer picks the object after querying, but still computes the digest correctly, the last term becomes $\binom{T+N+q}{2}/2^{\sigma}$, because every checked input is honest unless two points of one $H_v$ share an output. At $\sigma=256$ and our sizes, this term is below $T/2^{128}$ for $1\le T\le 2^{128}$. Proposition 2(a) of [the page on coupled short tags](../sets/coupled-short-tags.md) treats both changes at once, for trees.

### The asymptotic optimum

Theorem 1 approaches the factor 2 when the number of samples $M$ is nearly $N$, on a logarithmic scale. But the budget is shared among about $\lambda$ calls, and for objects of polynomial length that loss shows in the constant. On a single path we can win it back. Number the nodes so that children come after their parents. A path then moves only forwards, so $n$ pieces advance by at most $N/n$ nodes each on average, and each bottom is that much easier to guess.

**Theorem 5 (one path).** Let the wiring be parent-closed, with $\pi(i)=i-1$, and take $M$ as in Theorem 1. For every integer $c\ge 1$ and real $\vartheta>0$,

```math
\beta^{*}\le\lceil(q-1)/c\rceil\log(1/\vartheta+a^c/M)+\vartheta N\log\mathrm{e},
```

where $\mathrm{e}$ is Euler's number.

*Proof.* Make the calls $1,1+c,1+2c,\ldots$ and $q$ cores, and use the cover of Lemma 4. Number the nodes $1,\ldots,N$ as above, and let $\Delta_i\ge 1$ be the number of the bottom of piece $i$ minus that of its top. Then $\sum_i\Delta_i\le N$, and

```math
\log\frac{1}{s_i}\le\vartheta\Delta_i\log\mathrm{e}+\log\left(\frac{\mathrm{e}^{-\vartheta\Delta_i}}{\mu(B_i\mid v_i)}+\frac{1}{M\mu(P_i\mid v_i)}\right).
```

Given $v_i$, distinct bottoms have distinct $\Delta_i$, so the first fraction in the parentheses has mean at most $`\sum_{j\ge 1}\mathrm{e}^{-\vartheta j}\le 1/\vartheta`$. Finish as in Lemma 4. ∎

**Corollary 1 (the constant 2).** Fix $a\ge 2$, let $b=\Theta(\lambda)$ and $\ell\le k/2$, and require $`\beta^{*}\ge\lambda-o(\lambda)`$.

(i) If $k=\lambda^{\omega(1)}$ and $N=k^{1+o(1)}$, then every fixed wiring and every root-down verifier has $q\ge(2-o(1))\lambda/\alpha$.

(ii) If $k=\lambda^{\kappa_0}$ for a constant $\kappa_0>2$, and $N=(k/b)\lambda^{o(1)}$, then every fixed wiring and every root-down verifier has $q\ge(1+\frac{\kappa_0-2}{\kappa_0-1}-o(1))\lambda/\alpha$. Every parent-closed path has $q\ge(2-o(1))\lambda/\alpha$.

(iii) In both regimes, if $\log k=o(\lambda)$, then a walk reaches $\varepsilon_0\le 2^{-\lambda}$ with $(2+o(1))\lambda/\alpha$ calls and such an $N$.

*Proof.* We may assume that $q\le 2\lambda/\alpha$, and take $M=\lfloor K\alpha/(2\lambda)\rfloor=\Theta(k/\lambda^2)$, so that $f(0)\to 0$. In (i) we have $w\sim m\sim\log k$, where $m=\log M$, and Theorem 1 gives $\rho\le 1/2+o(1)$. In (ii) we have $w\sim(\kappa_0-1)\log\lambda$ and $m\sim(\kappa_0-2)\log\lambda$, which gives the first bound. For root-down verifiers, use Theorem 4 with $L=\lceil\sqrt{\log k}\rceil$. Then $m$ falls by $O(\sqrt{\log k})=o(m)$, and the added terms are $o(\lambda)$, because $q=O(\lambda)$ and $L\to\infty$.

For paths, take $\vartheta=\lambda/(N\log\lambda)$ and $c=\lfloor\log_a(M/\vartheta)\rfloor$ in Theorem 5. Then $\log(1/\vartheta)\sim m$ and $c\alpha\sim 2m$. Each piece costs at most $1+\log(1/\vartheta)$, and the last term is $o(\lambda)$. So $`\beta^{*}\le(1/2+o(1))q\alpha+o(\lambda)`$.

For (iii), embed the objects in $k'=\lceil k/b\rceil$ symbols of a field of size $2^b$. Take

```math
d_0=\lceil\sqrt{\log k}\rceil,\qquad\nu=2\sqrt{\ln(5k^2)/D},\qquad e=\lceil\lambda/\log(1/(2\nu))\rceil,
```

and let $n_0$ be the least power of $a$ with $en_0\ge k'/\nu$. For large $\lambda$, we have $e\le k'$ and $en_0\le ak'\sqrt{D}\le\min(k^2,2^b)$. So Lemma 8 applies, the code exists with $\rho_0\le\nu$, and $\varepsilon_0\le(2\nu)^e\le 2^{-\lambda}$. Since $\log(1/(2\nu))=d_0\alpha/2-O(\log\log k)\sim d_0\alpha/2$, there are $(2+o(1))\lambda/\alpha+O(\log k)$ calls. Finally, $N\le 3ak'D^{3/2}=(k/b)2^{O(\sqrt{\log k})}$. ∎

To read this as a statement about security, take the setting of (i), with $k\le 2^{o(\lambda)}$, completeness error $\gamma\le 1/2$ and a prover that makes $2^{o(\lambda)}$ queries. By Lemma 2(a), security $T/2^{\lambda}$ then forces $`\beta^{*}\ge\lambda-o(\lambda)`$. So for root-down verifiers of an honest digest, the optimum is $(2+o(1))\lambda/\alpha$ calls. The walk needs that honest digest, and gives no upper bound for folds against a malicious producer.

The limit is approached slowly, since every vertex pays for its own tree of successors. Even if we grant $\nu=2\sqrt{D-1}/D$ and $a-1$ symbols per vertex, Proposition 3(b) at the best $d_0$ [asks for](../../code/recursion/foreign-object-absorption/floors.py) 1,918, 710 and 446 calls for our set, at $a=2,3,4$ and $N=2^{17}$. At $N=2^{24}$ it asks for 484, 290 and 227. That is still more than the 415, 243 and 177 of much smaller trees.

Without a limit on $N$, the factor 2 disappears. One path in a tree of depth about $(\lambda+\log(k/b))/\alpha$ takes 141, 89 and 71 calls by Proposition 3(a), within 7 of the one-piece bound. That tree has $N\approx 2^{140}$, so its digest cannot be computed and Lemma 2 does not apply. But it shows that a much better bound on $`\beta^{*}`$ has to use the size of the graph.

## G. Parameters

Our object is a set of 8,192 elements of 255 bits, so $k=\log\binom{2^{255}}{8192}\approx 1{,}994{,}275$. We take $\gamma=0$ and $\ell=256$. The figures come from [floors.py](../../code/recursion/foreign-object-absorption/floors.py) and [tree_floors.py](../../code/recursion/foreign-object-absorption/tree_floors.py), which search the free parameters over grids. That can only weaken the bounds.

### Shapes

With 256-bit outputs, a 64-byte block holds two children, and a block with its chaining input holds three. A 128-byte block holds four, but it makes a wider call. In [our binary-field proof system](../zero-knowledge/hiding-binary-iop.md), a call of TurboSHAKE256 takes 1.6 times as long to prove as one of BLAKE3, and a call of BLAKE2b-256 takes 3.4 times as long.

Shorter outputs put more children in the same call. With 128 bits, the 64-byte block holds four, the block with its chaining input holds six (five beside a salt), and all 896 input bits of a BLAKE3 call hold seven. So for one and the same call, Theorem 1 gives 100 with three 256-bit children, and 70, 64 or 58 with five, six or seven short ones.

| Output bits $\sigma$ | $a$ | $b$ | $N$ | $K$ | Any verifier (Theorem 3) | One piece | Fixed wiring (Theorem 1) | Typed (Theorem 2) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 256 | 2 | 512 | $2^{17}$ | 3,894 | 127 | 134 | 156 | 200 |
| 256 | 3 | 768 | 88,573 | 2,596 | 81 | 85 | 100 | 118 |
| 256 | 4 | 1,024 | 87,381 | 1,947 | 65 | 68 | 79 | 89 |
| 128 | 4 | 512 | 87,381 | 3,894 | 66 | 68 | 83 | 93 |
| 128 | 5 | 768 | 97,656 | 2,596 | 57 | 59 | 70 | 76 |
| 128 | 6 | 768 | 55,987 | 2,596 | 51 | 53 | 64 | 64 |
| 128 | 7 | 896 | 137,257 | 2,225 | 47 | 49 | 58 | 58 |
| 384 | 2 | 768 | $2^{17}$ | 2,595 | 238 | 261 | 288 | 372 |
| 384 | 3 | 1,152 | 88,573 | 1,730 | 153 | 165 | 183 | 218 |

No row has grinding. The first seven have $\lambda=128$, and the last two have $\lambda=256$ and $\ell=384$. The 256-bit and 384-bit rows correspond to our [security profiles](../../conventions.md#security-bounds) P1 and P2. For Theorem 1 we take $E$ to be all calls, which in the first row gives $M=24$, $t=6.30$ and $\rho=0.820$. A typed verifier may choose its number $e$ of data calls, so we give the least $q$ at which some $e$ escapes Lemma 3(a) and Theorems 1 and 2, with $M=\lfloor K/e\rfloor$.

The smaller counts with 128-bit outputs come at a price. If the digest is just a 128-bit root, a producer who picks the object finds two objects with one root in about $2^{64}N$ queries, $2^{80}$ to $2^{81}$ for these rows. A 256-bit root and a 256-bit key hashed from the object repair this for a correctly computed digest, with four children per call and a last term of $T/2^{128}+T^2/2^{256}$ (Proposition 2(a) of [the page on coupled short tags](../sets/coupled-short-tags.md)). Even for an object fixed in advance, each node's oracle must be tied to its object by a salt, and to the tree's shape, the security profile and the node's position. If $n$ digests share the oracles, the last term of Proposition 3 becomes $n(T+q)/2^{\sigma}$. With $n=1$, and a retry of the challenge at each query, the bound is about $2T/2^{128}$.

Theorem 1's bound changes little with the details. In the first row, it falls from 156 to 150 at $N=2^{24}$, and to 142 at $N=2^{40}$. If the graph may depend on the object, Proposition 1 gives 155 with $2^{17}$ names, or 146 with $2^{256}$. If each call can take 104 more bits of data beside its slots, as a BLAKE3 call can, the bound is 155, though Theorem 2 no longer applies. Raising $\ell$ to 8,192, which lets the digest carry 32 evaluations, changes none of Theorem 1's first seven entries. Grinding helps the verifier more: 16 bits lower the first three to 138, 88 and 70, and 20 bits to 134, 85 and 68. If a challenge cannot be retried, Lemma 2(a) with $T_P=2N$ gives $\lambda'\approx 109$. The first three rows then have 109, 70 and 56 for any verifier, and 135, 87 and 69 with fixed wiring.

A smaller set saves few calls. At $a=2$, with $N=16n$ nodes for $n$ elements, fixed wiring needs 150, 133 and 129 calls for $n=4{,}096$, $1{,}024$ and $512$. For $n=256$ the budget is $K=123$, and the one-piece bound excludes every $q\le K$. So fixed wiring needs 124 calls for that set, and simply rehashing it takes 128.

The next table is for one input of a fold that meets the hypotheses of Proposition 2 with $\eta\le 2^{-11}$, as when each object has its own oracles. The vector has $2^{23}$ bits, and there are 24 bits of grinding. The budgets leave room for over 16,000 bits of prescribed evaluations in case (a). At $N=2^{24}$, Lemma 2(b) needs over $2^{37}$ nonces.

| $\sigma$ | $a$ | $b$ | $\lambda'$ | $K$ | $N$ | Any verifier | Fixed wiring | Typed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 256 | 2 | 512 | 104 | 16,350 | $2^{19}$; $2^{24}$ | 108 | 137; 131 | 171; 156 |
| 256 | 3 | 768 | 104 | 10,900 | $2^{18}$; $2^{23}$ | 69 | 88; 84 | 103; 96 |
| 128 | 6 | 768 | 104 | 10,900 | $2^{18}$; $2^{23}$ | 43 | 56; 53 | 60; 57 |
| 384 | 2 | 768 | 232 | 10,900 | $2^{24}$ | 231 | 276 | 330 |

### Trees

Encode the set with a Reed–Solomon code of dimension 8,192 and 256-bit symbols, and hash the codeword in a complete tree. Opening $t_0$ leaves as in Proposition 3(a) takes $\sum_j\min(a^j,t_0)$ calls, summed over the depths $j$. The top levels are hashed whole, and some paths select their parent with a multiplexer. For the lower bounds, we minimize $\sum_jr_j$ in Lemma 3 by branch and bound. Here are the first six shapes of this section's first table, at $\lambda=128$ with no grinding. The last three have 128-bit outputs, so their achieved counts are for an object fixed in advance.

| $a$ | $b$ | Height | Symbols per leaf | Needed by any verifier (Lemma 3(d)) | Needed with a fixed limit per depth (Lemma 3(c)) | Achieved for an honest digest | $t_0$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 512 | 16 | 2 | 343 | 367 | 415 | 32 |
| 3 | 768 | 10 | 3 | 200 | 213 | 243 | 29 |
| 4 | 1,024 | 8 | 4 | 147 | 155 | 177 | 26 |
| 4 | 512 | 8 | 2 | 182 | 192 | 213 | 32 |
| 5 | 768 | 7 | 3 | 136 | 144 | 166 | 27 |
| 6 | 768 | 6 | 3 | 136 | 142 | 167 | 32 |

So no verifier of these trees saves as much as a fifth of the calls of random paths. Clustered paths, as in Lemma 11 of [the page on coupled short tags](../sets/coupled-short-tags.md), save a little: with the same $t_0$ and $\varepsilon_0\le 2^{-128}$, they [take](../../code/recursion/foreign-object-absorption/floors.out) 404, 233, 170, 207, 155 and 153 calls.

A call that takes a chaining value beside its 512-bit block can shorten the binary tree. Keep its codeword of $2^{17}$ symbols, hash four symbols per leaf in two chained calls, and hash the 128 labels at depth 7 in a chain of 64. Then 32 paths take $32(2+8)+64=384$ calls in place of 415. At error $2^{-135}$, 34 paths take 404 in place of 437, and two calls for the transcript make the 406 of [the page on stored vectors](../short-proofs/stored-polynomial-oracle.md). Such calls have 768 input bits, like those of the ternary tree, which takes 243.

The achieved counts leave out three costs. The circuit must bind the challenge to $S'$. Hashing $S'$ for this would cost as much as rehashing the set, so the counts matter only inside a proof that commits to $S'$ anyway. The circuit must also evaluate the encoding of $S'$ at 64 to 104 symbols, which by Horner's rule is 0.5 to 0.9 million multiplications in a 256-bit field. And someone must vouch for the digest, either by rebuilding the tree outside the circuit, or by proving its $N\approx 10^5$ calls in the producer's circuit, against 4,096 to rehash the set.

### A five-input mode

A small change to the graph can do better than the binary tree. [Dodis, Khovratovich, Mouha and Nandi](https://eprint.iacr.org/2021/373) hash five inputs with three calls, each from 512 to 256 bits:

```math
T_5(m_1,\ldots,m_5)=h_3\big(h_1(m_1,m_2)\oplus m_5,\ h_2(m_3,m_4)\oplus m_5\big)\oplus m_5.
```

They open any one input with two calls, $h_3$ and one of $h_1$ and $h_2$. So two calls choose among five children, where a binary tree has four. Two such trees of height 7, joined by one call, have $N=2\cdot 3(5^7-1)/4+1=117{,}187$ and hold $2\cdot 5^7=156{,}250$ symbols. Opening 31 symbols gives $\varepsilon_0=(8191/156250)^{31}=2^{-131.9}$, and with the top two levels hashed whole it takes $1+6+30+310=347$ calls. That is below the 367 that the binary tree needs with a fixed limit per depth, and just above its 343 for any verifier. An opening path chooses alternately among two names and three. For fixed wirings made of such paths, Theorem 1 at $a=3$ and $b=512$ [gives](../../code/recursion/foreign-object-absorption/floors.py) 102.

For an object fixed in advance and one oracle per node, the last term of Proposition 3 becomes $(T'^2+2T')/2^{256}$, where $T'=T+q$. To see this, let $y$ be the honest output of one $T_5$. An opening passes if $`h_1(m'_1,m'_2)=u\oplus h_3(u,u')\oplus y`$, or the same with $h_2$ and $u'$. If both points are honest, then so is $`m'_5`$. Any other pair of points satisfies the equation with probability $2^{-256}$ when its last new point is answered, and there are at most $T'^2+2T'$ such pairs.

If the producer picks the object, Theorem 3 of Dodis et al. gives $(256T^3+9T^2)/2^{256}$ for one $T_5$, and $T^4/2^{256}$ for an unchecked root. These reach 1 near $T=2^{83}$ and $2^{64}$. Their better bounds for this opening rest on conjectures about the 3-XOR and 4-XOR problems for attackers charged for time, which our model does not charge. So the 347 calls are proved at 128 bits only for an object fixed in advance.

### Costs

We model each compression in a circuit as one oracle call, and our bounds count these. Batching the hashes, or proving them without committing to their traces, changes the price of a call and leaves the count alone.

For one price, take [our binary-field proof system](../zero-knowledge/hiding-binary-iop.md). A *merge proof* that verifies two child proofs proves 2,945 calls in 420 ms, and one with sixteen children proves 23,551 calls in 997 ms. That is 42 to 143 µs per call, as averages that include arithmetic, and about 1,470 calls per child in both cases. At these rates, we estimate 3.6 to 13 ms for the 84 to 88 calls that the table for folds gives at $a=3$ with fixed wiring.

[Our own fold](pinned-accumulation.md) is well above that bound, at 198 to 283 calls to open each input's tree. Sized to hold its own verifier, a step opens each tree in 403 calls and takes 1,022 to verify, with transcript hashing.

## H. Open problems

**Does some graph do much better than a tree at practical sizes?** At $a=3$ and $N\approx 10^5$, fixed wiring needs 100 calls. Our tree takes 243 for an honest digest, or 233 with clustered paths, and [loading a stored vector](../short-proofs/stored-polynomial-oracle.md) from an unchecked root takes 465, with binary paths, chained leaves and error $2^{-135}$. For a larger ternary tree, of 265,720 nodes, Proposition 2 of [the page on coupled short tags](../sets/coupled-short-tags.md) gives 201 calls for an honest digest and, with an explicit code, 238 for an unchecked root, both with clustered paths. At these sizes, the best schemes of bounded fan-in that we know are trees and tree modes such as $T_5$.

**Can the lower bounds be raised?** A better cut will not add much to Theorem 1, since the best cut of Lemma 4 on a single path gives only 161 and 103 at $a=2$ and $3$, against 156 and 100. Does an untyped wiring whose data fills whole slots need more than that? For root-down verifiers without fixed wiring, we have nothing above Theorem 3 at these sizes, except in trees.

**How good can a walk be?** Consider walks through layers in which all the nodes of a layer have the same number of parents and the same number of children. Against these, the attacker can guess many cores in each layer, where Lemma 4 guesses one. We conjecture that, for typed walks at $a=3$ and the sizes of Section G, such covers give a lower bound strictly between the 118 of Theorem 2 and the tree's 243. We expect a smaller one if data may also sit in input bits beside the slots. The evidence is a [heuristic search](../../code/recursion/foreign-object-absorption/layered_walks.c) that estimates the value of these covers for 300 random shapes of each kind. The best walks that it found need about 196 and 177 calls to resist them.

**Is Theorem 1 asymptotically tight for larger graphs,** with $N=k^{\kappa_1}$ for a constant $\kappa_1>1$?

**Is $\eta$ small when a fold's objects share oracles?** Here is a sketch of why it should be. A set of $K$ nodes has a boundary of at most $aK$, and planting changes two points at each of those. Suppose that each of $n$ other objects is a combination of degree at most $D$ in a fresh challenge from a field $\mathbb{E}$, and is not constant on any data node. To ask a changed point, it should need either an unlucky challenge or a collision on the way up. In a tree of height $h$, this suggests $\eta\approx 2aKn(D/|\mathbb{E}|+h2^{-\sigma})$. Over a 128-bit field, at the sizes of Section G and for tens of objects combined at low degree, that is far below the $2^{-11}$ that suffices.

**Do the bounds survive in other models?** We have not covered one oracle shared by all nodes, digests that share nodes as tries do, or honest parties that are quantum.

## I. Tests

The [scripts](../../code/recursion/foreign-object-absorption) check exhaustively, on random graphs of four nodes, that planting keeps the root and leaves the object and oracles uniform, both in Lemma 1 and in Proposition 1. They also test Lemma 4 on small branching wirings with skewed distributions, and the cut of Lemma 5 on random wirings and by hill climbing at full size. They find no violation.

## J. Related work

Planting follows a known pattern. In [Barak and Mahmoody's](https://eprint.iacr.org/2008/033) lower bound for signatures, the attacker samples a consistent transcript, and wins if the verifier misses the points that changed. Their [bound for key agreement](https://eprint.iacr.org/2008/032) also resamples from a posterior. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) use a later verifier that misses reprogrammed points in their barrier to incrementally verifiable computation from random oracles.

One might hope to replace the verifier's calls by a succinct proof that they were made, but [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that computations which query a random oracle have no succinct arguments in general. [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) give barriers to succinct arguments whose verifiers make few oracle queries. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) bound the length of succinct arguments and, in their Theorem 1.3, of subvector commitments. Those results are asymptotic. By fixing one task and a class of graphs, we get concrete counts.

Closest in that respect are [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889), who give a concrete lower bound on the verifier's calls in hash-chain signatures. The calls needed to hash a whole message are studied by the authors of $T_5$, by [Andreeva, Bhattacharyya and Roy](https://eprint.iacr.org/2021/573), and by [Chakraborty and Nandi](https://eprint.iacr.org/2024/1095). [Tamassia and Triandopoulos](https://doi.org/10.1007/11523468_13) bound the costs of hash graphs, [Mizrahi, Koren, Rottenstreich and Cassuto](https://eprint.iacr.org/2024/1451) those of joint Merkle proofs for several leaves, and [Naor and Rothblum](https://eprint.iacr.org/2006/091) those of checking memory with a private fingerprint. The proofs of sequential work of [Mahmoody, Moran and Vadhan](https://eprint.iacr.org/2011/553) and the proofs of space of [Ren and Devadas](https://eprint.iacr.org/2016/333) also label graphs by hashing, with other goals. Our covers are close to lower bounds on dispersers and samplers.

Among these notes, Theorem 3 of [the page on short-digest Merkle trees](../sets/short-digest-merkle-trees.md) counts the digests sent in an opening, where we count calls. Theorem 2 and Corollary 3 of [the page on stored vectors](../short-proofs/stored-polynomial-oracle.md) are the counterparts of Lemma 3(c, d) for linear data.
