# Extracting every leaf from a tree of lattice folds

In [Tachyon](../../01-tachyon.md), each wallet proves its own payment, and recursion over elliptic curves folds many such proofs into one. Lattice commitments can be folded too. A wallet would *release* its proof to aggregators, who fold it with others in a tree, and a hash-based *final proof* would close the top. If validators accept that final proof, can we show that somebody knew a witness for every leaf?

Usually this is assumed. Each node of the tree recomputes its children's Fiat–Shamir challenges in a circuit, and a hash that a circuit computes is no longer a random oracle (see [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728), and [Chapter 7](../../07-recursion.md)). Here, each node instead leaves a short digest of its messages on chain for each round, and validators derive every challenge from those digests themselves. The oracle stays outside every circuit, so an extractor can rewind the prover and change its answers.

We prove that such an extractor recovers a witness for every leaf, in trees of bounded depth and against classical attackers (Theorem 1). The theorem holds for any fold that meets six conditions. It assumes Module-SIS or a similar problem, a hash that resists collisions and multicollisions, and a final proof whose own witness can be extracted without rewinding. Its main tool is a lemma on *races*, which lets short digests stand for the prover's messages. A *reference fold* made of standard parts shows that the conditions can be met, for every NP relation. It hides nothing from the aggregators, and finding an efficient, hiding fold that fits is an open problem.

## Rewinding one fold

Take two short vectors $W_1$ and $W_2$, which we call *columns*, and a public matrix $A$. The prover sends the commitments $U_1=AW_1$ and $U_2=AW_2$, and receives a pair of small challenges $(c_1,c_2)$. Its two claims now become one: that it knows a short *opening* $z$ with $Az=c_1U_1+c_2U_2$. An honest prover has $z=c_1W_1+c_2W_2$. A parent node commits to the digits of $z$ as columns of its own, and folds again. At the top of the tree, the final proof shows knowledge of the last opening.

To undo a fold, rewind the prover to the oracle query that gave the challenges. Keep $c_2$, draw a fresh $`c'_1`$, and let the prover run again. If it succeeds with the same commitments and an opening $z'$, then

```math
A(z-z')=(c_1-c'_1)\,U_1.
```

The challenges come from a set whose nonzero differences are invertible, so the extractor takes $`(z-z')/(c_1-c'_1)`$ as the first column. This quotient need not be short, but its numerator and denominator are. Given two different quotients for one commitment, cross-multiplying and subtracting would give a short nonzero vector in the kernel of $A$, which solves Module-SIS. Earlier rounds of the fold, such as a sumcheck, show that the columns satisfy whatever is claimed of them.

Rewinding is cheaper than it looks. Suppose that a query goes on to be used in an accepted proof with probability $\alpha$. It takes $1/\alpha$ reruns on average to see it used again, but we need those reruns only with probability $\alpha$. So a column costs at most one rerun per query on average, however many proofs are accepted.

Much the same holds in a deeper tree. Each successful rerun needs its own opening $z'$, which means rewinding the level above inside that rerun. But reruns that do not use the query need no opening, and on average the rest cost no more than finding $z$ did. So each level multiplies the cost by roughly the number of columns in a node, and the total stays linear in the number of queries.

## Rewinding behind a digest

Our oracle never sees $U_1$ and $U_2$. It sees only a digest of the node's messages so far. The messages stay off chain, so it falls to a proof to check that they match the digest. A circuit therefore computes the digest's hash, and we cannot treat that hash as a second random oracle and read the messages from its queries. We can assume only concrete properties of it, such as collision resistance.

So a rerun might come back with different commitments under the same digest. That is a collision, and the usual reduction would stop there. But $2^{64}$ queries can mean $2^{64}$ reruns of $2^{64}$ steps each, which is time enough to find a collision in a 32-byte digest by brute force. That argument says nothing beyond about 64 bits. Nor can the extractor simply wait for the same commitments to return. Waiting costs one rerun per query for every message that the prover might put under the digest, and there could be very many.

Instead, the extractor runs a *race*. It reruns until either the same messages return or $K$ others have appeared under the same digest. In the second case it holds a $(K+1)$-collision. For $K=31$ and an ideal hash with a 32-byte digest, finding one takes over $2^{251}$ hashes, against $2^{128}$ for a plain collision. We assume that our hash does as well. Because of Joux's multicollisions for iterated hashes, that needs an internal state about twice as wide as the digest (Section F).

And the race is short. Whatever the reruns show, only the first $K$ distinct messages to appear could have won it. It follows that a race costs at most $K$ reruns per query on average (Lemma 1). With such a hash, and for that factor of 31, a leaf can use 32-byte digests in place of 64-byte ones. Plain collisions need only be hard to find in the time of a single run.

## What the theorem gives

Theorem 1, in Section D, covers a whole history of the chain. Nodes may be shared between trees, accepted more than once, or *cut*, that is, dropped from a tree before its final proof is made. Let the history take time $T$ and make $Q$ oracle queries, counting the attacker, the honest parties and the extraction of every final proof. If the folds meet six conditions, F0–F5 of Section A, the extractor takes expected time at most $(1+\Phi_0Q)T$, and the theorem bounds the probability that it misses the witness of any accepted leaf. The rewinding shows in that bound as the term

```math
2\sqrt{\frac{fQT}{\mathcal{W}_{\mathrm{lat}}}},
```

where $`\mathcal{W}_{\mathrm{lat}}`$ is the work needed to solve Module-SIS, and as a similar term for the hash. The constants $\Phi_0$ and $f$ count reruns per query. They do not depend on how many leaves are accepted. They do grow linearly with the number of leaves that one tree may hold, and exponentially with its depth.

So the product $QT$ halves the bits of the lattice problem, and $f$ takes off some more. *Grinding*, a proof of work on the challenges, leaves fewer queries worth rewinding and wins part of that back. Going on from witnesses to *supply integrity*, the guarantee that no value is created, takes a further hypothesis about the ledger (Corollary 2), and the same halving then applies to the ledger's own hashes. Section G evaluates the bounds for the reference fold. They are lower than those for handing bare witnesses to the final proof, which is why a useful fold has to hide its leaves.

## Related work

A close relative is [Chen's](https://eprint.iacr.org/2025/1905) Symphony, which turns a lattice fold into a SNARK with no Fiat–Shamir hash in its circuits. It derives the challenges from straight-line extractable commitments to the prover's messages, where we use digests under a concrete hash. Verifiers also derive some or all of the challenges themselves in the half-aggregated signatures of [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350), the recursion of [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072), and the fold trees of [Boyar and Erfurth](https://eprint.iacr.org/2024/1530) and of [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/1553). For lattice folding itself, see Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247), and [Nguyen and Setty's](https://eprint.iacr.org/2025/294) Neo.

Changing one challenge coordinate at a time is the coordinate-wise special soundness of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846). [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) show that Fiat–Shamir loses only a factor linear in $Q$ on multi-round special-sound protocols, and [Aardal et al.](https://eprint.iacr.org/2024/311) carry such an analysis to the lattice argument [LaBRADOR](https://eprint.iacr.org/2022/1341). Extraction from many proofs is studied by [Bernhard, Pereira and Warinschi](https://eprint.iacr.org/2016/771), [Bernhard, Fischlin and Warinschi](https://eprint.iacr.org/2015/648) and, for proof-carrying data, [Bünz et al.](https://eprint.iacr.org/2020/1618) The idea that a multicollision-resistant hash binds a prover to a short list is developed by [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and by [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488).

In these notes, the same digests, lists and grinding also [aggregate hash-based proofs](native-challenge-aggregation.md). [Keeping one symbol per merge](kept-symbol-merge-node.md) uses races to aim at a cost polynomial in the depth. [The sieve cascade](sieve-cascade-extraction.md) adds no bytes per payment, but gives up merging and extracts only the wallets' proofs.

## A. The model

We describe a fold only by what the extractor needs from it. The reference fold of Section E is the example to keep in mind, and Section F gives the reasons for several of the finer choices.

### Work factors

Public parameters $pp$, which are the matrices and a key for each concrete hash, are sampled first. Every machine below gets $pp$ as input, without the randomness that sampled it. If the matrices are outputs of an oracle at fixed points, the reduction programs those points at setup.

A search problem on $pp$ has *work factor* $\mathcal{W}$ if every algorithm of strict (worst-case) time $t$ solves it with probability at most $t/\mathcal{W}$. If a solution of any of several problems counts, their union has $`1/\mathcal{W}=\sum_i1/\mathcal{W}_i`$. We fix one problem, the *lattice problem*, with work factor $`\mathcal{W}_{\mathrm{lat}}`$. From here on, a *solution* is an answer to that problem.

### Types and nodes

Every node has a *type* $\iota$, which gives the shape of its protocol. Consensus fixes a finite table of types. A type has a *level* $`\ell(\iota)\in\{0,\ldots,L\}`$. Nodes of level 0 are *leaves*, and the others are *merges*. It also has a number of rounds $R\ge 0$. Only a leaf may have $R=0$, and such a leaf simply hands on its witness. A type with $R\ge 1$ fixes the following as well. We leave the index $\iota$ off these values unless it is needed.

- For each round $k\le R$, it has a finite challenge set $P_k$, a race limit $K_k\ge 1$, and a number $g_k\ge 0$ of *work bits*, which the prover must grind to zero.
- It has $r\ge 1$ *columns*. The last challenge has one coordinate for each, so $P_R=C^r$. The set $C$ is partitioned into *classes*, each of density at most $\mu$, and opening a column will take two challenges from different classes. In the reference fold, each class is a single challenge.
- It has $r'\ge 0$ *read items*. These are committed values that are not folded, and so can be read from a single opening. Columns and read items together are the *items*. Item $j$ is committed by its *binding round* $`b(j)\in\{1,\ldots,R\}`$.
- It has $n\ge 1$ *slots*, with pairwise disjoint sets of columns $J(1),\ldots,J(n)$. Each slot of a merge takes one child. A leaf has one slot, and $J(1)$ is the set of all its columns.
- Its digests are either *proof-checked*, by the final proof, or *output-checked*, as part of the claim that the node passes up.

Lemmas 4(c) and 6 need each oracle query to have one meaning, so a type is never reused with another. An instantiation must therefore let $\iota$ contain a digest of $pp$, the relation, all the values above, the child types and the chain identifier. It must also put a digest of the table in the tag of the final proof's oracle.

A *node* is a tuple $v=(\iota,x,d,\rho,m,\mathsf{vis})$. It has a type $\iota$ and a statement $x$. In round $k$ it has a message $m_k$, a digest $d_k$ and a challenge $\rho_k\in P_k$. The *visible data* $\mathsf{vis}$ is anything else that the final proof is to see. Messages and $\mathsf{vis}$ are strings. We write the last challenge as $\rho_R=c=(c_1,\ldots,c_r)$, and $`c_{-j}`$ for $c$ without coordinate $j$. A leaf type has an efficient relation $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};\mathsf{w})`$, and our goal is to extract the witness $\mathsf{w}$.

Validators know only the node's *record* $(\iota,x,d,\rho)$. In round $k$, the oracle sees the node's *query* $y_k(v)=(\iota,x,d_1,\ldots,d_k)$. Behind that query lies the *prefix* $\tau_k(v)=(m_1,\ldots,m_k)$.

### Digests

For each type and round, an efficient, oracle-free predicate $`\mathrm{Hs}_k(y_k,\tau_k)`$ says that a prefix matches a query. The main example is $d_k=H(\iota,k,m_1,\ldots,m_k)$, for a concrete hash $H$ and an injective encoding. We write $\mathrm{Hs}(v)$ if $`\mathrm{Hs}_k(y_k(v),\tau_k(v))`$ holds for all $k$.

A *conflict* is a round-$`k`$ query $y$ together with $K_k+1$ distinct prefixes $\tau$ that satisfy $`\mathrm{Hs}_k(y,\tau)`$. Finding one has work factor $`\mathcal{W}_{\mathrm{cf}}`$. If $\mathrm{Hs}$ passes through a lattice hash, short kernel vectors give conflicts too, and $`\mathcal{W}_{\mathrm{cf}}`$ must account for them. Round $k$ is *clear* if no query has two matching prefixes, as when $`\mathrm{Hs}_k`$ says that $d_i=m_i$ for all $i\le k$. A clear round has $K_k=1$.

### Output claims

A fold settles part of its statement with checks on its messages, and passes the rest up the tree as a claim. In the two-column fold above, that claim was $c_1U_1+c_2U_2$. In general, the *output claim* $h(v)$ is an efficient function of $v$ from which $\iota$, $x$, $d$ and $\mathsf{vis}$ can be read, and also $m$ if the type is output-checked. The following are efficient and make no oracle query:

- $\mathrm{Vis}(v)$ is the check on the node itself, such as the verifier's side of a sumcheck.
- $\mathrm{Out}(h;o)$ is the *output relation*, between a claim $h$ and a hidden *opening* $o$.
- $`\mathrm{Slot}_i(v)`$, for a merge, is the claim that it has taken into slot $i$. It is a function of $(\iota,x,m)$.

A pair $(v,o)$ is *valid* if $\mathrm{Hs}(v)$, $\mathrm{Vis}(v)$ and $\mathrm{Out}(h(v);o)$ all hold. For $R=0$ a node is just $(\iota,x,\mathsf{vis})$. It is its own claim, $\mathrm{Hs}$ is true, and $\mathrm{Out}(v;o)$ is $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};o)`$.

### What a fold must satisfy

Rewinding is meant to produce two nodes that differ in one challenge coordinate. We call $v$ and $v'$ *$`j`$-neighbors* if they agree in $`\iota,x,d,m,\rho_1,\ldots,\rho_{R-1}`$ and $`c_{-j}`$, and $c_j$ and $`c'_j`$ lie in different classes.

The value that the extractor finds for an item is a *view* $W$. It comes with a *certificate*, the evidence that ties it to the commitment. In the two-column fold, the view was $`(z-z')/(c_1-c'_1)`$, and the certificate was the short numerator and denominator. Formally, a predicate $`\mathrm{Cert}_j(\iota,x,\tau_{b(j)};W,\mathsf{cert})`$ says that $W$ is *certified under* $`(\iota,x,\tau_{b(j)})`$ as a view of item $j$.

A type with $R\ge 1$ must have these predicates, and efficient deterministic algorithms $`\mathrm{Read}_j`$, $`\mathrm{Open}_j`$, $`\mathrm{Bind}_j`$ and $`\mathrm{Up}_i`$, that meet the six conditions below for every $pp$. The heart of them is F1 to F3: items can be opened, they cannot feasibly be opened in two ways, and if the opened items are wrong then some challenge was unlucky. Only $`\mathrm{Bind}_j`$ reads certificates. Everything else, including equality of views, uses $W$ alone.

- **F0 (lift).** $`\mathrm{Up}_i`$ takes $v$, views of the columns in $J(i)$ and views of the read items. It returns $\bot$ or a value $o'$. At a merge, $o'$ opens the child's claim: $`\mathrm{Out}(\mathrm{Slot}_i(v);o')`$. At a leaf, it is a witness: $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};o')`$.
- **F1 (open).** If $(v,o)$ is valid and $j$ is a read item, $`\mathrm{Read}_j(v,o)`$ is a view certified under $`(\iota,x,\tau_{b(j)}(v))`$. If $(v,o)$ and $(v',o')$ are valid and $v,v'$ are $j$-neighbors, $`\mathrm{Open}_j(v,o,v',o')`$ is either a solution or a view of column $j$ certified under $`(\iota,x,\tau_{b(j)}(v))`$.
- **F2 (bind).** From two different views of item $j$, and their certificates under the same $`(\iota,x,\tau_{b(j)})`$, $`\mathrm{Bind}_j`$ computes a solution.
- **F3 (bad challenges).** An *opening family* of a valid pair $(v,o)$ has one view $W_j$ of each item, obtained as in F1. That is, $W_j$ is $`\mathrm{Read}_j(v,o)`$ for a read item, and for a column it is the view $`\mathrm{Open}_j(v,o,v',o')`$ for some valid $(v',o')$ with $v'$ a $j$-neighbor. Each round has a set $`\mathrm{Bad}_k\subseteq P_k`$, which is a function, not necessarily efficient, of what precedes its challenge: $`(\iota,x,\tau_k,\rho_1,\ldots,\rho_{k-1},(W_j)_{b(j)\le k})`$. Its density is at most $\varepsilon_k$ at every argument. If $(W_j)$ is an opening family of $(v,o)$ and $`\mathrm{Up}_i(v,W)=\bot`$ for some slot $i$, then $`\rho_k\in\mathrm{Bad}_k`$ for some $k$.
- **F4 (visible data).** There is a function $\psi$ such that every valid $(v,o)$ has $\mathsf{vis}=\psi(\iota,x,m,\text{views of the read items})$.
- **F5 (hash).** If the type is output-checked, $\mathrm{Out}(h(v);o)$ implies $\mathrm{Hs}(v)$.

### Blocks and the final proof

Challenges come from a random oracle $G$, which maps a query $y_k$ to $g_k$ uniform work bits and an independent uniform $\rho_k\in P_k$. The final proof uses an independent random oracle $G_S$, under a separate tag.

A block lists the type, statement and digests of each of its *active* nodes, and carries one final proof $\pi$. Validators check that each leaf has the type that consensus assigns to its statement, $\mathrm{type}(x)$, and that each merge has an empty statement. They query $G$ at every $y_k$ and check that the work bits are zero. This gives them the set $X$ of records. They apply any further public test, and verify $\pi$ on $X$. A statement takes effect only through a leaf record in $X$, and a repeated record has no second effect.

The final proof is a non-interactive argument for the *final relation*. A witness for $X$ has one node for each record, with that record, and marks each node as *top* or *inner*. It gives an opening $o$ for each top node, and a parent and slot $(p,i)$ for each inner node. The relation requires:

- $\mathrm{Vis}(v)$ for every node, and $\mathrm{Hs}(v)$ for every node of a proof-checked type;
- $\mathrm{Out}(h(v);o)$ for every top node;
- for every inner node $v$, that $p$ is an active node of level $\ell(v)+1$ with $`\mathrm{Slot}_i(p)=h(v)`$.

It may have *extra clauses*, which read only $X$ and the visible data of active leaves. A check that relates the visible data of different leaves belongs here, since no type has a clause across its slots. A slot that no active node names is unconstrained and feeds no clause, which is what allows a cut. The relation queries neither $G$ nor $G_S$.

We assume that the final proof has a *straight-line* extractor $E_S$. Without rewinding, it computes a candidate witness from $X$, $\pi$ and the log of queries to $G_S$ at the time of acceptance. When we speak of an active node's messages or visible data, we mean those in this witness.

### Runs and fork points

A *run* $\omega$ is one execution of a single machine that takes $pp$ as input, has access to $G$, and simulates everything else: the attacker, all honest parties, the validators, $G_S$ and $E_S$. It has no other external oracle, and nothing in it uses a witness extracted by rewinding. Let $`Q_{\iota}`$ be its expected number of queries to $G$ with type $\iota$, and let $`\sum_{\iota}Q_{\iota}\le Q`$.

A *wrapper* around $G$ answers repeated queries from a table, and asks $`y_1,\ldots,y_{k-1}`$ before $y_k$. This does not change the distribution of the run. Each query causes at most one fresh query per round, so the expected number $`q_{\iota,k}`$ of fresh round-$`k`$ queries of type $\iota$ is at most $`Q_{\iota}`$.

All randomness is drawn lazily from finite sets, so a run is a path in a finite probability tree whose first branching is $pp$. The places to which we rewind are vertices of this tree. A *fork point* $s$ of kind $(\iota,k)$ is a vertex at which a fresh round-$`k`$ query $y(s)$ of type $\iota$ has received all-zero work bits, and $\rho_k$ is not yet drawn. Write $\Pr[s]$ for the probability that the run passes $s$. Then the expected number of such points on a run is

```math
\sum_{s\text{ of kind }(\iota,k)}\Pr[s]=2^{-g_k}q_{\iota,k}\le 2^{-g_k}Q_{\iota}.\qquad(1)
```

Every rerun will be charged to a fork point, so this is how work bits reduce their number.

Two things can go wrong before any rewinding. Take the final proofs that validators accept, in order. The run *stops* at the first one whose candidate witness fails the final relation, which happens with total probability $\kappa$. It also stops at the first one after which two of the nodes active so far *clash*, which happens with probability $\delta$. Nodes $v$ and $v'$ clash if, for some $k$, they have $y_k(v)=y_k(v')$ and both satisfy $`\mathrm{Hs}_k`$, but $\tau_k(v)\ne\tau_k(v')$. For a plain hash, that is a collision found in the time of one run.

A node is *accepted* if it is active in a final proof before the stop. It may be active in many, under different parents, and we always go by the first. There it is either top, with an opening $o_S(v)$, or inner, with a parent and slot $\mathrm{par}(v)=(p,i)$. The parent $p$ is accepted too. So following $\mathrm{par}$ gives each accepted node a *path* of increasing level, which ends at a node without $\mathrm{par}$. An accepted node with $R\ge 1$ has a fork point on the run for each round, and these points $s_1(v),\ldots,s_R(v)$ occur in that order.

The model leaves some things out. A parent is exactly one level above its child, and nothing is extracted for a child that has no record on chain. No clause relates the hidden witnesses of different leaves, and a cut after the final proof is made needs a new final proof. Nor do we cover signers outside the run, or leaves made by a zero-knowledge simulator. For one path and no work bits, [the page on absorbing released proofs](release-then-absorb.md) treats simulated leaves off that path, by part (d) of its forking theorem and Theorem 23.

### The nodes that the extractor needs

A *selector* is an efficient function of the run that outputs a list of accepted leaves, the *targets*. The selector "all" outputs every accepted leaf. To reach a target, the extractor must open every node on its path.

Two kinds of node would get in its way. One is a node that fails $\mathrm{Hs}$, which the final relation does not rule out for an output-checked type. The other arises because the digests do not cover $\mathsf{vis}$: two nodes with $R\ge 1$ are *twins* if they agree in $(\iota,x,m)$ and differ in $\mathsf{vis}$. We set aside the first node of either kind that we meet. Lemma 6 uses F4 and F5 to account for it.

The list $\mathrm{Need}(\omega)$ of *needed* nodes is built by going through the targets in order, and along each path from its top end down. Skip a node that is already in $\mathrm{Need}$. If a node fails $\mathrm{Hs}$ or is a twin of a node in $\mathrm{Need}$, call it $v^{+}$ and end the whole list there. Otherwise add it. Put $`\mathrm{Need}^{+}=\mathrm{Need}\cup\{v^{+}\}`$, or just $\mathrm{Need}$ if there is no $v^{+}$. If a node of $\mathrm{Need}^{+}$ has a parent, that parent is in $\mathrm{Need}$.

A slot $(p,i)$ is *needed* if it is $\mathrm{par}(v)$ for some $v\in\mathrm{Need}^{+}$, or if $p$ is a needed leaf. The *flag* $\phi_j(p)$ is 1 if column $j$ lies in a needed slot of $p$, and 0 otherwise. A fork point $s$ of round $k$ is *used* if $s=s_k(v)$ for some $v\in\mathrm{Need}$, and we then say that $v$ passes *through* $s$. All of this is a function of the run alone.

### Time and constants

$T$ is a strict bound on the time of one run, together with our bookkeeping on it. That includes the wrapper, $E_S$, the computation of $\mathrm{Need}$, and $\max_kK_k$ comparisons of prefixes. It also includes two evaluations of each of $\mathrm{Read}$, $\mathrm{Open}$, $\mathrm{Bind}$ and $\mathrm{Up}$ per item or slot of each accepted node, with the comparisons of their views. A run conditioned on passing $s$ can be sampled in time $T$, by replaying the randomness up to $s$.

The attacker chooses the worst shape that consensus admits, so the maxima below run over all types that can occur in $\mathrm{Need}^{+}$. Let $r_l$, $`r'_l`$ and $w_l$ be the largest $r$, $r'$ and $|J(i)|$ at level $l$, with $r_l\ge 1$ and $w_0=r_0$. Let $\chi_l$ be the number of values that a flag can take: $\chi_0=1$, and $\chi_l=2$ for $l\ge 1$.

Let $\sigma_l\ge 1$ bound the number of needed slots of a level-$`l`$ node in any run, so that $\sigma_0=1$. If nodes of level $l\ge 1$ have at most $n_l$ slots, we take $\sigma_l=n_l$ for the selector "all". With only $t$ targets, $\min(t,n_l)$ will do, because each needed slot lies on the path of a target.

The unit of cost is $a_k=2^{-g_k}K_k$: a fraction $2^{-g_k}$ of fresh queries become fork points, and a race at one takes at most $K_k$ reruns on average. The extractor's reruns per query are counted from the top level down:

```math
\Phi_{L+1}=0,\qquad\Phi_l=\max\Big(\sigma_l(w_l+1)\Phi_{l+1},\ \max_{\ell(\iota)=l}a_Rr\Big).
```

The second branch pays for a node's own races, one per column. The first pays for the level above, which must supply $w_l+1$ openings for each needed slot: one of the node, and one of a neighbor for each column. We take a maximum and not a sum because the levels share the same $Q$ queries.

For the selector "all", with $L\ge 1$ and a top type that has $r=n_Lw_L$, following the first branch up to the top gives

```math
\Phi_0\ge(r_0+1)\prod_{0<l<L}n_l(w_l+1)\cdot a_Rn_Lw_L.
```

This is linear in the *leaf capacity* $\prod_ln_l$. With the parameters of Section G and no work bits, it is 36 times the capacity of 1,024 at one level of merges, and 270 times the capacity of 8,192 at two.

The reductions rerun more than the extractor does. The one that looks for a solution makes at most $f$ reruns per query on average, and the one that looks for a conflict makes $f_h$ (Lemma 5):

```math
f=\sum_{l=0}^L\max\Big((4r_l+2r'_l)\Phi_{l+1},\ \max_{\ell(\iota)=l}\Big[2\chi_lra_R+\sum_ja_{b(j)}\Big]\Big),\qquad f_h=f+\max_{\iota}\sum_{k\text{ not clear}}a_k.
```

Here $j$ runs over all items of the type. Last, each query may bring a bad challenge, or a rerun whose challenge falls in the same class as the original. The error per query from these two is (Lemma 6)

```math
\varepsilon^{*}=\max_{\iota}\Big[\sum_ka_k\varepsilon_k+\chi_{\ell(\iota)}r\mu a_R\Big].
```

Types with $R=0$ contribute 0 to each maximum over $\iota$ in these formulas.

## B. The race lemma

This section is pure probability. Let $Z_1,Z_2,\ldots$ be independent, identically distributed *trials*. Each trial shows nothing, or a pair $(\tau,e)$ of a value $\tau$ from a finite set and a bit $e$. In our use a trial is a rerun, the value is the prefix that it puts behind the query, and the bit says whether it also yields the opening or view that we want.

The *race* for $\tau$ reads trials until one of two things happens. If a trial shows $(\tau,1)$, the race *ends own*. If $K$ distinct values other than $\tau$ have been shown, it *ends crowded*. For example, let $K=2$, and let the trials show $a,a,b,c,\ldots$, all with bit 1. The races for $a$ and $b$ end own, at the first and third trials. The race for any other value ends crowded at the third trial, however the sequence goes on.

Let $`\alpha_{\tau}=\Pr[Z\text{ shows }(\tau,1)]`$. Races are run, and sums are taken, only for $\tau$ with $`\alpha_{\tau}>0`$, though other values may still be shown. Let $`N_{\tau}`$ be the number of trials that the race for $\tau$ reads, and $`\mathrm{own}_{\tau}`$ the event that it ends own. We enter this race only on an event $`\mathcal{E}_{\tau}`$, which is independent of the trials. For us, that will mean that the original run, read as a trial, showed $(\tau,1)$.

**Lemma 1 (race).** $`\sum_{\tau}\Pr[\mathrm{own}_{\tau}]\le K`$. Moreover:

- (a) If $`\Pr[\mathcal{E}_{\tau}]\le\alpha_{\tau}`$ for all $\tau$, the expected number of trials read is $`\sum_{\tau}\mathbb{E}[1_{\mathcal{E}_{\tau}}N_{\tau}]\le K`$.
- (b) If $`\Pr[\mathcal{E}_{\tau}]\le\epsilon`$ for all $\tau$, then $`\sum_{\tau}\Pr[\mathcal{E}_{\tau}\wedge\mathrm{own}_{\tau}]\le K\epsilon`$.
- (c) Let each trial also carry a class $n$, and let $`\mathcal{E}_{\tau}`$ split into events $`\mathcal{E}_{\tau,n}`$, each of probability at most $\mu$ and independent of the trials. The total probability that a race is entered and ends own on a trial of the entry's class is at most $K\mu$.
- (d) Let $`\Pr[\mathcal{E}_{\tau}]\le\alpha_{\tau}`$ for all $\tau$, and let the race for $\tau$, if entered, pay $X(Z)\ge 0$ on each of its trials that shows the value $\tau$. The expected total payment is at most $`\mathbb{E}[X(Z)\,1(Z\text{ shows a value})]`$.

Parts (a) and (d) will bound the extractor's time, and (b) and (c) its error. Part (d) pays for the rewinding that is nested inside trials. It has no factor $K$, which is why that factor does not compound with depth.

*Proof.* Run all the races on one sequence of trials. If the race for $\tau$ ends own, then fewer than $K$ other values were shown before it ended, so $\tau$ is among the first $K$ distinct values shown. Hence at most $K$ races end own on every sequence, and taking expectations gives the first bound.

Whether a race reads trial $i$ depends only on $`Z_1,\ldots,Z_{i-1}`$. So for every function $Y\ge 0$ of a trial, monotone convergence gives Wald's identity:

```math
\mathbb{E}\sum_{i\le N_{\tau}}Y(Z_i)=\sum_i\Pr[N_{\tau}\ge i]\,\mathbb{E}Y=\mathbb{E}[N_{\tau}]\,\mathbb{E}Y.
```

When $Y$ is the indicator of $(\tau,1)$, the left side is $`\Pr[\mathrm{own}_{\tau}]`$. So $`\alpha_{\tau}\mathbb{E}[N_{\tau}]=\Pr[\mathrm{own}_{\tau}]\le 1`$, and the race ends with probability 1.

(a) By independence, the sum is $`\sum_{\tau}\Pr[\mathcal{E}_{\tau}]\,\mathbb{E}[N_{\tau}]\le\sum_{\tau}\Pr[\mathrm{own}_{\tau}]\le K`$.

(b) The sum is $`\sum_{\tau}\Pr[\mathcal{E}_{\tau}]\Pr[\mathrm{own}_{\tau}]\le K\epsilon`$.

(c) The probability is at most $`\sum_{\tau}\sum_n\Pr[\mathcal{E}_{\tau,n}]\Pr[\mathrm{own}_{\tau}\text{ in class }n]\le\mu\sum_{\tau}\Pr[\mathrm{own}_{\tau}]`$.

(d) By Wald's identity, the race for $\tau$ contributes $`\Pr[\mathcal{E}_{\tau}]\,\mathbb{E}[N_{\tau}]\,\mathbb{E}[X\,1(\tau\text{ shown})]\le\mathbb{E}[X\,1(\tau\text{ shown})]`$. The events "$`\tau`$ shown" are disjoint, so these terms sum to the bound. ∎

The first bound and (a) are attained, and so is (b) when $K\epsilon\le 1$. Let exactly $K$ values ever be shown, each with $`\alpha_{\tau}=\Pr[\mathcal{E}_{\tau}]=\epsilon\le 1/K`$. Then no race can end crowded, so all $K$ end own. The loss in Theorem 1 as a whole may not be tight.

Races bound a reduction's expected time, whereas work factors are about strict time. Passing from one to the other gives the square roots in Theorem 1.

**Lemma 2 (truncation).** Let an algorithm run for at most $T$ steps, and then for a further random time of expectation at most $t>0$. It solves a problem of work factor $\mathcal{W}$ with probability at most $T/\mathcal{W}+2\sqrt{t/\mathcal{W}}$.

*Proof.* Halt the algorithm when the further time reaches $x=\sqrt{t\mathcal{W}}$. By Markov's inequality, this matters with probability at most $t/x$. The truncated algorithm succeeds with probability at most $(T+x)/\mathcal{W}$. The sum of the two is the bound. ∎

For collisions of an ideal hash, [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) show that expected time $t$ gives a bound of order $t/\mathcal{W}$, without the root. That lowers the error for small $T$. It moves the bits of Section G only by about one, because the reruns still take time proportional to $QT$.

[Lean](../../lean/recursion/release-then-fold-extraction) formalizes Lemma 1 when each trial has finitely many outcomes. `Race.own_mass` is the first bound and `Race.trials`, `marked`, `same_class` and `payment` are parts (a) to (d), while `own_mass_eq` establishes that the first bound is attained. Lemma 2 is `Race.truncation`, which assumes the bound $(T+x)/\mathcal{W}$ for the halted algorithm. Lean also covers part of Lemma 5, namely the induction over levels, given the inequality between one level's cost and the next, in `ExtractionCounting.unroll` (file `LevelsAndOpenings.lean`), and part of Lemma 8, namely the algebra of opening and binding a column with norms left aside, in `ExtractionCounting.open_rel`, `open_view` and `bind`. Theorem 1 itself is not formalized, and its proof is written by hand.

## C. The extractor and the reductions

The extractor works down each path. The final proof gives it an opening at the top. Races turn an opening of a node into views of a slot's columns, and $\mathrm{Up}$ turns those into an opening of the child. First we check that a fork point tells us which prefix to race for, and that a slot has only one child.

**Lemma 3 (uniqueness).** In every run:

- (a) Needed nodes with the same $y_k$ have the same $\tau_k$.
- (b) Needed nodes with $R\ge 1$ and the same $y_R$ are equal.
- (c) Accepted nodes with the same $\mathrm{par}$ are equal.

*Proof.* (a) Needed nodes satisfy $\mathrm{Hs}$ and are accepted before any clash.

(b) They agree in $\iota$, $x$ and $d$, and hence in $\rho$, which $G$ determines. They agree in $m$ by (a). If they differed in $\mathsf{vis}$, the later one would have been a twin of a needed node, and would not have been added.

(c) Both have the claim $`\mathrm{Slot}_i(p)`$. For $R=0$, the claim is the node. Otherwise they agree in $\iota$, $x$, $d$, $\mathsf{vis}$ and $\rho$. For an output-checked type the claim also gives $m$. For a proof-checked type both nodes satisfy $\mathrm{Hs}$, so different $m$ would be a clash. ∎

So in a given run, a used fork point $s$ has one prefix $\tau(s)$, and a used point of the last round has one needed node $p(s)$.

### The extractor

The procedures below act on a run $\omega$. Each is evaluated at most once per run and argument, and its result is stored. Any solution or conflict that they meet, at any depth, is *recorded* on an output tape. The first three only walk the tree.

- $\mathsf{Get}(v)$ finds an opening of a node $v\in\mathrm{Need}^{+}$. If $v$ has no $\mathrm{par}$, it returns $o_S(v)$. Otherwise it returns $\mathsf{Lift}(\mathrm{par}(v))$.
- $\mathsf{Lift}(p,i)$ finds what lies behind a slot. It computes $\mathsf{View}(p,j)$ for $j\in J(i)$ and for all read items. If one of these is $\bot$, it returns $\bot$. Otherwise it returns $`\mathrm{Up}_i`$ of these views.
- $\mathsf{View}(p,j)$ finds a view of item $j$, for $p\in\mathrm{Need}$ with $R\ge 1$. It computes $o=\mathsf{Get}(p)$, and returns $\bot$ if $o=\bot$. Otherwise it returns $`\mathrm{Read}_j(p,o)`$ for a read item, and $\mathsf{Loop}(p,j)$ for a column.

$\mathsf{Loop}(p,j)$ does the rewinding. Let $s=s_R(p)$. A trial returns to $s$, keeps $`c_{-j}`$, draws $`c'_j`$ afresh, and continues with fresh randomness to a new run $\omega'$. It shows the value $\tau(s)$ of $\omega'$, provided that $s$ is used in $\omega'$ and the flag $\phi_j(p(s))$ in $\omega'$ equals $\phi_j(p)$ in $\omega$. Its bit is 1 if $\mathsf{Get}(p(s))\ne\bot$ in $\omega'$. That call is the nested rewinding, and we make it only when the value shown is $\tau_R(p)$. Matching the flags lets Lemma 5 charge the extractor's nested rewinding to the columns of needed slots alone.

The loop runs the race for $\tau_R(p)$ with limit $K_R$. If the race ends crowded, it records the conflict and returns $\bot$. If the race ends own with $`c'_j`$ in the class of $c_j$, it returns $\bot$. Otherwise it holds two $j$-neighbors with their openings, and applies $`\mathrm{Open}_j`$. It returns the view, or records the solution and returns $\bot$.

The extractor $\mathsf{Ext}$ simulates $G$ by lazy sampling and makes one run, the *base run*. It fails if $v^{+}$ exists. Otherwise it outputs $\mathsf{Get}(v)$ for each target with $R=0$ and $\mathsf{Lift}(v,1)$ for each target with $R\ge 1$, and fails if one of these is $\bot$.

### The reductions

Suppose that all the items of a node are opened, and yet $\mathrm{Up}$ fails. By F3, some challenge $\rho_k$ lay in a set $`\mathrm{Bad}_k`$ of density at most $\varepsilon_k$. We would like to call that unlikely. But the set depends on the views and on the prefix, and the prover need not have settled on either before it saw $\rho_k$. Two further races deal with this, and only the reductions run them.

The first *confirms* a view, by extracting it again from an independent continuation of its binding round. If the two views differ, we have a solution. If they agree, the view equals something that, given the prefix, does not depend on the base run's challenges from that round on.

- $\mathsf{Conf}(s,j)$ takes a used point $s$ of round $b(j)$. It is entered if $\mathsf{View}(p,j)\ne\bot$ for some needed $p$ through $s$. A trial continues from $s$ with fresh randomness to a run $\omega'$, and shows $\tau(s)$ of $\omega'$ if $s$ is used in $\omega'$. Its bit is 1 if $\mathsf{View}(p',j)\ne\bot$ in $\omega'$ for some needed $p'$ through $s$, and its *outcome* is then the first such view in the order of $\mathrm{Need}$. These calls are made only when the value shown is $\tau(s)$ of $\omega$. The procedure runs the race for that value with limit $`K_{b(j)}`$. If the race ends crowded, it records the conflict. If the race ends own, it compares the outcome with every view $\mathsf{View}(p,j)\ne\bot$ of $\omega$ with $p$ through $s$, and records $`\mathrm{Bind}_j`$ of a differing pair.

The second confines the prefix. A race that ends own shows that the prefix is among at most $K$ values, which independent trials have listed without seeing the base run's $\rho_k$. The prover then had at most $K$ bad sets to aim for.

- $\mathsf{Pin}(s)$ takes a used point $s$ of a round $k$ that is not clear. A trial continues from $s$, and shows $(\tau(s),1)$ if $s$ is used in the new run. The procedure runs the race for $\tau(s)$ of $\omega$ with limit $K_k$, and records the conflict if the race ends crowded.

The reduction $`\mathcal{B}_0`$ looks for a solution. It makes one base run, and evaluates $\mathsf{Get}$ on $\mathrm{Need}^{+}$, $\mathsf{View}(p,j)$ for every item of every needed $p$, and every $\mathsf{Conf}$. If $v^{+}$ exists and satisfies $\mathrm{Hs}$, it has a twin $u\in\mathrm{Need}$. If $\mathsf{Get}$ succeeds on both twins, $`\mathcal{B}_0`$ applies each $`\mathrm{Read}_j`$ to both, and records $`\mathrm{Bind}_j`$ of a differing pair.

The reduction $\mathcal{B}$ looks for a conflict. It is $`\mathcal{B}_0`$ followed by every $\mathsf{Pin}$. The calls of $\mathsf{Ext}$ are among those of $`\mathcal{B}_0`$, so all three algorithms live on one probability space.

**Lemma 4 (outputs are correct).**

- (a) If $\mathsf{Get}(v)=o\ne\bot$, then $\mathrm{Out}(h(v);o)$ holds. The pair $(v,o)$ is valid if $\mathrm{Hs}(v)$ holds, and in particular if $v\in\mathrm{Need}$.
- (b) A view returned by $\mathsf{View}(p,j)$ is certified under $`(\iota,x,\tau_{b(j)}(p))`$. If all items of $p$ return views, these form an opening family of $(p,\mathsf{Get}(p))$.
- (c) Whatever is recorded is a solution or a conflict.
- (d) The outputs of $\mathsf{Ext}$ satisfy $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};\cdot)`$ for the targets of the base run.

*Proof.* (a) If $v$ has no $\mathrm{par}$, this is the final relation. If $\mathrm{par}(v)=(p,i)$, it follows from F0 and $`\mathrm{Slot}_i(p)=h(v)`$. For validity, $\mathrm{Vis}(v)$ holds for every accepted node.

(b) For a read item this is (a) and F1. For a column, take the last trial of the loop. Its node $p'=p(s)$ has the query $y(s)=y_R(p)$, and hence the same $\iota$, $x$ and $d$ as $p$. It has the same $m$, since the race ended own. The challenges $`\rho_1,\ldots,\rho_{R-1}`$ were drawn before $s$, and $`c_{-j}`$ is kept. So $p'$ is a $j$-neighbor of $p$ when the classes differ. Both pairs are valid by (a), and F1 applies.

(c) The values shown at $s$ are prefixes of needed nodes with query $y(s)$. They come from different runs, but all satisfy $`\mathrm{Hs}_k(y(s),\cdot)`$, which depends on the run only through $pp$. So the race's own value and $K_k$ others form a conflict. The views compared in $\mathsf{Conf}$ are certified under the same $(\iota,x,\tau(s))$, and the read views of twins under the same $`(\iota,x,\tau_{b(j)})`$, so F2 applies.

(d) This is (a) for $R=0$, and F0 otherwise. ∎

### Drawing every trial in advance

The race lemma needs the trials to be independent of whether the race is entered. To see that they are, imagine that every trial which any race might read has been drawn in advance, and attached to the run. A trial is itself a run, with trials of its own for the levels above, so we define this *decoration* by downward induction on the level.

An $(L+1)$-decorated run is just a run. An $l$-decorated run is an $(l+1)$-decorated run together with one infinite sequence for each index $`(s,j,c_{-j})`$. Here $s$ ranges over all last-round fork points of level-$`l`$ types in the probability tree, $j$ over their columns, and $`c_{-j}`$ over its values, so there are finitely many indices. The sequence consists of independent $(l+1)$-decorated runs, each conditioned on passing $s$ with that $`c_{-j}`$. All these sequences are independent of each other and of the rest.

$\mathsf{Loop}(p,j)$ takes its trials from the sequence at $`(s_R(p),j,c_{-j})`$. By Lemma 3(b), no two loops of one run use the same sequence, so the algorithm's lazy sampling gives exactly this distribution. For a node of level $l$, $\mathsf{Get}$ is a function of the $(l+1)$-decorated run, and $\mathsf{View}$ is a function of the $l$-decorated run.

The base run is 0-decorated, and has two more families of independent sequences. For $\mathsf{Conf}$, every pair $(s,j)$ with $s$ of level $l$ and round $b(j)$ has a sequence of $l$-decorated runs conditioned on passing $s$. For $\mathsf{Pin}$, every $s$ has a sequence of undecorated runs conditioned on passing $s$. In this space every trial has a bit and an outcome, whether or not the algorithm computes them. They are defined almost surely, level by level, by the finite expectations of Lemma 5.

What makes the argument work is that the base run is no different from a rerun.

**Fact S (symmetry).** Condition on the base run passing $s$, and for a loop also on $`c_{-j}`$. Then the base run, with as much decoration as a trial carries, has the distribution of one trial, and is independent of the sequence at that index.

This holds because decorations are independent of the run, and the coordinates of $c$ are independent. Now the race for $\tau$ is entered only if the base run, read as a trial, shows $(\tau,1)$. So it is entered with probability at most $`\alpha_{\tau}`$, and Lemma 1 applies. For loops, it applies separately to each value of the flag.

## D. The extraction theorem

**Theorem 1 (extraction).** Let all types with $R\ge 1$ satisfy F0–F5. For every run and selector, $\mathsf{Ext}$ takes expected time at most $(1+\Phi_0Q)T$. The probability that the base run stops, or that $\mathsf{Ext}$ does not output a witness of $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};\cdot)`$ for every target, is at most

```math
\mathrm{err}=\kappa+\delta+Q\varepsilon^{*}+\frac{T}{\mathcal{W}_{\mathrm{lat}}}+2\sqrt{\frac{fQT}{\mathcal{W}_{\mathrm{lat}}}}+\frac{T}{\mathcal{W}_{\mathrm{cf}}}+2\sqrt{\frac{f_hQT}{\mathcal{W}_{\mathrm{cf}}}}.
```

With the selector "all", and outside this event, every leaf that is active in any final proof that validators accepted has an extracted witness. No two such leaves are twins, and the extra clauses of each final proof hold on the $(x,\mathsf{vis})$ for which these witnesses are extracted. If all rounds are clear, then for any selector $\delta$ and the last two terms vanish.

The terms of the bound come in three groups. The first two cover what goes wrong before any rewinding: the final proof's extractor fails, or two nodes clash. The third covers unlucky challenges. The last four bound the success of the two reductions, which look for a solution and for a conflict. The conclusion is about leaves, and promises nothing about what lies behind an active merge.

The attacker is left a good deal of freedom. It may make a parent's queries before its child's. In a trial, it may choose other parents, targets and active slots than in the base run. A trial may also stop, but that only shortens its list $\mathrm{Need}$. So we pay $\kappa$ and $\delta$ once, and not once per rerun.

The proof has two halves. Lemma 5 counts the reruns, and Lemma 6 shows that the extractor rarely fails unless a reduction succeeds.

### Counting the reruns

**Lemma 5 (time).** The expected number of trials is at most $\Phi_0Q$ for $\mathsf{Ext}$, $fQ$ for $`\mathcal{B}_0`$ and $f_hQ$ for $\mathcal{B}$. Each trial, apart from its nested trials, takes time at most $T$.

The idea is to charge a race's own trials to its fork point. The trials nested inside them cost, on average, no more than the same call costs in the base run. That gives a recursion from each level to the one below.

*Proof.* The *cost* of a call is the number of trials that it executes, nested trials included, when nothing is stored beforehand. Storing results only lowers the totals. The cost of $\mathsf{Loop}(p,j)$ excludes the call $\mathsf{Get}(p)$ in its own run, and is 0 if the loop is not entered.

Let $`O_{\iota}`$ be the expected sum of the costs of $\mathsf{Get}(v)$ over all $v\in\mathrm{Need}^{+}$ of type $\iota$, and let $`O_l=\sum_{\ell(\iota)=l}O_{\iota}`$. Nodes of level $L$ have no parent, so $O_L=0$. We also count queries by level, with $`Q^{(l)}=\sum_{\ell(\iota)=l}Q_{\iota}`$ and $`Q^{(\ge l)}=\sum_{l'\ge l}Q^{(l')}`$.

*One family of loops.* Fix a type $\iota$, a column $j$ and a flag value $\phi$. Let $`\Lambda_{\iota,j,\phi}`$ be the expected total cost of $\mathsf{Loop}(p,j)$ over the needed $p$ of type $\iota$ with $\phi_j(p)=\phi$. Condition on the fork point $s$ and on $`c_{-j}`$. By Fact S and Lemma 1(a), the expected number of trials is at most $K_R$.

For the nested trials, apply Lemma 1(d) with the cost of $\mathsf{Get}(p(s))$ as the payment $X$. The nested cost is at most the conditional expectation of $`X\cdot 1(s\text{ used},\ \phi_j(p(s))=\phi)`$ in a trial. By Fact S, this is the same as its expectation in the base run. Now multiply by $`\Pr[s]\Pr[c_{-j}]`$ and sum. Equation (1) counts the fork points, and by Lemma 3(b) each used point has one needed node, so

```math
\Lambda_{\iota,j,\phi}\le a_RQ_{\iota}+\mathbb{E}\sum_{p\in\mathrm{Need},\ \text{type }\iota}1(\phi_j(p)=\phi)\,\mathrm{cost}(\mathsf{Get}(p)).\qquad(2)
```

*The extractor.* Let $l\ge 1$, and let $v\in\mathrm{Need}^{+}$ have level $l-1$ and $\mathrm{par}(v)=(p,i)$. The cost of $\mathsf{Get}(v)$ is at most that of $\mathsf{Get}(p)$, plus those of $\mathsf{Loop}(p,j)$ for $j\in J(i)$. All these columns have flag 1. By Lemma 3(c), each needed slot is charged by one $v$, and the sets $J(i)$ are disjoint. So $\mathsf{Get}(p)$ is charged at most $\sigma_l$ times, and each loop once. A node has at most $\sigma_lw_l$ columns with flag 1. Summing (2) over $\iota$ and $j$, with $\phi=1$, therefore gives

```math
O_{l-1}\le\sigma_lO_l+\sigma_lw_lO_l+Q^{(l)}\max_{\ell(\iota)=l}a_Rr.
```

By downward induction, $`O_{l-1}\le\Phi_lQ^{(\ge l)}`$. Indeed, the first two terms sum to at most $`\sigma_l(w_l+1)\Phi_{l+1}Q^{(\ge l+1)}\le\Phi_lQ^{(\ge l+1)}`$, and the last is at most $\Phi_lQ^{(l)}$. The extractor makes at most one call of $\mathsf{Get}$ for each needed leaf, and runs at most all the loops of those leaves. So the same step, with $l=0$, $\sigma_0=1$ and $w_0=r_0$, bounds its cost by $\Phi_0Q$.

*The reductions.* Fix a type $\iota$ of level $l$ with $R\ge 1$, and an item $j$. Let $`O'_{\iota}\le O_{\iota}`$ be the part of $`O_{\iota}`$ that is due to $\mathrm{Need}$, and let $`Y_{\iota,j}`$ be the expected total cost of $\mathsf{View}(p,j)$ over the needed $p$ of type $\iota$. For a read item, $`Y_{\iota,j}=O'_{\iota}`$. For a column we add (2), summed over the $\chi_l$ possible flags, and get $`Y_{\iota,j}\le 2O'_{\iota}+\chi_la_RQ_{\iota}`$.

Confirming the item repeats this work once, on average. By Lemma 1(a), the expected number of trials that $\mathsf{Conf}(s,j)$ reads is at most $`K_{b(j)}`$ per fork point, and so $`a_{b(j)}Q_{\iota}`$ in all, by (1). Apply Lemma 1(d), with $X$ the sum of the costs of $\mathsf{View}(p',j)$ over the needed $p'$ through $s$. Each needed node passes one point of round $b(j)$, so the nested cost, summed over $s$, is at most $`Y_{\iota,j}`$. Together, the views and confirmations of type $\iota$ cost at most

```math
(4r+2r')\,O'_{\iota}+Q_{\iota}\Big[2\chi_lra_R+\sum_ja_{b(j)}\Big].
```

The base run's calls of $\mathsf{Get}$ on needed nodes with $R\ge 1$ are counted inside the views. Its calls on $v^{+}$ and on nodes with $R=0$ cost the remaining part of $O_l$, once. So level $l$ costs at most $`(4r_l+2r'_l)\Phi_{l+1}Q^{(\ge l+1)}`$, plus $Q^{(l)}$ times the largest of the brackets above. That is at most $Q$ times the term for level $l$ in $f$, which proves the bound for $`\mathcal{B}_0`$. For $\mathcal{B}$, the calls of $\mathsf{Pin}$ add at most $`\sum_{\iota}Q_{\iota}\sum_{k\text{ not clear}}a_k`$, by Lemma 1(a) and (1).

The time of one trial is at most $T$ by the definition of $T$. ∎

### When the extractor fails

**Lemma 6 (error).** $`\Pr[\mathsf{Ext}\text{ fails}]\le Q\varepsilon^{*}+\Pr[\mathcal{B}_0\text{ records a solution}]+\Pr[\mathcal{B}\text{ records a conflict}]`$.

*Proof.* We define two unlucky events in the base run, of total probability at most $`Q\varepsilon^{*}`$. We then show that one of them occurs whenever $\mathsf{Ext}$ fails and nothing is recorded.

*A repeated class.* The first event is that some $\mathsf{Loop}(p,j)$ of the base run ends own with $`c'_j`$ in the class of $c_j$. Given $`(s,c_{-j})`$, and for each flag value, the loop is entered with value $\tau$ and with $c_j$ in class $n$ with probability at most $\mu$. So Lemma 1(c) and (1) bound this event by $`\sum_{\iota}Q_{\iota}\chi_{\ell(\iota)}r\mu a_R`$.

*A bad challenge.* For the second event, we need bad sets that are fixed before the challenge is drawn. So we build them from the views in the confirming trials, and not from those of the base run. For a point $s'$ of round $b(j)$ and a prefix $\tau'$, let $W'(s',j,\tau')$ be the outcome of the first trial that shows $(\tau',1)$ in the $\mathsf{Conf}$ sequence at $(s',j)$. It is undefined if there is no such trial. It is a function of that sequence alone.

Take a point $s$ of kind $(\iota,k)$. Let $s_1,\ldots,s_k=s$ be the fork points of the queries $y_1,\ldots,y_k=y(s)$, among the ancestors of $s$ in the probability tree. If one of these is missing, $s$ is never used. For a prefix $\tau$, let $`\mathcal{M}_{s,\tau}`$ be the event that $s$ is used, $\tau(s)=\tau$, the views $`W'_j=W'(s_{b(j)},j,\tau_{b(j)})`$ are defined for all $j$ with $b(j)\le k$, and

```math
\rho_k\in\mathrm{Bad}_k(\iota,x,\tau,\rho_1,\ldots,\rho_{k-1},(W'_j)).
```

The second event is that, for some $s$ and $\tau$, the event $`\mathcal{M}_{s,\tau}`$ holds and either round $k$ is clear or $\mathsf{Pin}(s)$ ends own.

Given $s$, a fixed $\tau$ and all the $\mathsf{Conf}$ sequences, this bad set is fixed and $\rho_k$ is uniform. So $`\Pr[\mathcal{M}_{s,\tau}\mid s]\le\varepsilon_k`$. The event $`\mathcal{M}_{s,\tau}`$ is independent of the $\mathsf{Pin}$ sequence at $s$, so Lemma 1(b) bounds the sum over $\tau$ by $K_k\varepsilon_k$ at each point. In a clear round only one $\tau$ is possible, which gives $\varepsilon_k$. By (1), the second event has probability at most $`\sum_{\iota}Q_{\iota}\sum_ka_k\varepsilon_k`$. The two bounds sum to at most $`Q\varepsilon^{*}`$.

*Finding the node at fault.* Suppose now that $\mathsf{Ext}$ fails, nothing is recorded, and the first event does not occur. Then every race of the base run ends own, and every loop that it enters returns a view. So for a needed $p$ with $\mathsf{Get}(p)\ne\bot$, all items have $\mathsf{View}(p,j)\ne\bot$.

We claim that some needed $p$ with $R\ge 1$ has $\mathsf{Get}(p)\ne\bot$, and yet $\mathsf{Lift}(p,i)=\bot$ for a needed slot. There are three cases.

- $\mathsf{Get}$ fails on some node of $\mathrm{Need}^{+}$. Take such a node $u$ of the highest level. It has $\mathrm{par}(u)=(p,i)$, since otherwise $\mathsf{Get}$ would return $o_S(u)$. The parent $p$ is needed and has a higher level, so $\mathsf{Get}(p)\ne\bot$, as claimed.
- Every $\mathsf{Get}$ succeeds, and $v^{+}$ exists. Then $v^{+}$ satisfies $\mathrm{Hs}$: by the final relation if its type is proof-checked, and by Lemma 4(a) and F5 otherwise. So it has a twin $u\in\mathrm{Need}$, and both nodes are valid with their openings. By F4, equal read views would give equal $\mathsf{vis}$. So some read view differs, and $`\mathcal{B}_0`$ records a solution. We have excluded that, so this case does not arise.
- Every $\mathsf{Get}$ succeeds, and there is no $v^{+}$. Then $\mathsf{Ext}$ can only have failed at a target $p$ with $R\ge 1$ and $\mathsf{Lift}(p,1)=\bot$, as claimed.

All items of this $p$ return views $W_j$. By Lemma 4, they are an opening family of the valid pair $(p,\mathsf{Get}(p))$. Since $`\mathrm{Up}_i(p,W)=\bot`$, F3 puts some $\rho_k$ in the set $`\mathrm{Bad}_k`$ of these views. Each $`\mathsf{Conf}(s_{b(j)}(p),j)`$ is entered, and ends own with the outcome $`W'(s_{b(j)}(p),j,\tau_{b(j)}(p))`$. It records nothing, so that outcome equals $W_j$. Hence $`\mathcal{M}_{s,\tau}`$ holds for $s=s_k(p)$ and $\tau=\tau_k(p)$. If $\mathsf{Pin}(s)$ was run, it ended own. So the second event occurs. ∎

*Proof of Theorem 1.* The extractor's time is given by Lemma 5. The base run stops with probability at most $\kappa+\delta$. If $\mathsf{Ext}$ does not fail, its outputs are witnesses by Lemma 4(d), and Lemma 6 bounds the probability that it fails. The reductions $`\mathcal{B}_0`$ and $\mathcal{B}$ take $pp$ as input and simulate $G$ themselves. They take $T$ steps for the base run and, by Lemma 5, a further expected time of at most $fQT$ and $f_hQT$. So Lemma 2 bounds their success by the last four terms.

If the run does not stop, every active node is accepted, and every witness that $E_S$ returns satisfies its extra clauses. With the selector "all", every active leaf is then a target, and its $x$ and $\mathsf{vis}$ are part of the node. If $\mathsf{Ext}$ does not fail, there is no $v^{+}$, so all these leaves are needed and no two are twins. ∎

### From witnesses to supply integrity

A proof of supply integrity would go on to argue that, if value was created, the extracted witnesses contain something that should be hard to find, such as two openings of one note commitment. The algorithm that finds it includes our extractor, and so takes the extractor's time.

**Corollary 2 (use in a ledger proof).** Let Win be an event of the run. Suppose that there is an algorithm, whose time is counted in $T$, with the following property. If Win holds and the run does not stop, then given witnesses for all targets, it solves a problem of work factor $\mathcal{W}'$. Then

```math
\Pr[\mathrm{Win}]\le\mathrm{err}+\frac{T}{\mathcal{W}'}+2\sqrt{\frac{\Phi_0QT}{\mathcal{W}'}}.
```

*Proof.* Run $\mathsf{Ext}$, and then the algorithm. This solves the problem with probability at least $\Pr[\mathrm{Win}]-\mathrm{err}$. Apply Lemmas 5 and 2. ∎

For supply integrity, Win is the event that value is created. The hypothesis is then the ledger's accounting given witnesses, as for Corollary 6 in Section F of [the page on aggregating hash-based proofs](native-challenge-aggregation.md). If the problem is to find a collision of a 256-bit hash, the generic work factor is $\mathcal{W}'=2^{128}$.

We do not use the corollary to rule out theft. A run simulates the honest wallets with their witnesses, so extracting one of those witnesses would contradict nothing.

### Two variants

Suppose that all we want from some leaves is what their commitments contain. Such a leaf has no relation to fail, and so no bad challenges to account for.

**Proposition 3 (open-only leaves).** Let some leaf types be *open-only*: they satisfy F1, F4, F5 and, for read items only, F2, and the required output is the family of certified views. Let the reductions omit $\mathsf{Conf}$ and $\mathsf{Pin}$ for these types. Then Theorem 1 holds with their bracket in $f$ replaced by $ra_R$, their sum in $f_h$ by 0, and their bracket in $`\varepsilon^{*}`$ by $r\mu a_R$.

*Proof.* Let $`\mathrm{Up}_1`$ return its input. In Lemma 6, the node $p$ at fault has all its views and $`\mathrm{Up}_i=\bot`$, so it is not open-only. The case of twins uses F2 for read items only. In Lemma 5, such a type costs one $\mathsf{Get}$ per node and its loops. By (2), that is at most $`(r+1)O'_{\iota}+ra_RQ_{\iota}`$, and $r+1\le 4r$. ∎

Our oracle $G$ reads the statement and all the digests so far, and returns a whole challenge at once. An implementation may prefer to absorb each digest into a running state, and to expand that state piece by piece. This adds only a birthday term.

**Lemma 7 (chained states).** Let challenges come from a random oracle $G'$, through the $\lambda$-bit states $`\mathrm{st}_0=G'(0,\iota,x)`$ and $`\mathrm{st}_k=G'(1,\mathrm{st}_{k-1},d_k)`$. Piece $j$ of the answer in round $k$ is $`G'(2,\iota,k,j,\mathrm{st}_k)`$. Piece 0 is the work bits. For $`k<R`$, piece 1 is $\rho_k$, and for $k=R$, piece $j$ is $c_j$. Output claims still contain $(\iota,x,d)$. For runs with at most $Q$ queries to $G'$, Theorem 1 holds with $Q^2/2^{\lambda}$ added to the error, where $T$ is the time of the simulating machine in the proof.

So a bound of $b$ bits needs $\lambda>2b$. Validators make up to $r+2$ queries per digest, and one more per node.

*Proof.* Inside the run, simulate $G'$ from $G$, and *name* each state by the query of $G$ that it stands for. Fresh queries are answered as follows.

- A query $(0,\iota,x)$ returns a uniform state, which is named $y_0=(\iota,x)$.
- A query $(1,\mathrm{st},d)$ returns a uniform state. If $\mathrm{st}$ is named $`y_{k-1}`$ with $k\le R$, the new state is named $`y_k=(y_{k-1},d)`$, and we ask for $G(y_k)$.
- A query $(2,\iota,k,j,\mathrm{st})$ returns piece $j$ of $G(y_k)$, if $\mathrm{st}$ is named by a round-$`k`$ query $y_k$ of type $\iota$ and $j$ is in range. Otherwise it returns a uniform value.

Halt the run if a new state equals one that an earlier query returned or contained, or the one in its own query. Each earlier query contributes at most two states, so this has probability at most $`\sum_{i\le Q}(2i-1)/2^{\lambda}=Q^2/2^{\lambda}`$. Until then, each state has at most one name and, by induction on $k$, each name is given once. So each piece of an answer of $G$ serves at most one fresh query, all answers are independent and uniform, and the challenges that validators derive for $y_k$ are those of $G(y_k)$. The halted machine is a run in the sense of Section A, with at most $Q$ queries to $G$, and it agrees with the real one unless it halts. ∎

## E. A reference fold that satisfies F0–F5

A fold made of standard parts meets the conditions, for every NP relation and every depth. Think of a node's columns as a table that must satisfy some constraints. A sumcheck reduces all the constraints to one evaluation of each column, at a common random point. Evaluation is linear, just as commitment is. So the same combination $z=\sum_jc_jW_j$ that folds the $r$ commitments into one also folds the $r$ evaluations into one, and these two values go up the tree.

The coefficients of $z$ are larger than those of the columns, so the parent splits them into small digits, much as LatticeFold does. In base 15, with digits from $-7$ to $7$, a coefficient of 1,000 becomes $4\cdot 15^2+7\cdot 15-5$. Each of the three digits goes in its own column. The parent's constraints say that every digit is in range, and that the recomposed $z$ opens the child's claim. The range check, a sumcheck on a product polynomial, is also LatticeFold's. Using a sumcheck to make the claims linear before folding is the approach of [Kothapalli and Setty's](https://eprint.iacr.org/2023/573) HyperNova.

Three such digits represent exactly the integers from $-1{,}687$ to $1{,}687$, so a child whose honest coefficients fit in three digits gets 1,687 as its norm bound. An extracted view is only a quotient, and need not be short. But if the views meet the parent's constraints, they recompose to an opening within that very bound. So the slack of extraction does not compound with depth.

This fold is neither optimized nor zero-knowledge. The aggregator receives the opening and all the messages, and so sees witness data, including any spending key that the witness holds.

### The ring and the lattice problem

Let $N$ be a power of 2, $q$ an odd prime, and $`\mathcal{R}_q=\mathbb{F}_q[X]/(X^N+1)`$. Norms are those of the centered coefficients. The public matrix is $`A\in\mathcal{R}_q^{n_A\times 2^{\nu}}`$.

Folding challenges come from a set $`C\subset\mathcal{R}_q`$ whose elements have $\Vert c\Vert_1\le\Omega$, and whose nonzero differences are all units. Such sets are easy to find when $q\equiv 5\pmod 8$, since [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523) show that every nonzero element of $\infty$-norm below $\sqrt{q/2}$ is then a unit (their Corollary 1.2). Each class is a single challenge, so $\mu=1/|C|$.

Digits lie in $[-B,B]$ for some $B\ge 1$, so the base is $\Delta=2B+1$. The opening of a node of type $\iota$ has $`u_{\iota}\ge 1`$ digits, and its norm bound is $`\beta_{\iota}=(\Delta^{u_{\iota}}-1)/2`$, which must be below $q/2$. Let $`\beta=\max_{\iota}\beta_{\iota}`$. The lattice problem is Module-SIS: a solution is a nonzero $`z\in\mathcal{R}_q^{2^{\nu}}`$ with $Az=0$ and $`\Vert z\Vert_{\infty}\le 8\Omega\beta`$.

The sumcheck works in a finite extension $\mathbb{F}$ of $`\mathbb{F}_q`$, with $`\mathcal{R}_{\mathbb{F}}=\mathbb{F}[X]/(X^N+1)`$. Index the rows of a column $W$ by $`a\in\{0,1\}^{\nu}`$. Its evaluation at $\xi\in\mathbb{F}^{\nu}$ is

```math
\mathrm{ev}_{\xi}(W)=\sum_a\mathrm{eq}(\xi,a)\,W[a]\in\mathcal{R}_{\mathbb{F}},\qquad\text{where }\mathrm{eq}(\xi,a)=\prod_i\big(\xi_ia_i+(1-\xi_i)(1-a_i)\big).
```

This map is $`\mathcal{R}_q`$-linear, as folding needs. And its $t$-th coefficient is $`\tilde{W}_t(\xi)`$, the multilinear extension of the column's $t$-th coefficients, as the sumcheck needs.

### The constraints

A node has columns $`W_1,\ldots,W_r\in\mathcal{R}_q^{2^{\nu}}`$. We call their coefficients $`W_{j,t}[a]\in\mathbb{F}_q`$ *cells*, so that a row $W[a]$ of the table has $rN$ cells. The type fixes constraints of two kinds, padded with zero constraints to a power of 2.

- *Row constraints* say that $F_h(W[a])=0$ in every row $a$, for $`h\in\{0,1\}^{\nu'}`$. Each $F_h$ has total degree at most $D\ge 1$ in the cells of a row.
- *Linear constraints* say that $`\sum_{j,t,a}\lambda_{h,j,t}[a]\,W_{j,t}[a]=\theta_h`$, for $`h\in\{0,1\}^{\nu''}`$. Their coefficients lie in $\mathbb{F}$, and are functions of $(\iota,x,m_1,\mathsf{vis})$.

The digests do not cover the visible data, so a type that has any binds it with one read item $`\hat{v}\in\mathcal{R}_q^{2^{\nu}}`$. The type fixes an $`\mathbb{F}_q`$-linear map $\Gamma$, and $\mathsf{vis}$ is to be $\Gamma\hat{v}$, canonically encoded as a vector over $`\mathbb{F}_q`$. In a type with no read item, $\mathsf{vis}$ is empty. All items have binding round 1.

### The rounds

Let $R\ge 3$. The first round commits, the last folds, and the $R-2$ rounds between are the sumcheck, which takes the variables in groups of sizes $`\nu_1+\ldots+\nu_{R-2}=\nu`$. Every message has a nonce field for grinding, which all other checks ignore. The digests are $d_k=H(\iota,k,m_1,\ldots,m_k)$, and are proof-checked.

**Commit.** The message $m_1$ holds the commitments $U_j=AW_j$ and $\hat{U}=A\hat{v}$, and the claims in a merge's slots. The challenge $\rho_1=(\eta,\alpha,\gamma,\zeta)\in\mathbb{F}^{\nu}\times\mathbb{F}^{\nu'}\times\mathbb{F}^{\nu''}\times\mathbb{F}$ batches all the constraints into one. Put $`\Lambda_{j,t}=\sum_h\mathrm{eq}(\gamma,h)\lambda_{h,j,t}`$, $S_0=\zeta\sum_h\mathrm{eq}(\gamma,h)\theta_h$, and

```math
\Psi(\xi,V)=\mathrm{eq}(\eta,\xi)\sum_h\mathrm{eq}(\alpha,h)F_h(V)+\zeta\sum_{j,t}\tilde{\Lambda}_{j,t}(\xi)V_{j,t}.
```

If the table meets its constraints, then $\sum_a\Psi(a,W[a])=S_0$.

**Sumcheck.** For $k=1,\ldots,R-2$, the message $`m_{k+1}`$ holds a polynomial $S_k$ in $\nu_k$ variables $Y$, of degree at most $D+1$ in each. The challenge is $`\rho_{k+1}=\xi_k\in\mathbb{F}^{\nu_k}`$. An honest prover sends $S_k^W$, the sum of $\Psi(\cdot,\tilde{W}(\cdot))$ at $`(\xi_1,\ldots,\xi_{k-1},Y,a')`$ over all Boolean $a'$.

**Fold.** The message $m_R$ holds a value $`V_j\in\mathcal{R}_{\mathbb{F}}`$ for each column. An honest prover sends $`\mathrm{ev}_{\xi}(W_j)`$, where $`\xi=(\xi_1,\ldots,\xi_{R-2})`$. The challenge is $\rho_R=c$.

$\mathrm{Vis}$ checks formats, including that each slot holds a claim of the type that $\iota$ fixes for it. It then verifies the sumcheck. Call the sum of a polynomial's values on Boolean inputs its *Boolean sum*. The Boolean sum of $S_1$ must be $S_0$, that of $`S_{k+1}`$ must be $S_k(\xi_k)$, and $`S_{R-2}(\xi_{R-2})`$ must equal $\Psi(\xi,V)$.

The output claim is $`(\iota,x,d,\mathsf{vis},\xi,U^{*},V^{*},\hat{U})`$, where $`U^{*}=\sum_jc_jU_j`$ and $`V^{*}=\sum_jc_jV_j`$. An opening is a pair $o=(z,\hat{v})$, honestly with $z=\sum_jc_jW_j$, and $\mathrm{Out}$ says that

```math
Az=U^{*},\quad\mathrm{ev}_{\xi}(z)=V^{*},\quad\Vert z\Vert_{\infty}\le\beta_{\iota},\qquad A\hat{v}=\hat{U},\quad\Gamma\hat{v}=\mathsf{vis},\quad\Vert\hat{v}\Vert_{\infty}\le B.
```

### Leaves and merges

A leaf's witness is its table. The coefficients of its constraints depend only on $(\iota,x,\mathsf{vis})$, the relation $`\mathrm{Rel}_{\iota}(x,\mathsf{vis};W)`$ says that $W$ meets them, and $`\mathrm{Up}_1`$ tests this. For $q>3$, this can express any Boolean circuit. The row constraints $Y(Y-1)=0$ make every cell a bit. A gate is then one linear constraint, because bits satisfy $Y_3=\mathrm{NAND}(Y_1,Y_2)$ exactly when $Y_1+Y_2+2Y_3-2$ equals some fourth bit.

In a merge, a slot for a child of type $\iota'$ has $`u=u_{\iota'}`$ columns of digits, $W^{(0)},\ldots,W^{(u-1)}$. It has one more column, $\hat{W}$, if the child has a read item. The row constraints are $`\prod_{e=-B}^B(Y-e)=0`$ for every cell $Y$, so $D=\Delta$. The linear constraints are the four equations of $\mathrm{Out}$ for the slot's claim, written coefficient by coefficient, at $z=\sum_i\Delta^iW^{(i)}$ and $\hat{v}=\hat{W}$. The slot's $\mathrm{Up}$ forms $(z,\hat{v})$ in this way and tests $\mathrm{Out}$.

### Checking the conditions

**Lemma 8 (the reference fold fits).** These types satisfy F0–F5, with $\varepsilon_1=\max(\nu+\nu',\nu''+1)/|\mathbb{F}|$, with $`\varepsilon_{k+1}=\nu_k(D+1)/|\mathbb{F}|`$ for $1\le k\le R-2$, and with $\varepsilon_R=0$.

*Proof.* F0 holds because $\mathrm{Up}$ tests its output. F4 holds with $\psi=\Gamma\hat{v}$. F5 is vacuous, as no type is output-checked.

*F1.* A certificate for a view $W_j$ of column $j$ is a pair $(\bar{z},\bar{c})$, where $\bar{c}$ is a nonzero difference of elements of $C$, $`\Vert\bar{z}\Vert_{\infty}\le 2\beta`$, $A\bar{z}=\bar{c}U_j$ and $W_j=\bar{c}^{-1}\bar{z}$. A read view $\hat{v}$ is certified if $A\hat{v}=\hat{U}$ and $`\Vert\hat{v}\Vert_{\infty}\le B`$. Neighbors share $U$, $V$, $\xi$ and $`c_{-j}`$. So $\bar{z}=z-z'$ and $`\bar{c}=c_j-c'_j`$ satisfy $A\bar{z}=\bar{c}U_j$ and $`\mathrm{ev}_{\xi}(\bar{z})=\bar{c}V_j`$. Hence the view is certified. It also has $`\mathrm{ev}_{\xi}(W_j)=V_j`$, which we will need for F3.

*F2.* Given two different views of a column, with their certificates, put

```math
z^{*}=\bar{c}'\bar{z}-\bar{c}\bar{z}'=\bar{c}\bar{c}'(W_j-W'_j).
```

This is nonzero because $\bar{c}\bar{c}'$ is a unit, and $`Az^{*}=0`$. In $\mathbb{Z}[X]/(X^N+1)$ we have $`\Vert cz\Vert_{\infty}\le\Vert c\Vert_1\Vert z\Vert_{\infty}`$, and centered reduction does not raise the norm. So $`\Vert z^{*}\Vert_{\infty}\le 2\cdot 2\Omega\cdot 2\beta`$. For the read item, take $\hat{v}-\hat{v}'$, whose norm is at most $2B\le 2\beta\le 8\Omega\beta$.

*F3.* Let $W$ be any family of views, with read view $\hat{v}$, and compute the coefficients of all constraints with $\Gamma\hat{v}$ in place of $\mathsf{vis}$. Consider this polynomial in $\rho_1$:

```math
\mathrm{Def}_W=\sum_{a,h}\mathrm{eq}(\eta,a)\,\mathrm{eq}(\alpha,h)F_h(W[a])+\zeta\sum_h\mathrm{eq}(\gamma,h)\Big(\sum_{j,t,a}\lambda_{h,j,t}[a]\,W_{j,t}[a]-\theta_h\Big).
```

It equals the Boolean sum of $S_1^W$, minus $S_0$. Its coefficients of $\zeta^0$ and $\zeta^1$ are the multilinear extensions of the amounts by which the row and linear constraints fail. So it is nonzero if any constraint fails.

Let $`\mathrm{Bad}_1`$ be the zero set of $`\mathrm{Def}_W`$, if that polynomial is nonzero. Let $`\mathrm{Bad}_{k+1}`$ be the zero set of $S_k-S_k^W$, if that is a nonzero polynomial of the admitted degree. All other bad sets are empty. The polynomial $S_k^W$ has degree at most $D+1$ in each variable, and the Schwartz–Zippel lemma gives the densities.

Now let $W$ be an opening family of a valid pair $(v,o)$, with $`\mathrm{Up}_i=\bot`$. Then the node's $\mathsf{vis}$ is indeed $\Gamma\hat{v}$, and some constraint fails. For a leaf, this is the definition of $`\mathrm{Up}_1`$. For a merge, if all constraints held, then all cells would lie in $[-B,B]$. We would have $`\Vert z\Vert_{\infty}\le B\sum_{i<u}\Delta^i=\beta_{\iota'}`$, and $\mathrm{Out}$ would hold.

Suppose that no challenge is bad. Then the Boolean sum of $S_1^W$ differs from $S_0$, which is the Boolean sum of $S_1$. So $S_1\ne S_1^W$, and $S_1(\xi_1)\ne S_1^W(\xi_1)$. These two values are the Boolean sums of $S_2$ and $S_2^W$, and the argument repeats. At the end, since $`\mathrm{ev}_{\xi}(W_j)=V_j`$,

```math
S_{R-2}(\xi_{R-2})\ne S_{R-2}^W(\xi_{R-2})=\Psi(\xi,\tilde{W}(\xi))=\Psi(\xi,V).
```

This contradicts $\mathrm{Vis}$. ∎

**Lemma 9 (completeness, and cuts).** Let the honest cells of type $\iota$ have norm at most $`B_{\iota}`$, which is 1 for bits and $B$ for merges, and let $`r\Omega B_{\iota}\le\beta_{\iota}`$. Let an honest $\hat{v}$ have norm at most $B$, with $\Gamma\hat{v}=\mathsf{vis}$. Then honest leaves are valid, and anyone who holds valid pairs for the slots can produce a valid parent. An unfilled slot can hold a repeated child, or a claim in which $`U^{*}`$, $`V^{*}`$, $\hat{U}$ and $\mathsf{vis}$ are zero.

Moreover, take any set of nodes with distinct records, all of which satisfy $\mathrm{Hs}$ and $\mathrm{Vis}$. Let each of them either be top, with an opening that satisfies $\mathrm{Out}$, or have its claim in a slot of a member one level up. If the final relation has no extra clauses, this set is a witness of it.

*Proof.* We have $`\Vert z\Vert_{\infty}\le r\Omega B_{\iota}`$, the equations of $\mathrm{Out}$ follow by linearity, and $\mathrm{Vis}$ holds because $`\mathrm{Def}_W=0`$. Every integer in $`[-\beta_{\iota'},\beta_{\iota'}]`$ has $`u_{\iota'}`$ digits in $[-B,B]$ in base $\Delta$, so the parent's columns exist. The zero claim has the opening 0. The last statement is the definition of the final relation. ∎

So, before the final proof is made, a leaf can be cut without refolding and at no cost on chain. The final proof still processes the parent's messages for that slot.

## F. Details that matter

These remarks are informal, and the proofs above do not use them.

### Reasons for the model's choices

**A claim contains its node's digests.** Without them, many different nodes could share one slot, across different final proofs. Lemma 3(c) would fail, and the time bound of Lemma 5 uses it.

**Validators derive a leaf's type from its statement.** Otherwise a statement could be recorded under a merge type or a weaker leaf type, and the theorem would say nothing about it.

**The final relation has one node for each record.** Otherwise one valid leaf could cover all the statements.

**Extra clauses sit in the final proof, and read only leaves.** It is the final proof that decides which slots of a merge are active. The merge's statement is empty, so its first query cannot fix a list of clauses over those slots. And a merge whose children were all first accepted elsewhere is not needed, so nothing is extracted behind its data.

**Twins are defined only for $R\ge 1$.** With no rounds, two honest witnesses of one statement may carry different visible data. So a repeated record with $R=0$ may carry another $\mathsf{vis}$ in a later final proof, and a proof of the hypothesis of Corollary 2 must allow for this.

### What an instantiation must get right

**The hash $H$ must be cumulative, wide and unrelated to $G$.** Cumulative means that each digest covers all the messages so far. As for width, Section G assumes that a multicollision is as hard to find as for an ideal function. But [Joux](https://doi.org/10.1007/978-3-540-28628-8_19) observed that collisions in an iterated hash multiply: five successive collisions of the internal state give 32 messages with one digest. So the state must be about twice as wide as a 32-byte digest, as in Section J of [the page on aggregating hash-based proofs](native-challenge-aggregation.md).

**Each coordinate of $c$ needs bits of its own.** A hash gives bits, and in Section G neither $|C|$ nor $|\mathbb{F}|$ is a power of 2. The model covers this if we take the challenges to be the bit strings. Give each coordinate of $c$ and each element of $\mathbb{F}$ its own string, $e$ bits longer than its set needs, and reduce it modulo the size of the set. A class is then the set of strings that give one element of $C$. Each value has at most $1+2^{-e}$ times its uniform probability, and the Schwartz–Zippel lemma holds with the largest such probability in place of $1/|\mathbb{F}|$. So $\mu$ and the $\varepsilon_k$ of Lemma 8 grow by at most that factor, and the bound gains no term.

**The records $X$ must fix the extra clauses.** Suppose that the prover chooses which clauses appear, or that a clause refers to an unnamed or repeated slot. Theorem 1 still holds, but the hypothesis of Corollary 2 need not.

**Data that a relation reads must be bound before the batching challenge.** In the reference fold, every item has binding round 1. The proof of F3 uses this, since $`\mathrm{Bad}_1`$ depends on all the views.

**An output-checked type must encode field elements canonically.** Suppose that the hash is checked on bits that fix a field element only modulo $q$. Then a second representation can satisfy $\mathrm{Out}$ while $\mathrm{Hs}$ fails, which violates F5.

**A hiding leaf must never answer two challenges with one mask.** Two answers give away just what the extractor extracts. So a rollback, a cloned wallet or a nonce chosen by an untrusted host must not cause a mask to repeat.

## G. Parameters and costs

We put numbers to the reference fold, to show what the bounds give at one concrete choice. A [script](../../code/recursion/release-then-fold-extraction) computes [the figures](../../code/recursion/release-then-fold-extraction/bounds.out).

### An example tree

Take $N=64$, $\nu=10$, $\nu''\le 27$, a prime $q\approx 2^{40}$ with $q\equiv 5\pmod 8$, and $|\mathbb{F}|=q^4$. Let $C$ be the $5^{64}=2^{148.6}$ ring elements with coefficients in $[-2,2]$, so that $\Omega=128$, and let $B=7$.

A leaf has $r=8$ columns of bits, which hold a witness of $2^{19}$ bits, or 66 kB. It has one read item, and $R=4$ rounds, of which two take five sumcheck variables each. Its digests have 32 bytes, and $K=31$. A merge has $R=12$ rounds, 64-byte digests and $K=1$. At level 1 it has 1,024 slots. Above that we take either one level of eight slots, or eight levels of two. Each type has the fewest digits that Lemma 9 allows: 3 for a leaf, 6 at level 1, and 5 or 4 above. Level 1 sets the Module-SIS bound, $8\Omega\beta=2^{32.4}$, and without work bits also the error per query, $`\varepsilon^{*}=2^{-135.6}`$.

Where we use work bits, there are 10 in each round of a leaf, and 18 in the first and last rounds of a merge. Each try takes one call of $H$ and one query to $G$, so a leaf costs about $2^{13}$ hashes and a merge about $2^{20}$. These counts, and the sizes below, suppose that the encoding of $H$'s input puts $k$ after the length-prefixed messages and the nonce last. Then each message is hashed once, and a try costs one block of $H$.

### What we assume

**The hash.** For an ideal function with $n$ output bits, $t$ queries find $k$ inputs with one output with probability at most

```math
\binom{t}{k}2^{-n(k-1)}\le(t/\mathcal{W})^k,\qquad\text{where }\mathcal{W}=(k!)^{1/k}\,2^{n(k-1)/k}.
```

This $\mathcal{W}$ is a work factor, since $(t/\mathcal{W})^k\le t/\mathcal{W}$ for $t\le\mathcal{W}$. For a leaf, $n=256$ and $k=32$ give $2^{251.7}$. Counting collisions of the merges' digests as well, $`\mathcal{W}_{\mathrm{cf}}=2^{251.6}`$. We assume this generic value for the concrete $H$, and likewise the birthday bound $\delta=T^2/2^{257}$.

**The final proof.** We assume that $\kappa=Q_S2^{-128}+3Q_S^22^{-256}$ for $Q_S$ queries to $G_S$. This follows the shape of [Ben-Sasson, Chiesa and Spooner's](https://eprint.iacr.org/2016/116) bound for hash-based proofs, with an error of $2^{-128}$ per query and 256-bit digests. Their bound is for one statement fixed in advance, and their extractor may rewind the prover. Here the attacker chooses $X$, and $E_S$ may not rewind. Lemma 4 of [the page on aggregating hash-based proofs](native-challenge-aggregation.md) gives such an extractor, for all accepted proofs at once and with error at most this $\kappa$. It needs a final proof built like that page's block proof, with $X$ in its challenge queries and with 256-bit Merkle nodes and digests, from an oracle proof whose round-by-round knowledge errors, after grinding, sum to at most $2^{-128}$.

**The lattice problem.** We assume $`\mathcal{W}_{\mathrm{lat}}=2^{192}`$. The reference fold has one matrix. With several Module-SIS instances the value must cover their union (Section A), and each doubling of the number of equal instances costs half a bit in the lattice term. At rank $n_A=37$, the [core-SVP estimate](../../conventions.md#lattices) for the max-norm bound $2^{32.4}$ gives BKZ block size 739 and a classical cost of $2^{216}$, against 638 and $2^{186}$ for ML-DSA-65.

### The bounds

The table gives each bound in bits: the largest integer $b$ for which the total error is at most 1 at $Q=Q_S=T=2^b$. We count steps, hashes and units of lattice work alike. Extraction is Theorem 1, for all leaves. Supply integrity is Corollary 2, under its hypothesis and with $\mathcal{W}'=2^{128}$. The first figure in each column is without work bits, and the second with them.

| Levels of merges | Leaves in a tree | $\log_2\Phi_0$ | $\log_2f$ | Extraction | Supply integrity |
| --- | --- | --- | --- | --- | --- |
| 1 | 1,024 | 15.2; −2.0 | 17.3; −0.3 | 86; 95 | 55; 64 |
| 2 | 8,192 | 21.1; 3.1 | 23.1; 5.1 | 83; 92 | 52; 61 |
| 9 | 262,144 | 42.2; 24.2 | 44.3; 26.3 | 72; 81 | 41; 50 |

The lattice term decides the bits for extraction, which are about $`(\log_2\mathcal{W}_{\mathrm{lat}}-\log_2f)/2-1`$. However hard the lattice problem is, the hash terms keep them at 123 or below in these trees. With $K=1$ on a leaf's 32-byte digests, extraction would lose 31 to 34 bits. Supply integrity would lose only 1 to 3, since collisions of the ledger's own 256-bit hash already hold it near that level. The work bits must apply to every leaf type that can be needed, because the attacker chooses the type.

$T$ and $Q$ include all honest work and the extraction of every accepted final proof, and $T$ includes our bookkeeping. The wrapper can turn one query into 12, which count in $T$ and not in $Q$. In the attacker's own time that costs up to 1.8 bits, if the oracle's answers are sampled lazily, as they are read. A history of $2^{\theta}$ honest steps, with $\theta>b$, lowers a bound of $b$ bits to about $2b-\theta$ bits of queries, the honest ones included. For $\theta=60$, say $2^{35}$ leaves at $2^{25}$ steps each, extraction has room to spare, while the 52 bits for supply integrity become about 44. These leaves themselves make $2^{37}$ queries, or $2^{47}$ with work bits. At nine levels the 41 and 50 bits become 22 and 40, so for this history the bound on supply integrity is vacuous.

### What a useful fold would need

The digests take $4\times 32=128$ bytes per leaf and $12\times 64=768$ per merge. The messages are much larger. At rank 37 a wallet uploads about 280 kB. The final proof must hash and check the messages of every active node, about 240 kB per leaf, against 66 kB for the witness itself. The check $\mathrm{Vis}$ also evaluates $`\tilde{\Lambda}_{j,t}(\xi)`$, which in general takes time linear in the leaf's circuit.

This leaf is small. Its $2^{19}$ bits hold every wire and helper bit of its circuit, which is room for about $2^{18}$ gates, or about 23 BLAKE3 compressions with one linear constraint for each addition. [A payment of 681 compressions](../short-proofs/blake3-leaf-proof.md) needs $\nu=15$, with one more round in a leaf and five more in a merge. The table of bounds stays as it is. The witness grows to 2.1 MB and the upload to 4.1 MB, while the final proof checks about 260 kB per leaf. Hashing those still costs more than the payment does. [TurboSHAKE256](https://eprint.iacr.org/2023/342), whose 512-bit capacity gives $H$ the width that Section F asks for, absorbs them in about 1,900 permutations, with five times as many AND gates as the 681 compressions.

The simplest alternative is also in our model. Let every leaf be top and have $R=0$, so that it hands its bare witness to the final proof. Then $f=f_h=\Phi_0=\delta=0$, and there are no digests on chain. The same $\kappa$ gives 126 bits, for both extraction and supply integrity. This hides nothing from the prover of the final proof, but neither does the reference fold. To be worth its digests and its lost bits, a fold has to hide the leaf's witness and be cheap to merge.

That means taking the long messages out of the final proof, and the model has room to do so. A node could commit to them as read items, and leave their checks to its parent. Theorem 1 covers such a fold once it is shown to meet F0–F5. Making a type output-checked would not be enough on its own. That passes up the check of its digests, but its messages then lie inside its parent's, so the final proof still hashes them under some digest.

One could also join the transcript of the top fold with that of the final proof. That lies outside the model of Section A: cuts are no longer free, and Theorem 1 gives no bound.

**Open problem.** Find a lattice fold that satisfies F0–F5, hides a leaf's witness from the aggregators, and leaves the final proof little to check.
