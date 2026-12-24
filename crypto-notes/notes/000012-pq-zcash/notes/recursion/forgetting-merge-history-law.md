# Merges that forget their children pay for their history

In Tachyon, [anyone can merge proofs and take them apart again](../../goals.md#r26), at any depth, by folding over curves. A proof that has been merged [is simply stripped](../../goals.md#r27), and the merge leaves no bytes on chain.

Recursive proofs usually lose their history by computing the Fiat–Shamir hash inside a circuit. That step leaves the random-oracle model, so [extraction is assumed rather than proved](../../07-recursion.md). Here we ask what merging costs if the hash stays outside every circuit. We find that, in a model of such merges, the bytes on chain depend on how the payments were merged, and not only on how many of them remain. The result is conditional. It holds for merges whose hash inputs are unpredictable, whose bodies are bound by commitments and have fresh entropy, whose bodies can be extracted by rewinding only their ancestors, and whose tree does not take its shape from the hash's answers. It also supposes that the parties carry only a few bodies, and are not handed back those of removed payments.

## The idea

Think of the wallets' proofs as the leaves of a tree, and of the merge proofs as its nodes. The bulk of each proof is its *body*. A node proves that its children's bodies pass their checks, and those bodies can then be forgotten. [Our Module-SIS merge](module-sis-forgetting-merge.md) is of this kind. But with the hash in no circuit, a node cannot prove that its children's challenges came from the hash. That is left to the final verifier, which repeats every node's hash queries and so has to be told what was hashed. We call the short string that tells it a *name*. Bodies go, and names stay on chain.

While all the payments remain, they share the cost of the names. Now suppose that payments arrive one at a time, and that each is folded into a running proof as it comes. After 4,096 have arrived, a miner wants only the first, and *cuts* the others. That payment lies under 4,095 nodes, and it takes all their names into the block.

It helps to carry more than one body. With room for two, we can leave a deep node alone and collect new arrivals beside it. The first three arrivals fold into one node and the next two into another, which puts five leaves at depth 1. The sixth finds no room, so we fold everything into a node of depth 2 and start again beside it. Depth 3 comes with the tenth arrival, and depth 4 with the fifteenth. After 4,096 arrivals the depth is only 89.

Could a cleverer scheme escape the cost? It might shorten the names, or move a surviving leaf to a shorter path, or arrange the tree better in the first place. We bound each of these in turn.

- **Names cannot be shortened much.** A verifier with $q$ queries that must find many hash inputs, each holding $s$ fresh random bits, has to be given about $s-\log_2 q$ bits for each (Theorem 2).
- **Only what is carried can be moved.** If a leaf or node can still get a new parent, then its body can be extracted from what the parties hold. When each body has fresh entropy, few of them fit (Theorem 5).
- **Few bodies force depth.** With room for a small number $k$ of bodies, $n$ arrivals force depth about $`(k!\,n)^{1/k}`$. A simple policy meets the exact bound (Theorems 6 and 7).

Together these give the *history law* (Theorem 8). After $n$ arrivals there is a payment that, if it alone survives, needs the names of about $`(k!\,n)^{1/k}`$ nodes. Depth can be much greater when the proofs being merged overlap (Theorem 9). And to be able to undo any number of merges without a trace, one must carry, for each of them, roughly as much information as its fresh inputs left in its body (Theorem 11).

The cut itself can be cheap. In Section J it needs no proving, and leaves only a *token* made of a hash tag and one field element. Under that section's hypotheses, a 32-byte token gives 120 bits of security against finding another child that matches it, and 34 bytes give about 128 (Theorem 14). This is the token's share of the error at one node, and the node's own soundness error comes on top. The analysis is nearly tight, since a birthday attack on our 32-byte token takes about $2^{127.5}$ tries (Theorem 15).

How much does history cost in bytes? Section K works this out for assumed sizes. Let 4,096 payments arrive one at a time, and let only the deepest survive. If a mergeable proof of about 1 MB has room for one node and three leaves, the survivor lies at depth 1,024. At 72 bytes per node, its path takes 74 kB on chain in names alone. Room for a second node brings that down to depth 44 and 3.2 kB.

Our lower bound is smaller, and fades quickly. On the entropies assumed in Section K, it forces depth 28 when 1.3 MB are carried, but only depth 4 at 3.2 MB. As a bound on bytes it is vacuous for a single survivor, because it counts the final proof too, and a proof of 100 kB already meets it. It bites when a block takes survivors from many separate histories. With 256 of them at depth 28, it asks for 435 kB.

All proofs here are for classical oracle queries. For one variant of our Module-SIS merge, with long names, Section D sketches how binding, and extraction along paths up to a fixed length, follow from the theorems on its page, given a final proof from which the bodies of tops can be read. The unpredictability of names, the entropy of bodies and the token's hypotheses on the merge that uses it remain assumptions. So do binding and extraction for the merge with short names that Section K assumes, and the byte figures rest on all of these. Section L says which designs escape the law, and what is proved in Lean.

## A. The model

Throughout, $G$ is a random oracle, and no proved relation evaluates it. Its inputs, which we call *points*, are typed and injectively encoded. Statements and witnesses are drawn efficiently and independently of $G$. Symbols that this section does not define are local to their own sections.

### Schemes and scripts

An *object* is a mergeable proof with everything that travels with it. A scheme has five algorithms. Leaf makes an object from a statement $x$ and its witness $w$. Merge combines objects. Cut deactivates a set of leaves, and those that remain are *active*. Check tests an object, and Seal makes a final proof $\pi$ from it.

An object carries permanent data, which will go on chain, and a transient body of bounded size. It may also carry *riders*, which are transient data for each leaf from which the permanent data are recomputed.

The final verifier $V$ reads the active statements and a string of at most $B$ further bits, which includes the permanent data and $\pi$. This $B$ is what we want to bound. The verifier makes at most $q$ queries, has independent randomness, and rejects an honest run with probability at most $\gamma$.

A *script* is a fixed sequence of Leaf, Merge and Cut *events*, run by parties who pass only objects to one another. We write $X$ for the list of all its statements. We write $W_e$ for the fresh randomness that enters at event $e$, including the witness and randomness of a new leaf. The $W_e$ are independent given $(G,X)$.

A *time* $T$ lies between two events. All that the object under study carries at that time (body, permanent data and riders) makes up a string $M_T$, padded to a fixed length $|M_T|$. Whatever else later parties receive is a string $\mathrm{aux}$. It may be empty, or hold removed objects or other live ones.

### The node model

The theorems of Sections B and C hold for any such scheme. For the history law we need to know how an object is built.

In the *node model*, an accepted structure is a directed acyclic graph of *records*. A record is the lasting part of a leaf or of a merge *node*. A node has at most $f$ *child slots*, and $f$ is the *fan-in*. Each node is made within one event. A cut may drop nodes as well as leaves, and the nodes that remain in the structure are *active*.

A node has one point for each of its $R$ rounds, $y_1,\ldots,y_R$. Each is given by a permanent string, its *name*. The node may also end with a *closing point*, which has no name. The verifier asks all the points of every active node. The points that Seal asks have a type of their own.

The points are strung together by hashing, as usual. Every answer holds a uniform *tag* of at least $\theta$ bits, and each point after the first contains the tag of the point before it. The last tag of a record is its *link*, and the first point of a node contains the link of each child. An answer may also hold *work bits*, which $V$ requires to be zero, so that the prover has to grind for them.

A body is *valid* for a record if an oracle-free predicate accepts it, and its *core* is the part that binding fixes. An *item* is a record together with its body, and a leaf's item is called *raw*. To *fold* some items is to make a node with them as children. A *top* is a record whose body is in hand or is covered by the final proof.

We use two hypotheses on such a scheme. The first says that a record binds its body.

**(U) Unique cores.** Two valid bodies with different cores for one record give a solution to a problem from a fixed list, such as finding a collision or a short kernel vector. If the scheme tolerates collisions, a second-preimage problem joins the list.

The second says that a forgotten body can be recovered by rewinding only the nodes above it.

**(E) Extraction from above.** Let $\mathcal{A}$ be efficient, and deterministic given its randomness $\omega$ and the oracle table. It outputs a structure, and either $\bot$ or a *selected path* $v_0,v_1,\ldots,v_d$ of active records of an accepted structure, in which each record is a child of the next and $v_d$ is a top. The extractor runs $\mathcal{A}(\omega,G)$, and then $\mathcal{A}(\omega,G_j)$ for further tables $G_j$. Each $G_j$ differs from $G$ only at points of the records $v_1,\ldots,v_d$ of paths selected in earlier runs, and each programmed answer has a fresh uniform tag. Of each run, the extractor reads only the output and the queries of Seal's type. Except with probability $\varepsilon_E$, if the first run selects a path, the extractor outputs a valid body for $v_0$. We write $Q_E$ for the expected number of answers that are seen in all the runs or are programmed.

[Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) analyze extractors of the kind (E) assumes, which reprogram individual points of a table. Other extractors fork a run and resample everything after the fork. Ours for [nodes that keep one symbol](kept-symbol-merge-node.md) is one of these, and under that page's hypotheses it obtains a child's body by forking only at the parent and its ancestors. For such extractors we use a variant of (E).

**(E′) Forking from above.** This is (E) with other reruns. Let $\mathcal{A}$ draw all statements and witnesses first, and its other randomness and the oracle's answers as it goes. Each further run takes an earlier run and a point $y$ of one of the records $v_1,\ldots,v_d$ on the path that it selected. It repeats that run until $y$ is first asked, keeps some blocks of the old answer, and draws the other blocks, all later randomness and all later fresh answers anew. A tag lies within one block. The extractor may also read the whole log of a run, but only to test an event, Unclean, on which it discards the run.

After a cut, a node that remains may still contain the link of a removed leaf. One could ask for more. A *strong unmerge* takes the removed leaves as input, and returns a structure in which no active node contains the link of a removed leaf. Section H bounds what must be carried to allow that.

## B. Names cost bits

Suppose that a point holds $s$ fresh random bits. A verifier with $q$ queries can find about $\log_2 q$ of them by trying candidates, and has to be told the rest. We show that many such points cannot be described much more cheaply together than one at a time, however the verifier's string is encoded.

Mark $m$ random sets of points $Z_1,\ldots,Z_m$. For the history law each is a single point, and in Section C each holds the points of one event. A procedure *hits* $i$ if it asks a point of $Z_i$.

**(J) Joint unpredictability.** Let $`p=q2^{-s}<1`$. For every procedure with $q$ queries that depends only on $G$, $X$ and independent randomness, and for every $`S\subseteq\{1,\ldots,m\}`$, all members of $S$ are hit with probability at most $p^{|S|}$.

This holds when each set brings fresh randomness of its own.

**Lemma 1 (fresh randomness gives joint unpredictability).** Let $`W'_1,\ldots,W'_m`$ be blocks of randomness such that $Z_i$ is a function of $`(G,X,W'_{\le i})`$. Suppose that $`\Pr[y\in Z_i\mid G,X,W'_{<i}]\le 2^{-s}`$ for every point $y$ and every value of the condition. Then (J) holds.

*Proof.* Fix $G$, $X$ and the procedure's randomness. This fixes the at most $q$ points that it asks, and its randomness has no effect on the distribution of the blocks. Given $`W'_{<i}`$, the hits below $i$ are fixed, and $i$ is hit with probability at most $q2^{-s}$. Apply this to the members of $S$ in turn, from the largest down. ∎

The verifier is not such a procedure, because its string depends on the provers' randomness. But it is one for each fixed string, and there are fewer than $2^{B+1}$ strings to choose from.

**Theorem 2 (names cost bits).** Under (J), the expected number of marked sets that $V$ hits is at most $(B+1+m)/(s-\log_2 q)$. If $V$ hits each of them except with probability $\delta$, then

```math
B\ge m\big((1-\delta)(s-\log_2 q)-1\big)-1.
```

*Proof.* Run $V$ on a fixed string $\beta$ of at most $B$ bits. Let $h_i(\beta)$ indicate that it hits $i$, and put $h(\beta)=\sum_ih_i(\beta)$. Then $p^{-h(\beta)}=\prod_i(1+(1/p-1)h_i(\beta))$. Expanding the product and applying (J) to each term shows that its mean is at most $\sum_S(1/p-1)^{|S|}p^{|S|}\le 2^m$. Now let $`\beta^{*}`$ be the real string. By Jensen's inequality,

```math
\mathbb{E}[h(\beta^{*})]\log_2(1/p)\le\log_2\mathbb{E}\,p^{-h(\beta^{*})}\le\log_2\sum_{\beta}\mathbb{E}\,p^{-h(\beta)}<B+1+m.
```

This is the first claim, since $\log_2(1/p)=s-\log_2 q$. For the second, substitute $`\mathbb{E}\,h(\beta^{*})\ge(1-\delta)m`$. ∎

To apply Lemma 1 to all $R$ points of a node, each needs a fresh block of its own, from a salt or a fresh input. Without salts an event brings just one block, so the factor $R$ in our bounds on bytes calls for $R$ salts. A deterministic merge of old objects has no fresh block at all, and (J) must then be shown for the particular scheme.

For the figures in Section K we take $s$ to be the length of a name less the number $g$ of work bits. A 192-bit name with 14 work bits then costs about $192-14-13-1=164$ bits, if the verifier makes $2^{13}$ queries. This $s$ is an estimate, for a typical $G$ and salts longer than the name. Lemma 1 needs its bound for every $G$, so (J) with this $s$ is an assumption.

Since $B$ includes the final proof, the theorem says nothing new until the names outweigh that proof. Sometimes the two costs provably add. If set $i$ has its own bound $p_i$, and (J) holds with $`\prod_{i\in S}p_i`$, the same proof gives $\mathbb{E}\sum_ih_i\log_2(1/p_i)\le B+1+m$. So names add to the authentication paths of a Merkle-based final proof, provided that (J) covers both. Whether they add to a general final proof is open.

Others have met the same obstacle in other settings. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) compress a batch of Schnorr signatures to about half its size, and give evidence that doing better means proving statements about the hash. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) show, under mild conditions, that a random oracle alone does not give incrementally verifiable computation. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out succinct arguments in the random-oracle model for computations that query the oracle. In these notes, [the lower bounds for batches](stub-batching-barriers.md) say what each wallet proof must add on chain, for a similar reason.

## C. Which events must any verifier hit?

In the node model, $V$ asks every named point by definition. Could some other scheme let it skip an event's points altogether? The two theorems here hold for every scheme, and they show how far a proof without the node model gets. The history law does not use them.

We need two definitions. *Common points* are those that anyone can find: a fixed set, and the points computed from one statement alone. We write $Y_e$ for the set of other points that are first asked during event $e$.

In the *soundness game*, the adversary gets a statement $x$ from a distribution $\mathcal{D}$, and no witness. It wins if $V$ accepts with $x$ active, and $\varepsilon$ bounds its success at the running time stated. Here $\mathcal{D}$ is either a distribution on false statements, or the honest distribution of a relation whose witnesses are hard to find. We need the second kind because almost every statement of a spend or output relation is true.

If the verifier never looks at an event's points, then nothing holds the prover to the oracle's answers there. It might as well make them up.

**Theorem 3 (the prover can choose a missed event's challenges).** Let $Y$ be the union of the $Y_e$ over an interval of events that ends at $T$. Let $F_i$ be an efficient future that cuts all the leaves present at $T$ except leaf $i$, may add leaves of its own, and makes a final proof. Suppose that $V$ then asks a point of $Y$ with probability at most $\delta$.

Define a verifier $`V_i^{*}`$ that reads $x_i$ and a message $(M_T,\mathrm{aux},\tau)$, where $\tau$ is a finite table of answers at points that are not common. Let $G'$ equal $\tau$ where that is defined, and $G$ elsewhere. The new verifier runs $F_i$ and $V$ under $G'$, and accepts if $V$ accepts, with $x_i$ active, without asking a point in the domain of $\tau$.

Then $`V_i^{*}`$ has soundness error $\varepsilon$, taken at the prover's time plus that of $F_i$. A prover who knows the witnesses, and answers all of $Y$ with its own randomness, is accepted with probability at least $1-\delta-\gamma$, on average over the script's inputs.

*Proof.* For soundness, run the cheating prover and then $F_i$ under $G'$, which is efficient, and output what $V$ reads. When $`V_i^{*}`$ accepts, $V$ behaves under $G$ just as under $G'$, so this wins the soundness game.

The honest prover runs the script up to $T$, answers each point of $Y$ with fresh uniform randomness, and records the answer in $\tau$. Every point gets an independent uniform answer when it is first asked. So $G'$ is uniform, and the run under $G'$ has the real distribution. ∎

When $\mathrm{aux}$ is empty, one message serves every such leaf $i$. A scheme whose verifier misses events thus yields an aggregate proof in which the prover chose those events' challenges. It is a one-shot aggregate, with a private-coin verifier for each leaf, and not a mergeable object. We have bounds on some aggregates like it: Section F of [message-free merges](message-free-merges.md) treats a class with linearly checked lattice commitments, and Theorems 3 to 5 of [the barriers to merging hiding proofs](mergeable-hiding-accumulation.md) treat related objects in their own models. Whether such aggregates exist in general is open, and this is where a proof without the node model stops.

One kind of event can rarely be missed. Call an event *erasing* if what is carried after it can be simulated without some leaf's witness, by programming the event's points, as in a proof of zero knowledge. If the verifier avoided those points, the simulator would be a forger. The theorem allows the simulation to be imperfect, by $\kappa$ bits of Kullback–Leibler divergence.

**Theorem 4 (erasing events are hit).** Fix an event $e$, the time $T$ after it and a leaf $i$. Let an efficient simulator get $x$ from $\mathcal{D}$, uniform answers and no witness, and output $(M_T,Y,\mathrm{aux})$. Let $G'$ be $G$ with these answers on $Y$. Suppose that $(G',x,M_T,Y,\mathrm{aux})$ is $\delta$-indistinguishable from a distribution $\nu$, with $`\varepsilon+\delta<1`$. Suppose also that the honest distribution $\mathrm{hon}$ of $(G,x_i,M_T,Y_e,\mathrm{aux})$ has $\mathrm{KL}(\mathrm{hon}\Vert\nu)\le\kappa$ bits.

For efficient later parties, let $\zeta$ be the probability that $V$ accepts with $x_i$ active and asks no point of $Y_e$. Then $\zeta\le\varepsilon+\delta$ if $\kappa=0$, and in general

```math
\zeta\le\frac{\kappa+1}{\log_2(1/(\varepsilon+\delta))}.
```

*Proof.* Call the outcome that $\zeta$ measures a miss. Given a sample, we can test for a miss efficiently by running the later parties and $V$. Let an adversary run the later parties on the simulator's output, under $G'$. On a miss $V$ avoids $Y$, so it accepts under $G$ too, and this has probability at most $\varepsilon$. Hence a miss has probability $\zeta'\le\varepsilon+\delta$ under $\nu$. If $\kappa=0$, then $\zeta=\zeta'$. In general the data-processing inequality gives

```math
\kappa\ge\zeta\log_2\frac{\zeta}{\zeta'}+(1-\zeta)\log_2\frac{1-\zeta}{1-\zeta'}\ge\zeta\log_2\frac{1}{\zeta'}-1,
```

since binary entropy is at most 1. ∎

So if $D$ events are erasing for leaves that stay active, and their sets $Y_e$ satisfy (J), then Theorem 2 applies with $m=D$ and with $\gamma+\zeta$ as the probability of missing each. This counts one hit per event. To count $R$ hits would take a simulator for each round. Whether a node with the costs of Section K can be erasing is open.

## D. Only what is carried can be moved

A surviving leaf would cost little if we could take it, or one of its low ancestors, and hang it under a new node near the top. We show that this is possible only if the old body is, in effect, still there.

The reason is the extractor. If an old record gets a new parent, then (E) recovers its body by rewinding that parent and the nodes above it. All of these are new, so the rewinding never disturbs the past, and every rerun passes through the same carried string $M_T$. We can therefore run the extractor from that string, without knowing how it was made. So $M_T$ encodes the body, and a short string can encode only a few bodies that each have fresh entropy.

To say this exactly, fix a time $T$ before which Seal has not been run. Let $L$ be the set of points asked before $T$, and let $Q_0$ bound its size. Let $u$ be a record made honestly before $T$, with a valid body whose core is $o_u$.

We have to tell the new parents of $u$ from the old ones, and a parent is known by its first point. So let $O_u$ be a set that contains, for every oracle table, every first point in $L$ that holds the link of $u$ and has zero work bits. *Advice* for $u$ is an efficient $\ell$-bit function of the run before $T$ that, together with $(M_T,\mathrm{aux},G,X)$, efficiently gives the record $u$ and such a set $O_u$. If $M_T$ holds the records of $u$ and of its old parents, and no attempt was aborted, then $\ell=0$.

The item $u$ is *usable* if it can still become a top or get a new parent. That is, efficient parties who hold $(M_T,\mathrm{aux})$ and fresh randomness output, except with probability $\gamma$, an accepted structure with a path of active records $u=v_0,\ldots,v_d$ to a top, in which $d=0$ or the first point $y_1(v_1)$ lies outside $O_u$.

**Theorem 5 (usable bodies take up room).** Assume (U) and (E).

(a) If $u$ is usable, then $o_u$ can be computed from $(M_T,\mathrm{aux},G,X)$ and the advice, except with probability

```math
\eta=\gamma+\varepsilon_E+\varepsilon_U+fQ_0Q_E2^{-\theta}.
```

Here $\varepsilon_U$ is the success probability of the solver, built in the proof, for the problems of (U).

(b) If $u_1,\ldots,u_j$ are usable from one $\mathrm{aux}$, and $j\eta\le 1/2$, then $`(o_{u_1},\ldots,o_{u_j})`$ has average min-entropy at most $|M_T|+j\ell+1$ given $(G,X,\mathrm{aux})$.

(c) Suppose that the usable items can be ordered so that each core has guessing probability at most $2^{-H}$, for every value of $G$, $X$, $\mathrm{aux}$ and the earlier cores, where $H>\ell$. Put

```math
k=\frac{|M_T|+1}{H-\ell}.
```

If $(k+1)\eta\le 1/2$, then at most $k$ items are usable.

(d) Suppose that $(M_T,\mathrm{aux},G,X)$ and the advice also give a set $L'\subseteq L$, and that computing $u$, $O_u$ and $L'$ asks only points of $L'$. Let $\varepsilon_L$ be the probability that some run of the extractor is unclean, or asks a point of $L\setminus L'$ after $T$. Then (a) to (c) hold with (E′) in place of (E), and with $\varepsilon_L$ added to $\eta$.

*Proof.* (a) Let $\mathcal{A}$ run the script up to $T$ and then the later parties. It selects the path only if the structure is accepted, $v_0=u$, and either $d=0$ or $y_1(v_1)\notin O_u$. Apply (E) to $\mathcal{A}$.

The one danger is that a new tag happens to appear in an old point. The points of $L$ have at most $fQ_0$ tag fields. Let Bad be the event that, in some run, one of these fields equals the tag of a programmed answer, or of an answer first seen at a point outside $L$. Each such tag is uniform given all that came before it. Summing over the answers in order, Bad has probability at most $fQ_0Q_E2^{-\theta}$.

Unless Bad occurs, no point of $L$ is ever programmed. We show this by induction over the runs. If $G_j$ agrees with $G$ on $L$, the run repeats the first one up to $T$. Suppose that it selects a path with $d\ge 1$. The point $y_1(v_1)$ contains the link of $u$, has zero work bits and lies outside $O_u$, so it lies outside $L$. Every further point of $v_1,\ldots,v_d$, closing points included, contains the tag of an earlier one of these points. That earlier point lies outside $L$, and so, without Bad, does this one. Only such points are programmed in later runs.

So without Bad, every run passes through the same $(M_T,\mathrm{aux})$ and the same advice. Its output and its queries of Seal's type, which are all that the extractor reads, come from the part after $T$. Our decoder draws the later randomness from its distribution given $(G,X)$, which is independent of the past, and runs the extractor on the later part alone. Without Bad it returns what the extractor returns.

It remains to see that this valid body has the honest core. The solver runs $\mathcal{A}$ and the extractor. It knows the honest body, and applies (U) if the two cores differ.

(b) With probability at least $1/2$, all $j$ decoders are right. Guess $M_T$ and the advice strings uniformly, and run the decoders. This finds all the cores with probability at least $2^{-|M_T|-j\ell-1}$.

(c) Suppose that at least $j=\lfloor k\rfloor+1$ items are usable, and take the first $j$. By conditioning on the earlier cores in turn, any guess of all their cores from $(G,X,\mathrm{aux})$ is right with probability at most $2^{-jH}$. With (b) this gives $jH\le|M_T|+j\ell+1$. So $j\le k$, a contradiction.

(d) Take $\mathcal{A}$ and Bad as in (a). A tag that a fork keeps was uniform when it was first drawn, so Bad has the same bound. Unless Bad occurs, the induction of (a) shows that the points of $v_1,\ldots,v_d$ lie outside $L$ in every run. So every fork comes after $T$, and every run has the same past. After $T$, a run answers the points of $L$ by $G$, and a point outside $L$ gets a uniform answer, independent of the past, when it is first asked. The decoder does not know $L$. It draws the later witnesses once, answers the points of $L'$ by $G$ and all others by its own lazy sampling, forks as the extractor does, and discards no run. Give it the same randomness as the extractor's runs use after $T$. Then the two agree unless Bad or the event of $\varepsilon_L$ occurs. The solver and parts (b) and (c) are unchanged. ∎

The condition in (d) says that the later parties can tell old points from new. It holds for honest parties when $M_T$ and $\mathrm{aux}$ hold the names of their records. Let $L'$ be the points of those records, all of which the script may as well ask before $T$. The other points that are asked later belong to Seal or to new records. If the first point of a new record equals any given point with probability at most $2^{-\sigma}$, as a fresh salt or leaf ensures, then outside Bad a point of $L\setminus L'$ is asked with probability at most $Q_0Q_E2^{-\sigma}$.

*The Module-SIS merge, in a sketch.* [That merge](module-sis-forgetting-merge.md) fits the node model if a record is taken together with its symbol. The link query is then the record's last point, the symbol is its name, and $\theta=112$. Take the variant of its Corollary 14, in which the queries hold the 128-byte preimages of the digests. There part (vi) of its Theorem 1 is (U), with the word of a body as its core. Its statements travel inside nodes, so every item is a node. For (E′), let $\mathcal{A}$ select only paths of length at most a fixed $D$, cut every slot off the selected path, which needs no proving, and name $v_0$. The solver in the proof of its Theorem 2 obtains a valid body for $v_0$ by decoding $v_1$ from its symbols and going down one level. That procedure is our extractor. It fails with at most the error of that theorem at this $D$, plus the error of reading a sealed top from the output and Seal's queries, and its Lemma 13 bounds the reruns. Both steps fork only at points of $v_1$. They read the log to test the events of its Lemma 10 and to rank the link queries that share a tag, so we take Unclean to be a failure of those events or a repeated tag. With $Q$ queries in a run, that adds a term of order $QQ_E2^{-112}$.

The entropy $H$ depends on how the parties merge. It is at most the entropy of a node's fresh leaves and randomness. It is 0 for a second node made on the same leaves without fresh randomness, and for a deterministic merge that is kept beside its inputs. So part (c) covers policies that keep no such copies. An item that covers only a few leaves may also have little entropy, which Theorem 6(iii) will allow for.

A leaf that expands a secret seed through $G$ has only as much entropy as its seed and witness. For such leaves we run the script with true randomness in place of the expansion. The other parties see the same distribution unless they ask a point that holds a seed, and the probability of that joins $\gamma$. Leaves whose bodies reveal their seeds escape this argument.

Short tags weaken the last term of $\eta$. With the token of Section J we have $\theta=95$ at 32 bytes, or 67 for the 28.5-byte variant in Section K. For scale, take the extractor sketched above, which collects $\nu$ symbols to decode $v_1$. With the fixed shapes of Section F and one choice of survivors, $v_1$ is the same node of the script in every run. So the forks at which it is read have total weight about 1, and Lemma 13 of the Module-SIS merge gives $Q_E$ of about $7\nu Q$. Take 256 chains of 4,096 leaves, with $f=2$, two nodes per leaf and no work bits. Let paths have length up to $D=36$, enough for the depth 28 of Section K and eight levels that join the chains. Then $\nu$ is about $2^{31}$, $Q$ and $Q_0$ are about $2^{23}$, and [the term is](../../code/recursion/forgetting-merge-history-law/parameters.out) about $2^{81-\theta}$. That is small at $\theta=112$ and 95, and void at 67, even before work bits raise $Q$.

## E. The slot law, and a policy that meets it

Theorem 5 leaves an object with room for about $k$ items, which we call its *slots*. How deep must the tree then grow? This is a question of counting alone, and we put it as a game.

### Leaves that arrive one at a time

In the *touch game*, leaves arrive one at a time, each at depth 0. After an arrival, the policy makes any number of *touches*. A touch stands for a new node. It takes a set of leaves, raises the depth of each by 1, and becomes their *last event*. The set can be any at all, so the game allows more than folding whole items.

The leaves fall into *classes*, each of which stands for an item that has to be carried. A *node class* is a non-empty set made of all the leaves with the same last event. An untouched leaf is a *raw class* by itself. A constraint on the classes must hold after each arrival, once its touches are done. We write $N(D,k)$ for the largest number of arrivals that a policy can handle with every depth at most $D$.

With two slots, the policy that we described at the start handles 2, 5, 9 and 14 arrivals at depths 0, 1, 2 and 3. These are the triangular numbers less one, and in general we get binomial coefficients. The reason is that a leaf that reaches depth $D$ can never be touched again, so its class holds a slot for good. Before that moment the policy was playing with one level fewer, and after it the policy plays with one slot fewer. This is Pascal's rule.

Define $D(n,k)$ as the least $D$ with $\binom{D+1+k}{k}>n$. By part (i) below, it is the depth that $n$ arrivals force on $k$ slots. Parts (ii) and (iii) are for leaves that are much smaller than nodes, so that a few can be carried without a slot.

**Theorem 6 (the slot law).**

(i) If there may be at most $k$ classes, then $N(D,k)=\binom{D+1+k}{k}-1$.

(ii) If there may be at most $k$ node classes and $c$ raw leaves, then $N(D,k)=(c+1)\binom{D+k}{k}-1$.

(iii) If some set of at most $k$ node classes must cover all but at most $c$ leaves, then $N(D,k)$ is as in (ii).

(iv) In any run of $n$ arrivals, at most $N(d,k)$ leaves end at depth at most $d$. So the mean depth is at least

```math
\bar{D}=\frac{1}{n}\sum_{d\ge 0}\max\big(0,\,n-N(d,k)\big).
```

Under the constraint of (i), with $D\ge 1$ and $n=\binom{D+1+k}{k}-1\ge 1$, this exceeds $(kD-1)/(k+1)$.

(v) For $n,k\ge 1$, $`(k!\,n)^{1/k}-k-1<D(n,k)\le(k!\,n)^{1/k}-1`$.

For 4,096 arrivals, the first few slots matter most:

| Slots $k$ | 1 | 2 | 3 | 4 | 10 |
| --- | --- | --- | --- | --- | --- |
| Depth $D(n,k)$ | 4,095 | 89 | 27 | 15 | 5 |

*Proof.* We will often delete some leaves from a run. The touches that followed a deleted arrival are then counted with the last arrival that remains before it. No remaining depth changes. Each of the three constraints still holds, because it is tested at times when it held before, and deleting only shrinks classes.

*The upper bounds in (i) and (ii).* Let $D,k\ge 1$. If no leaf reaches depth $D$, the run has at most $N(D-1,k)$ arrivals. Otherwise let $\tau$ be the first arrival after which some leaf has depth $D$, so that $\tau-1\le N(D-1,k)$. That leaf is never touched again, so its node class persists and holds no later arrival. The later arrivals, taken alone, therefore form a run with $k-1$ in place of $k$. Hence $F=N+1$ obeys

```math
F(D,k)\le F(D-1,k)+F(D,k-1).
```

In (i) the base cases are $F(0,k)=k+1$ and $F(D,0)=1$. In (ii) both are $c+1$, since no touch is possible. Pascal's rule gives the bounds.

*The upper bound in (iii).* Here a small class need not hold a slot, so we work back from the final classes. Put $\Phi(D,k)=(c+1)\binom{D+k}{k}$, and induct on $D$. At $D=0$ there are at most $c$ arrivals. For $D\ge 1$ we claim that if a run obeys the constraint with $m+j$ classes, and its $n'$ leaves all end in at most $j$ node classes, then

```math
n'\le\Phi(D,m+j)-\Phi(D,m).
```

We prove the claim by induction on $j$, and $j=0$ forces $n'=0$. Among the final classes, take the one whose touch $e$ is earliest. If it has at most $c$ leaves, delete them and use the claim for $(m+1,j-1)$. This is enough, since $\Phi(D,m+1)-\Phi(D,m)=\Phi(D-1,m+1)>c$.

Otherwise, let $e$ follow arrival $\tau$. Every leaf is touched at $e$ or later, so the run that stops before arrival $\tau$ has depth at most $D-1$, and $\tau\le\Phi(D-1,m+j)$. At each later test the class of $e$ has more than $c$ leaves, so it must be one of the covering classes, and it holds no later arrival. The claim for $(m,j-1)$ then bounds the later arrivals by $\Phi(D,m+j-1)-\Phi(D,m)$. Adding the two bounds by Pascal's rule proves the claim.

Now delete the at most $c$ leaves that are uncovered at the end, and take $m=0$ and $j=k$. This gives $N\le c+\Phi(D,k)-(c+1)$, as required.

*Equality.* In (i) it follows from Theorem 7(a) below. For (ii), with $D,k\ge 1$, touch each batch of $c+1$ raw leaves once, and play the policy of (i) for depth $D-1$ on the batches. This handles $\binom{D+k}{k}-1$ batches and $c$ more leaves. Two touches after one arrival can be joined into one without raising any depth, so the policy makes one node for every $c+1$ leaves. The constraint of (ii) implies that of (iii), so equality holds there too.

*Part (iv).* For the first claim, delete the leaves that end deeper than $d$. The sum of all the depths is the sum over $d\ge 0$ of the number of leaves deeper than $d$, which gives $\bar{D}$. Put $C_d=\binom{d+1+k}{k}$. When $n=C_D-1$ we have $`n\bar{D}=\sum_{d<D}(C_D-C_d)`$. Since

```math
\sum_{d<D}C_d=\binom{D+1+k}{k+1}-1=\frac{C_D(D+1)}{k+1}-1,
```

this equals $C_D(kD-1)/(k+1)+1$.

*Part (v).* For $D=D(n,k)$ we have

```math
\frac{(D+1)^k}{k!}\le\binom{D+k}{k}\le n<\binom{D+1+k}{k}\le\frac{(D+1+k)^k}{k!},
```

and it remains to take $k$-th roots. ∎

Part (iv) holds for each value of a policy's randomness, so it covers randomized policies too.

The count in part (i) is known from another problem: how often users must fetch updates while a short public digest absorbs new entries. [Mahmoody, Qi and Rahimi](https://eprint.iacr.org/2022/1285) prove it, with the same binomial coefficient, in their Theorems 3.2 and C.1. They combine it with an argument about the size of the state, much as we do, to bound the updates in registration-based encryption. The online mergers of [Mahmoody and Qi](https://doi.org/10.4230/lipics.itc.2023.15) (ITC 2023) match that bound. [Qi](https://eprint.iacr.org/2025/1378) extends it to accumulators whose update times are not fixed in advance. [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) prove a related trade-off between state and updates for accumulators, as do [Christ and Bonneau](https://eprint.iacr.org/2022/1478) for stateless blockchains. Similar counts arise in file compaction and binomial checkpointing.

### Merging along a tree

In practice, parties merge whole objects, and no one knows the tree of merges in advance. Yet a greedy rule stays within the slot law's depth on any such tree. We call it LEX.

> Keep the items sorted by depth, deepest first. If there are at most $k$, do nothing. Otherwise fold, in one touch, every item that is no deeper than the $k$-th.

An item's depth is that of its deepest leaf. For example, take $k=3$, and merge an object whose items have depths $(3,1,1)$ with one whose items have depths $(2,0)$. Together they have $(3,2,1,1,0)$, which is too many. The third has depth 1, so LEX folds the last three and is left with $(3,2,2)$.

To analyze it, we play the touch game on a *tree script*, which merges objects along a tree and counts repeated leaves as distinct. At each vertex the inputs' classes are put together, the policy makes its touches, and at most $k$ classes may remain. A cut deletes leaves. LEX keeps one item for each class, and every item takes one slot, whether it is raw or not.

**Theorem 7 (LEX meets the slot law).**

(a) On every tree script with $n$ leaves, with or without cuts, LEX has depth at most $D(n,k)$.

(b) On every tree script without cuts, LEX minimizes the largest depth among all policies with $k$ classes.

(c) Part (b) does not hold if there are cuts.

The proof treats the list of depths as a counter. The *word* of an object lists the largest depth of each class, in non-increasing order, and these depths are its *letters*. We order words lexicographically, with a proper prefix coming first, and call a word *short* if it has at most $k$ letters. For $k=2$ the short words begin

```math
(\,),\ (0),\ (0,0),\ (1),\ (1,0),\ (1,1),\ (2),\ (2,0),\ (2,1),\ (2,2),\ (3),\ \ldots
```

Under LEX, each single arrival moves the word exactly one step along this list. We will see that a merge of whole objects at most adds their positions, so that $n$ leaves never take us past position $n$.

*Proof.* If $\mathbf{u}$ is the sorted union of the inputs' words, write $\mathrm{LEX}(\mathbf{u})$ for the word that LEX leaves. We need three facts.

*Unions preserve the order.* We have $`\mathbf{u}<\mathbf{w}`$ exactly if $\mathbf{w}$ has more copies of the largest letter whose multiplicities differ. So the order is preserved by adding the same letters to both words, and hence by unions.

*LEX moves to the next short word.* Let $\mathbf{u}$ have more than $k$ letters, and let $\mathbf{u}'$ be the first $k$. Put $r=u_k$, and let $i$ be the first position with $u_i=r$. Then $`\mathrm{LEX}(\mathbf{u})=u_1\cdots u_{i-1}(r+1)`$, which is greater than $\mathbf{u}$. Now let $\mathbf{w}>\mathbf{u}'$ be any short word. Since $\mathbf{u}'$ has $k$ letters, it is not a prefix of $\mathbf{w}$, so the two first differ at some position $j$, where $w_j>u_j$. If $j>1$, then $`u_j<w_j\le w_{j-1}=u_{j-1}`$. But $\mathbf{u}'$ is constant from position $i$ on, so $j\le i$. Whether $`j<i`$ or $j=i$, it follows that $\mathbf{w}\ge\mathrm{LEX}(\mathbf{u})$. So $\mathrm{LEX}(\mathbf{u})$ is the next short word after $\mathbf{u}'$. For a word $\mathbf{u}$ of any length, then, $\mathrm{LEX}(\mathbf{u})$ is the least short word that is at least $\mathbf{u}$. In particular, LEX is monotone.

*The position of a word is a sum of binomial coefficients.* For a short word $\mathbf{w}=d_1d_2\cdots$, let $\varphi(\mathbf{w})$ count the short words below it, including the empty word. Such a word agrees with $\mathbf{w}$ on its first $i-1$ letters, for some $i$, and continues with a non-increasing tail of at most $k-i+1$ letters, all less than $d_i$. So

```math
\varphi(\mathbf{w})=\sum_i\binom{d_i+k-i+1}{k-i+1}.
```

Each term is at least 1, and a letter's term does not grow if the letter moves to a later place.

(a) In a union, each letter moves to the same place or a later one. So if the union is short, its $\varphi$ is at most the sum of the inputs' values. Otherwise at least one letter is dropped in passing to $\mathbf{u}'$, so $\varphi(\mathrm{LEX}(\mathbf{u}))=\varphi(\mathbf{u}')+1$ is again at most that sum. A leaf has $\varphi=1$, and a cut does not raise the word. Hence $\varphi\le n$. But a word whose first letter exceeds $D$ has $\varphi\ge\binom{D+1+k}{k}$.

(b) Every touch raises the word, even if it splits classes. For let its deepest leaf have depth $d$. A class whose maximum is above $d$ keeps its deepest leaf. The other classes keep a maximum of at most $d$, or vanish, and the new class has maximum $d+1$.

Now take any policy, and let $\mathbf{w}$ be its word at a vertex. This is at least the union of its inputs' words, which by induction is at least the union $\mathbf{u}$ of LEX's. Since $\mathbf{w}$ is short, $\mathbf{w}\ge\mathrm{LEX}(\mathbf{u})$. The claim follows by comparing first letters.

(c) Let $k=2$. After three arrivals LEX has folded all three, while another policy folds only the first two. Now cut those two. LEX is left with the word $(1)$ and the other policy with $(0)$, at positions 3 and 1. If both follow LEX for four more arrivals, they reach positions 7 and 5, and depth 2 starts at position 6. ∎

LEX can need a large fan-in, since a merge of two objects may fold $2k$ items at once. A smaller fan-in has a price. For $k=4$, single arrivals and depths up to 7, [we compute](../../code/recursion/forgetting-merge-history-law/bounded_fan_in.py) the best policy that folds whole items at most once per arrival. With fan-in 3 it handles up to 24% fewer arrivals than the slot law allows, and with fan-in 2 up to 62% fewer.

[Exhaustive play](../../code/recursion/forgetting-merge-history-law/slot_law.py) of small games agrees with parts (i) to (iii) of Theorem 6.

## F. The history law

We can now put the pieces together. Few usable items force some leaf to lie deep, and if that leaf is the one that survives, the verifier must be given the names of all the nodes above it.

A *chain* is a script of $n$ events, each of which merges the object with one fresh leaf. Take $a$ chains on disjoint leaves, as if $a$ parties had each been collecting payments. Let the vector $\mathbf{i}$ pick one leaf from each chain, its *survivor*. The future $`F_{\mathbf{i}}`$ cuts each chain down to its survivor, merges the results and makes a final proof. When we study one chain, $\mathrm{aux}$ is the other chains.

We assume that shapes are *fixed*. This means that each survivor's path, as a list of nodes labeled by their places in the script, is a function of $\mathbf{i}$, and that a node made at event $e$ has its first point first asked at $e$. So the shape of the tree may not depend on the oracle's answers. [Qi](https://eprint.iacr.org/2025/1378) removed the corresponding restriction for accumulators, and it is open whether the same can be done here.

**Theorem 8 (the history law).** In the node model with fixed shapes, suppose that at most $k$ items of each chain are usable at any time, for sets $O_u$ that lie within $L$, and that (J) holds for the points of the chains' nodes on surviving paths. Then some choice $\mathbf{i}$ of survivors forces

```math
B\ge m\big((1-\gamma)(s-\log_2 q)-1\big)-1,
```

with $m$ as follows.

(a) If the path inside a chain does not depend on the other chains' survivors, then $m=aRD(n,k)$.

(b) In general, $m=\lceil aR\bar{D}\rceil$, where $\bar{D}$ is the bound on mean depth from Theorem 6(iv).

If the usable items instead obey the constraint of Theorem 6(ii) or (iii), the same holds with the depths for that constraint.

*Proof.* Fix one chain, and the survivors of the others. We read a run of the touch game backward from the possible futures. Each leaf $i$ of the chain has the path that it would get if it survived. Let a node born at one of the chain's events touch, at its birth, the leaves whose paths contain it. These leaves have already arrived, and the nodes of a path are born in order from the bottom up. The final depth of $i$ is the number of the chain's nodes on its path.

This run has at most $k$ classes. At a time $T$, the last event of leaf $i$ is the highest record $u$ on its path that was made before $T$, or $u$ is the leaf itself if it is untouched. In the rest of the script followed by $`F_{\mathbf{i}}`$, either $u$ is a top, or its parent's first point lies outside the set $L$ of points asked before $T$. Since $O_u$ lies within $L$, the item $u$ is usable. Different classes have different records $u$, and at most $k$ are usable.

(a) Since $n>N(D(n,k)-1,k)$, Theorem 6(i) gives each chain a leaf of depth at least $D(n,k)$. Take these leaves as the survivors.

(b) Draw $\mathbf{i}$ uniformly. Whatever the other survivors are, a chain's survivor has mean depth at least $\bar{D}$. So for some $\mathbf{i}$ the depths sum to at least $a\bar{D}$.

In both cases the nodes of different chains are distinct, and $V$ asks all $R$ named points of each whenever it accepts. Mark $m$ of these points, and apply Theorem 2 with $\delta=\gamma$. ∎

We read the game backward because a party may keep the body of an inner node in reserve, and later either use it or drop it. Until then, the object alone does not say which path a leaf will take.

When every item takes one slot, LEX leaves at most $D(n,k)$ of a chain's nodes above any survivor. So the count of nodes in part (a) is tight.

## G. Overlap

In a network, one payment reaches many parties, and so the objects that they merge share leaves. Theorem 7 counts each repeat as a new leaf. If we count only distinct leaves, depth can grow linearly.

To see why, let objects have two slots, and merge three objects that each hold one leaf which the other two lack. No old item covers two of these leaves, and there is no room for an item from each object. So the merge must make a new node. That leaves room for only one old item, and at least two of the three leaves sink by a level. We can arrange for each of them to be the odd one out again in a later merge, and so on.

In this section an object stores at most $k$ items, raw leaves included, with no coding across items. It goes unchanged to all its receivers. A merge must cover all the leaves of its inputs. Each item that it outputs is either inherited from an input, or is new and has as children items that were inherited or made in this merge. A leaf has depth 0 in its raw item, and in a node its depth is at least 1 more than its least depth in a child. Its depth in an object is the least over the object's items. Here $f$ is the number of objects that one merge takes in, and not the fan-in of a node.

**Theorem 9 (overlap can force linear depth).** For any $f>k$ and $D\ge 0$, there is a script with $n=f(D+1)$ distinct leaves, in which honest parties merge $f$ objects at a time, on which every policy reaches depth at least $n(f-k+1)/f^2$. This is $n/2$ for $k=1$ and $f=2$. It is $2n/9$ for $k=2$ and $f=3$, and $n/(4k-4)$ for $k\ge 3$ and $f=2k-2$.

*Proof.* Arrange the leaves in $f$ cycles, writing $x(l,z)$ for position $z$ modulo $D+1$ on cycle $l$. For each vector $v$ of $f$ residues, let the object $O(0,v)$ merge the leaves $x(l,v_l)$. For $1\le j\le D$, let $O(j,v)$ merge the $f$ objects $`O(j-1,v+\mathbf{e}_l)`$, where the $`\mathbf{e}_l`$ are the unit vectors. By induction, $O(j,v)$ holds the positions $v_l,\ldots,v_l+j$ of cycle $l$. Call the last of these its $l$-*end*.

The $l$-end of an object is also the $l$-end of its $l$-th input. The other inputs hold only $v_l,\ldots,v_l+j-1$ on that cycle, which misses the end because $j\le D$. So an inherited item covers at most one end. Since $f>k$, some item is new, and at most $k-1$ are inherited. Hence at least $f-k+1$ ends lie deeper than they did in their inputs, and no end loses depth. The same holds at $j=0$, with raw inputs.

The map $`(l,v)\mapsto(l,v+\mathbf{e}_l)`$ is a bijection. So the mean depth of an end grows by at least $(f-k+1)/f$ at each of the $D+1=n/f$ levels. ∎

With about 4,096 leaves, [this forces](../../code/recursion/forgetting-merge-history-law/parameters.out) depth 910 on two slots and 512 on three, against 89 and 27 on a tree. But it takes a great many merges. The script has $(D+1)^{f+1}$ objects. If a merge depends only on its inputs, we need only the at most $\binom{D+f}{f}$ merges that go into the worst object, and that is still about $2^{29}$ and $2^{35}$ in our two cases. Per merge, Theorem 6 is the stronger bound.

### What a party can do about it

A party can at least limit the depth that it adds itself. Here are two policies, and a rule that can go with either.

- *LEX with a base.* Keep your own object. Cut the incoming one down to the leaves that you do not yet hold, each in one item, and drop the items that become empty. Then run LEX on the depths of the active leaves.
- *Local ranks.* Do the same, but give each admitted item rank 0, and run LEX on ranks in place of depths.
- *Adoption.* If an incoming object holds all your leaves, take it in place of your own.

**Theorem 10 (policies for overlap).** Take one party that makes $m'$ merges, removes no leaf and ends with $n$ leaves. Let its starting items have disjoint sets of leaves, count them as admitted, and put $n'=\min(k(m'+1),n)$.

(i) LEX with a base has depth at most $r_0+D(n',k)$, where $r_0$ is the largest depth of an active leaf in an item when that item was admitted.

(ii) With local ranks, a leaf gains at most $D(n',k)$ in depth at this party, however deep the other leaves are. So it gains at most $(h+1)D(n,k)$ over $h$ hops between such parties, each with at most $n$ leaves.

(iii) If all parties start from raw leaves, follow these policies with adoption, remove no leaf, and merge two objects at a time, then an object on $n$ leaves has depth at most $n-1$.

(iv) Under LEX with a base, if the party holds just $k-1$ items, all of depth $\rho$, then $j\le\rho$ further single arrivals reach depth $j-1$.

*Proof.* At most $n'$ items are admitted, since each brings a new leaf of its own.

(i) Raise every admitted letter to $r_0$. Unions and LEX are monotone, so each word is at most the word of the raised run. That run obeys Theorem 7(a), shifted by $r_0$.

(ii) The ranks obey Theorem 7(a), and each fold above a leaf raises the rank of its item.

(iii) A fold happens only if the set of leaves outgrows both inputs, and it adds at most 1 to any depth. The claim follows by induction.

(iv) The deep items fill the first $k-1$ slots. Each arrival after the first overflows, and is folded with the item in the last slot. ∎

Part (iv) is an attack on our first policy. A malicious party makes an item of depth $\rho$ from a single leaf, by folding it $\rho$ times with fillers and then cutting the fillers. LEX leaves deep items alone, so $k-1$ of these squeeze everyone else into one slot. Then 256 honest arrivals can reach depth 255, where two slots should give 21 and three should give 9. By part (ii), local ranks restore those figures. The ranks are $k$ small counters in the object, and losing them costs only depth.

## H. Undoing merges without a trace

A cut leaves the old nodes in place. A strong unmerge has to do without every node that mentions a removed leaf, and so it needs an older body back. It is handed the removed leaves. Is that enough?

Take a body that starts as a uniform string. If each merge XORs a fresh input into it, the inputs are enough, since we XOR them in again. Now let each merge instead overwrite 100 bits of the body with 100 bits of its input. The input then tells us only what we can already see, and to go back we must have stored the 100 bits that were lost. This is the general picture. Once a body is full, whatever it learns about a fresh input displaces something, and that has to be carried elsewhere.

We measure what the body learns by mutual information. In the theorem, $o_j$ stands for the body at level $j$, $M$ for the carried string and $A_j$ for advice. All information and entropy is conditioned on $(G,X)$.

**Theorem 11 (undoing merges takes room).** Let levels $0,\ldots,m$ have randomness $W_0,\ldots,W_m$, independent given $(G,X)$. Let $M$ be a string, and let each $o_j$ be a string of $|o_j|$ bits. Let $J$ be a set of levels $j$ at which $o_j$ can be computed from $`(M,A_j,W_{>j},G,X)`$ except with probability $\eta$, where $A_j$ has $\ell$ bits. Let $V_j$ collect the $W_i$ with $`j^{-}<i\le j`$, where $j^{-}$ is the previous level in $J$, or $-1$ if there is none. Then

```math
|M|\ge\sum_{j\in J}\big(I(o_j;V_j)-1-\ell-\eta|o_j|\big),
```

and $I(o_j;V_j)$ is at least $\iota_j=I(o_j;W_j)$.

Conversely, suppose that, given $(G,X)$, the string $o_0$ is a function of $W_0$ and each later $o_j$ is a function of $`(o_{j-1},W_j)`$. Then there is a state of expected length at most $\sum_j\iota_j+m+1$ from which, with $`(W_{>j},G,X)`$ and unlimited computation, every $o_j$ can be computed.

*Proof.* Let $`M'=(M,(A_j)_{j\in J})`$. The chain rule, applied from the top level down, gives

```math
|M|+\ell|J|\ge I(M';W_0,\ldots,W_m)\ge\sum_{j\in J}I(M';V_j\mid W_{>j}).
```

By independence each term equals $`I(M',W_{>j};V_j)`$. This is at least $`I(o'_j;V_j)`$, where $`o'_j`$ is the computed estimate of $o_j$. Writing $\mathsf{H}$ for Shannon entropy, we also have $`I(o_j;V_j)\le I(o'_j;V_j)+\mathsf{H}(o_j\mid o'_j)`$, and Fano's inequality bounds the last term by $1+\eta|o_j|$.

For the converse, $W_j$ is independent of $`o_{j-1}`$, so $`\mathsf{H}(o_{j-1})=\mathsf{H}(o_j\mid W_j)+\mathsf{H}(o_{j-1}\mid o_j,W_j)`$. That is,

```math
\mathsf{H}(o_{j-1}\mid o_j,W_j)=\mathsf{H}(o_{j-1})-\mathsf{H}(o_j)+\iota_j.
```

Store $o_m$ and, for each $j\ge 1$, store $`o_{j-1}`$ given $(o_j,W_j)$, with prefix codes that lose less than one bit each. The entropies telescope to $`\mathsf{H}(o_0)+\sum_{j\ge 1}\iota_j`$, and $\mathsf{H}(o_0)=\iota_0$. ∎

Now apply this in the node model, with fixed shapes, (U) and (E). Let node $j$ have as children node $j-1$ and at least one fresh leaf, let no other nodes be made, and let $T$ be the end of the run. A strong unmerge to level $j$ is handed the leaves above $j$, which are functions of $`(W_{>j},G,X)`$. It keeps no old node above $j$ active, because each contains the link of a removed leaf. So if we fix a leaf of level $j$, the highest old record on its path is node $j$ or the leaf itself. That record is usable, for a set $O_u$ that lies within $L$, and Theorem 5(a) computes its core, which we take as $o_j$.

Suppose that $\iota_j-1-\ell-\eta|o_j|$ exceeds, by a fixed margin, the bits of permanent data and riders that each level adds. Then no body of bounded size allows a strong unmerge to every earlier level of an arbitrarily long run.

Exact homomorphic commitments that travel with the object escape the bound, as our XOR did. Let $`o_j=o_{j-1}+c_jW_j`$ over a field, with all the linear commitments in $X$ and with $c_j$ a function of $(G,X)$. Let $o_0$ be uniform among the openings of its commitment. Given $W_j$, the body $o_j$ is uniform on a coset of the commitment's kernel, and $(G,X)$ fixes the coset. So $\iota_j=0$ for $j\ge 1$.

A forgetting node is different if it lays out each input in columns of its own, and puts commitments to those columns in its body. We conjecture that $\iota_j$ is then at least the entropy of the commitments to the fresh input's columns.

### Recovering a few leaves

A few survivors can be recovered much more cheaply, with *parity riders*. Let the object carry the sum of the original bodies of all its leaves, including those already folded. If all but one are removed and handed back, subtracting them gives the survivor, raw and at depth 0.

For $t'$ survivors we carry $t'$ sums, which is the secure sketch of [Dodis, Ostrovsky, Reyzin and Smith](https://eprint.iacr.org/2003/235). Write the canonical raw body $b_i$ of leaf $i$ as a vector over a field, give the leaves distinct field elements $\alpha_i$, and let a multiplicity $\mu_i$ ride with each. The object carries $\sum_i\mu_i\alpha_i^jb_i$ for $`0\le j<t'`$, and Merge adds these sums. Given the removed bodies, we can solve for up to $t'$ remaining leaves with $\mu_i\ne 0$, since their Vandermonde matrix has full column rank. A leaf that is cut without its body counts as remaining, and a leaf that re-enters gets $\mu_i=0$.

Recovered leaves go through Check, so soundness is untouched. But Check cannot test the sums themselves, and one junk value spoils them.

So for the size of $t'$ more leaves, up to $t'$ survivors per chain avoid the bound of Theorem 8. There is no contradiction, because here $\mathrm{aux}$ holds the removed bodies and so depends on who survives. Theorem 11 still holds.

## I. Nodes per leaf

When nothing is cut, depth does not matter, and the cost is the number of nodes per leaf. To keep that low, a merge should put off folding until it has enough to fold. For example, let an object hold either up to seven raw leaves, or one node and up to three raw leaves. If we count a node as four leaves, these are the objects of weight at most seven. When a union is heavier, we fold its nodes together with as many leaves as one fold can take, and never less than a weight of eight. The fold gives back only four, so each node uses up at least four leaves' worth.

In general, an object holds node items of at least $U$ bytes and raw leaves of $L_0$ bytes. A merge takes the union of two objects and makes any number of folds, each of which replaces its inputs by one new node item.

**Lemma 12 (lazy folding makes few nodes).** Give a node item weight $\rho'$ and a raw leaf weight 1, and fold only inputs of total weight at least $\rho+\rho'$. Then a tree script with $n$ leaves, counting cut and repeated ones, makes at most $n/\rho$ nodes.

*Proof.* Add the weight that an object holds to $\rho$ times the number of nodes made for it. This sum is 1 for a leaf, adds under unions, and does not rise under folds or cuts. So it is at most $n$. ∎

The example has $\rho=\rho'=4$. Its price is a large object and an occasional large merge: when two objects of seven leaves meet, that one merge has to fold at least eleven of them. The next theorem shows that such a price cannot be avoided.

**Theorem 13 (few nodes need large objects and large merges).** Take a deterministic policy that may read the history but cannot tell one leaf from another. Suppose that it makes at most $n/\rho+c_0$ nodes on every tree script with $n$ leaves and no cuts. Among the objects that it can reach, let $S$ be the largest size, $\alpha\ge 1$ the largest number of node items, and $r\ge 1$ the largest number of leaves in an object without node items. Put $p'=\lfloor(S-U)/L_0\rfloor$. Then

```math
p'\ge\rho-1\qquad\text{and}\qquad r+1\ge\rho(1+1/\alpha).
```

Some merge folds at least $2r-p'$ leaves, some merge at least $\alpha+1$ node items, and some merge at least $S+U$ bytes.

*Proof.* Add leaves one at a time. After the first fold, the object always holds a node item and so at most $p'$ raw leaves. Hence there is a fold within every $p'+1$ arrivals, and letting $n$ grow gives $1/(p'+1)\le 1/\rho$.

Next build $M_0$ objects on distinct leaves in the same way, stopping each at its first fold. Each has at most $r+1$ leaves, and all have the same shape. Merge them in one after another. If each holds two or more node items, there are at least $2M_0\ge M_0(1+1/\alpha)$ nodes. If each holds one, then a merge that folds starts with at most $\alpha+1$ node items and ends with at least one. At most $\alpha$ remain at the end, so at least $(M_0-\alpha)/\alpha$ of the merges fold. Either way $M_0(1+1/\alpha)-1\le M_0(r+1)/\rho+c_0$, and we let $M_0$ grow.

Finally, merge two disjoint copies of an object that attains $r$, $\alpha$ or $S$. The union exceeds that maximum, so a fold is forced and the output holds a new node item. Beside it there is room for at most $p'$ leaves, $\alpha-1$ old node items and $S-U$ old bytes. ∎

For $\alpha=1$ and $\rho=4$ this gives $S\ge\max(7L_0,U+3L_0)$, and some merge folds at least $14-p'$ leaves. So the objects of our example are as small as they can be. The theorem counts what a merge folds and not how long it takes, since some of that work can be done in advance.

## J. A cut that leaves only a token

We would like a cut to need no proving and to leave only a few bytes. The difficulty is that a parent proves something about its child's record, with its challenges and digests. So the verifier seems to need that record in order to check the parent.

Let the parent commit to a *copy* of the child's record, and prove its claim about the copy. Now the parent can be checked without the child. But while the child is active, something must tie the copy to it, or else a parent that checked a true child could vouch for a false one. A hash of the copy would do, at the cost of computing that hash in the circuit.

We use a *fingerprint*, a linear combination whose weights are drawn after the commitment. [Arun and Setty](https://eprint.iacr.org/2024/1605) likewise fingerprint data after committing to it, to check memory cheaply in a folding scheme. For a record of two field elements $r_1$ and $r_2$, the parent gets a challenge $\xi$ and proves that its copy has $r_1+r_2\xi=\nu$. If the child is active, the verifier computes $\nu$ from the real record. If it has been cut, the verifier simply reads $\nu$.

This catches a false child that was fixed before $\xi$. But a cheater can make the parent first, and then solve the equation for a child that fits. So we add a term $\alpha\mu$, where $\alpha$ is another challenge and $\mu$ comes from hashing the child, outside the circuit. Every change to the child now redraws its fingerprint.

What remains is a birthday search among many parents and many children. To make that harder, the parent fixes, before its challenges, a $t$-bit tag from the same hash of the child. A match must then hit both the tag and the fingerprint. If the fingerprint has $b$ bits, with $b$ well above $t$, the two together resist nearly as well as one hash of $t+b$ bits. The circuit pays only for the copy and a linear equation.

### The construction

The oracle $G$ and the final verifier $V$ are those of Section A. In this section a *slot* is a child slot, and a record's *shape* says which kind of leaf or node it is, from a fixed table. Let $\mathbb{F}$ be a field, with $b=\log_2|\mathbb{F}|$.

1. A child ends with a closing point $z$. The answer is $G(z)=(\tau,\mu)$, where the tag $\tau$ has $t$ bits and $\mu$ is uniform in $\mathbb{F}$. The vector $\mathrm{rec}(z)\in\mathbb{F}^N$ lists everything else that the parent uses of the child.
2. The parent's first message $m_1$ holds a copy $`(\mathrm{rec}'_i,\mu'_i)`$ for each of its at most $f$ slots, and its relation reads a child only through the copy. Its first point $y$ holds the parameters, a name of $m_1$, and the tag $\tau_i$ and shape of each slot.
3. The answer $G(y)$ contains a uniform vector $\xi$ over $\mathbb{F}$ and an independent uniform $\alpha\in\mathbb{F}$. The weights $\mathrm{wt}(\xi)$ are $N$ distinct monomials in $\xi$, of degree at most $\Delta$.
4. For each slot, without batching, the parent proves the equation $`\langle\mathrm{rec}'_i,\mathrm{wt}(\xi)\rangle+\alpha\mu'_i=\nu_i`$. The fingerprints $\nu_i$ are part of its own record. They all enter its second point, before the challenges that test the equations.
5. For an active slot, $V$ computes $\tau_i$ and $\nu_i=\langle\mathrm{rec}(z),\mathrm{wt}(\xi)\rangle+\alpha\mu$ from the child, so they cost no bytes.
6. Cut drops the child, and writes the *token*: the shape, $\tau_i$ and $\nu_i$. The parent's points and record are unchanged, so $V$ still accepts.

One closing point must not stand for different records under different programs. So every point, including $z$ and the points of leaves, holds a *program digest*, or inherits it from the record's first point through full-length tags. The digest covers the parameter set, the relation and its implementation, the field, $t$, the numbers of work bits, the table of shapes and the record's own shape. The verifier requires a child's digest to be the one that the parent's digest allows for that shape. This too costs no bytes.

We ask four things of the merge that uses the token.

**(H1) The closing point fixes the record.** The vector $\mathrm{rec}(z)$ is a function of $z$ and of answers older than $z$. Its encoding is canonical, with one committed value for each monomial, and the shape fixes its length. If this holds by way of a chain of 256-bit tags, add $Q^22^{-256}$ to the bound below, for $Q$ queries.

**(H2) The first point nearly fixes the copies.** Each first point $y$ has a list of at most $K$ messages that contains the $m_1$ extracted for $y$. Given the past, the list is independent of the answer at $y$ and of later answers. This is a requirement on the node's extraction theorem, which must allow arbitrary copies in the other slots. We allow a list because a short name may fit several messages. If the name is a $w$-bit digest of $m_1$ by an ideal hash, the messages hashed to it before $y$ is asked serve as the list, and we add $Q^22^{-w}$ to the bound below. The calls to that hash, including the one on the extracted $m_1$, count among the $Q$ queries.

**(H3) The equations are sound.** Except with the node's error $`\varepsilon_{\mathrm{node}}`$, the extracted $m_1$ satisfies the equation of every slot, for the $\nu_i$ that were hashed. This need not hold if $\nu_i$ is hashed only after the challenges that test it.

**(H4) Nothing public is read from a cut slot.** The verifier recomputes every public quantity from the active statements alone. This covers value sums, ranges of anchors (the ledger states proved against), counts, and unions or digests of nullifiers, note commitments, spends or outputs. No slot's relation or output reads another slot's copy, except through the combination that folds them. Cuts drop only units that balance by themselves.

Our token can be broken without (H1). Suppose that $z$ holds part of the record only through a linear digest, such as a Module-SIS map with no range check, and that the tests of $V$ read only the digest. A cheater makes a false child, with record $\mathrm{rec}$ and answer $(\tau,\mu)$. It makes a parent whose slot has the tag $\tau$ and the copy of a true child, and learns $\xi$, $\alpha$ and $\nu$. Let the digest be linear over a subfield $`\mathbb{F}_q`$ of $\mathbb{F}$. Adding a vector $\kappa$ of its kernel to the record changes none of $z$, $\tau$ and $\mu$, and moves the fingerprint by $\langle\kappa,\mathrm{wt}(\xi)\rangle$. Once these values span $\mathbb{F}$ over $`\mathbb{F}_q`$, linear algebra finds a $\kappa$ that gives the fingerprint $\nu$. So one child and one parent are enough. Hashing those values in canonical form, with their ranges checked, prevents this at no cost in bytes.

No short list avoids the term in (H2). A cheater asks many first points under names of its choice, and then tries messages, salted with the answers, until one fits a name. After about $2^{w/2}$ queries it has an $m_1$ that depends on the answer at $y$. This breaks the hypothesis, though not by itself the token.

We need (H4) because the copy in a slot that is shown as cut need not come from any child, and its challenges are the prover's choice. A quantity derived across slots could then be set at constant cost. So a cut serves to [take a merge apart](../../goals.md#r26) only under (H4).

### The token binds the child

Let an adversary and $V$ together make $Q\le 2^{\lambda}$ queries, counted over all programs. Take an asked first point $y$, a message $m_1$ on its list and a slot $i$. An asked closing point $z$ of the slot's shape *matches* them if $\tau(z)=\tau_i$, and $(\mathrm{rec}(z),\mu(z))$ has the same fingerprint as the copy. *Relabel* is the event that some $z$ matches although $(\mathrm{rec}(z),\mu(z))$ differs from the copy, or although $z$ was asked after $y$.

**Theorem 14 (the token resists relabeling).** Under (H1) and (H2),

```math
\Pr[\mathrm{Relabel}]\le\frac{Kf\,\big[3.5Q^22^{-t}+Q(2\lambda+\Delta+2)\big]}{|\mathbb{F}|}+2^{-\lambda}.
```

*Proof.* There are at most $QKf$ triples $(y,m_1,i)$.

*The child comes after the parent.* Some $y$ has $\alpha=0$ with probability at most $Q/|\mathbb{F}|$. Otherwise, when $z$ is asked, (H1) fixes $\mathrm{rec}(z)$, and each older triple is matched by just one answer $(\tau,\mu)$. By (H2), the answer is uniform given the triples. So such a match has probability at most $KfQ^22^{-t}/|\mathbb{F}|$.

*The child comes before the parent.* We first show that no tag is shared by many children. Pad the closing answers to $Q$ independent ones, and put $\chi=Q2^{-t}$. The number $Y'$ of others that have the tag of a given one is binomial, with $`\mathbb{E}\,2^{Y'}\le e^{\chi}\le 4^{\chi}`$. By Markov's inequality, $Y'\ge 2\chi+2\lambda$ has probability at most $2^{-2\lambda}$. So, except with probability $2^{-\lambda}$, no tag is carried by more than $\Lambda=2\chi+2\lambda+1$ answers. And except with probability $Q^22^{-t}/(2|\mathbb{F}|)$, no two answers agree in both $\tau$ and $\mu$.

Now take a triple at the moment when $y$ is asked, and suppose that neither exception has occurred so far. An older $z$ with the right tag and $`\mu\ne\mu'_i`$ matches for one $\alpha$ for each $\xi$. At most one has $`\mu=\mu'_i`$, and if its record differs from $`\mathrm{rec}'_i`$, it matches only when $\xi$ is a root of a non-zero polynomial of degree at most $\Delta$. So each triple contributes at most $(\Lambda+\Delta)/|\mathbb{F}|$. Adding the five terms gives the bound. ∎

With (H3) as well, every active slot of the node holds an exact copy of an older child, except with this probability plus $`\varepsilon_{\mathrm{node}}`$. For if neither failure occurs, the copy's fingerprint is the $\nu_i$ that $V$ computed from $z$, so $z$ matches. Section K turns the bound into sizes.

*Work bits can replace bits of tag.* Let Relabel also require $g$ zero bits in the answer at $y$ and $g'\ge g$ at $z$, independent of the rest of the answers. A triple then counts with probability $2^{-g}$. Both $\chi$ and the probability of a late match shrink by $2^{-g'}$, and the probability that two answers agree shrinks by $2^{-2g'}$. So $t$ becomes $t+g+g'$ in the bound.

The theorem is about one node. [The Module-SIS merge](module-sis-forgetting-merge.md) has a cut of the same kind, a 112-bit tag and a 144-bit fingerprint, and its Lemmas 10 and 13 analyze that cut at any depth, for its own node. To use the depth theorem for [nodes that keep one symbol](kept-symbol-merge-node.md), one would have to restate that page's events Unique and Ordered on the pair $(\tau,\mu)$, since a 32-byte token's tags alone collide after about $2^{48}$ queries. For $K>1$ we also expect a node's reduction to be slower by a factor $f\Lambda$, as it treats each slot and each child with the right tag separately. For $f=11$ and $\lambda=128$ that factor is about $2^{11.5}$ while $Q\le 2^t$. At the bits of security in Section K it is $2^{29.5}$ for $t=95$ and $Q=2^{120}$, and $2^{21.5}$ for $t=111$ and $Q=2^{128}$.

The token gives no privacy. It shows the child's shape, and the copy stays in the parent's body. A tag does not depend on the parent, so it links every appearance of the same child.

### No token of this kind is much shorter

The birthday search really works, under three conditions that we give below, against our token and against a class of tokens like it. In this class, $V$ uses a child that is not a top in only three ways. It runs its own tests on the child's record. It puts a $t$-bit tag into the parent's first point. And it computes a $b$-bit value $\nu$, an oracle-free function of the parent's challenges and the child's record and answers. A cut slot shows the tag and $\nu$. There may be $g$ work bits at the parent and $g'$ at the child, with $|g-g'|\le t+b$.

The attacker makes false children that share a tag, and parents whose cut slots show that tag, and looks for a pair that agree on $\nu$. It needs three things, where $c$ is the number of queries in one try.

**(F1) False children are cheap.** For a false statement, a fresh record that passes the tests of $V$ costs $c2^{g'}$ expected queries. Tries are independent, and tags are uniform.

**(F2) Parents are cheap.** For any tag $`\tau^{*}`$, an accepted parent $j$ with a cut slot $`(\tau^{*},\nu_j)`$ costs $c2^g$ expected queries. This holds if the honest prover succeeds with any tag beside the copy of a true child, as when $G$ is in no relation.

**(F3) Matches are nearly pairwise independent.** For false children $i$ with tag $`\tau^{*}`$ and parents $j$, there are events $`E_{ij}`$, each of which implies that the value of child $i$ under the challenges of parent $j$ equals $\nu_j$. They have $`\Pr[E_{ij}]\ge\beta_12^{-b}`$, and $`\Pr[E_{ij}\wedge E_{i'j'}]\le\beta_22^{-2b}`$ for distinct pairs.

**Theorem 15 (a birthday attack on tokens).** Let $2^b$ be an integer, and put $h=(t+b+g+g')/2$.

(a) Under (F1) to (F3), at most $4c2^h$ expected queries make a false child active with probability at least $\beta_1^2/(\beta_1+\beta_2)$.

(b) Under (H1), our token meets (F3) with $\beta_2=1$ and $\beta_1=(1-1/|\mathbb{F}|)(1-\Delta/|\mathbb{F}|)$, provided that each run of the parent has a fresh first point and succeeds independently of $(\xi,\alpha)$, and that the tests of $V$ on a child do not read $\mu$.

(c) If in addition the closing point has a free field that is not part of $\mathrm{rec}$, the attack takes $O(c2^h)$ queries, fingerprints and table lookups.

*Proof.* (a) If $b+g\le t+g'$, make one false child, take its tag and make $2^b$ parents. The two costs, $c2^{g'}$ and $c2^{g+b}$, are each at most $c2^h$.

Otherwise $h-g'-t>0$. Fix a tag, and draw children until $\lceil 2^{h-g'-t}\rceil$ of them carry it. By Wald's identity this costs at most $2\cdot 2^{h-g'-t}2^tc2^{g'}=2c2^h$. Then make $\lceil 2^{h-g}\rceil$ parents, which costs at most $2c2^h$ because $h\ge g$.

In both cases there are at least $2^b$ pairs, and testing them takes no query. Let $Z$ count the events $`E_{ij}`$ among $2^b$ fixed pairs. Then $\mathbb{E}Z\ge\beta_1$ and $\mathbb{E}Z^2\le\mathbb{E}Z+\beta_2$. By Cauchy–Schwarz, $\Pr[Z>0]\ge(\mathbb{E}Z)^2/(\mathbb{E}Z+\beta_2)$, which grows with $\mathbb{E}Z$. On a match, present child $i$ in the slot of parent $j$. The verifier computes the very tag and $\nu$ that the cut slot showed, and accepts.

(b) Use the same true copy $(\mathrm{rec}',\mu')$ in all the parents, with $\mathrm{rec}'$ different from every child's $`\mathrm{rec}_i`$. Let $`E_{ij}`$ say that the fingerprints agree, $\alpha_j\ne 0$ and $\mu_i\ne\mu'$. Given $\mu_i\ne\mu'$ and $\xi_j$, exactly one $\alpha_j$ makes them agree, and it is non-zero unless $\xi_j$ is a root of $`\langle\mathrm{rec}'-\mathrm{rec}_i,\mathrm{wt}(\xi)\rangle`$. This gives $\beta_1$. For two pairs with $i\ne i'$, fix everything but $\mu_i$ and $`\mu_{i'}`$. These are independent and uniform by (H1), and at most one value of each works. If $i=i'$ and $j\ne j'$, argue in the same way with $\alpha_j$ and $`\alpha_{j'}`$.

(c) Vary only the free field, so that all the children share $\mathrm{rec}$ and differ in $\mu$. Parent $j$ needs $\mu=\mu'+\langle\mathrm{rec}'-\mathrm{rec},\mathrm{wt}(\xi_j)\rangle/\alpha_j$, which takes one lookup. ∎

For our token the guaranteed probability is about $1/2$. In [a simulation at toy sizes](../../code/recursion/forgetting-merge-history-law/token_floor.py), the attack of part (c) succeeds with probability 0.66 to 0.69, within $2.3\cdot 2^h$ queries on average.

So take a token of this class that meets (F1) to (F3), with $\beta_1$ and $\beta_2$ near 1. To hold an attacker with $2^{\lambda}$ expected queries below success of about 1/2, it needs $t+b+g+g'\ge 2\lambda-4-2\log_2 c$. For $\lambda=128$ and $c=1$ that is 31.5 bytes, where ours takes 34. With 14 work bits on each side, the lower bound falls to 28 bytes.

The theorem counts queries, and without part (c) the $2^b$ tests of pairs take time. If $\nu$ is itself a hash, we therefore bound the attacker's time only by the first case of the proof, $c2^{g'}+c2^{b+g}$. The theorem also leaves out cuts by a keyed hash, as in [nodes that keep one symbol](kept-symbol-merge-node.md), tags spread over several rounds without (F3), and the share per slot of a cut that drops several slots at once.

## K. What it costs at assumed sizes

### The reference merge

To turn the laws into bytes we imagine a *reference merge*, a three-round fold over Module-SIS like [our Module-SIS merge](module-sis-forgetting-merge.md). Its sizes are assumptions, and we fix no Module-SIS parameters for them. We take 672 kB for a node's body, where that page's two variants have 418 and 455 kB. We take 132 kB for a raw leaf, against 141 kB in [a prototype with leaves](depth-tolerant-merge.md). A node commits to 22 columns, of which a child node fills 6.5 and a leaf 2. So one fold can take eleven leaves, or one node and seven leaves, or two nodes and four. The policy of Section I then keeps an object's body within 1.07 MB.

On chain we assume 46 bytes per leaf, 72 bytes per node and a final proof of 100 kB. The 72 bytes are $R=3$ names of 192 bits. These are shorter than the digests of either of [our security profiles](../../conventions.md#security-bounds): P1 asks for 256-bit digests and an error of $2^{-128}$ per round, and P2 for 384 bits and $2^{-256}$.

These figures count names only. The Module-SIS merge also places a 32-byte token on the chain for each cut, and [a symbol](kept-symbol-merge-node.md) of 18 bytes for each merged node; counting the symbol, the 72 bytes per node would become 90. Omitting them amounts to assuming that they travel as riders and that the final proof covers them. Whether a sound final proof can cover them remains unsettled.

By Lemma 12 with $\rho=4$, a tree with $a$ active and $b'$ cut leaves then costs at most $64a+18b'$ bytes, besides the final proof. So 64 bytes per leaf is the price with *foresight*, when only the survivors are ever merged.

Keeping bodies off chain has a cost too. If one is lost before the final proof is made, it has to be rebuilt from leaves that the wallets prove again. Two responses under one mask can reveal a witness. So a wallet must either use fresh randomness, or replay its proof byte for byte, with masks derived from its seed and its full view, including the parameter set, the program and the shape.

### Typical histories

We [simulate](../../code/recursion/forgetting-merge-history-law/gossip.py) objects with room for a few nodes and three raw leaves, with no bound on the fan-in. In the first three rows, 16 parties collect 1,024 leaves and then merge their objects. In the last three, one chain of 4,096 leaves is cut down to a random subset. The entries are bytes per distinct surviving leaf. The reference merge has room for one node.

| History | 1 node | 2 nodes | 3 nodes | 10 nodes |
| --- | --- | --- | --- | --- |
| Each leaf reaches one party | 63 | 64 | 64 | 64 |
| Each leaf reaches four | 95 | 85 | 82 | 79 |
| 95% reach every party, and 5% only one | 259 | 94 | 81 | 71 |
| 50% survive | 82 | 82 | 81 | 80 |
| 10% survive | 226 | 210 | 180 | 132 |
| 1% survive | 1,837 | 768 | 437 | 208 |

History is cheap until the overlap is heavy or the survivors are few, and that is where more room helps. Tokens add to these figures. If every cut child leaves 32 bytes on chain, the last three rows become 114, 513 and 4,990 with one node, and 110, 286 and 658 with ten. The second and third rows rise by at most 15 bytes if a slot may point to a child that is active elsewhere, but become 150 and 605 with one node if each repeat of a child is cut.

### The worst survivor

Now take a chain of $n=4{,}096$ arrivals, and keep only its deepest leaf. At depth $D$ it costs $46+72D$ bytes. The last column is a block with one such survivor from each of 256 chains. It includes the final proof, but not the 18 kB or less for the nodes that join the chains. With foresight the block would take 116 kB.

| Room, besides three raw leaves | Body | Depth | One survivor | 256 survivors |
| --- | --- | --- | --- | --- |
| 1 node | 1.07 MB | 1,024 | 74 kB | 19.0 MB |
| 2 nodes | 1.74 MB | 44 | 3.2 kB | 0.92 MB |
| 37 nodes | 25 MB | 5 | 0.4 kB | 0.20 MB |

The first two depths are the best possible for their room, by Theorem 6(ii). The third comes from a policy that uses more room than the slot law asks, so as to stay within the reference merge's fan-in of two nodes and four leaves, and within 64 bytes per leaf. It folds every four leaves, together with the last two nodes if these have equal depth below 5, and lets the final proof cover all the tops. If every cut child leaves a 32-byte token on chain, the first two blocks grow to 52.5 MB and at most 2.7 MB. [One script](../../code/recursion/forgetting-merge-history-law/parameters.py) computes these depths and blocks, and the bounds below.

Depth 1,024 is the result of putting a 672 kB node in a body of about 1 MB. Two nodes of 302 kB would fit in 1 MB beside the three leaves, and give depth 44. So how much of the cost is forced on every scheme?

### The lower bounds

*Names.* With $g=14$ work bits, $q=2^{13}$ and $\gamma\approx 0$, and with (J) assumed as in Section B, a name of $w$ bits costs $w-28$. Names of 192, 256 and 384 bits thus cost 61.5, 85.5 and 133.5 bytes per node, against the 72, 96 and 144 that they take. But a 100 kB proof meets the bound by itself up to about 1,626, 1,170 and 749 nodes. One tree of 4,096 leaves has at most 1,024 nodes, so for it the bound is vacuous with names of up to 256 bits.

*Depth.* Here we must also assume entropies. Let an item whose class has $j$ leaves add $\min(132j,450)$ kB of min-entropy. That is, raw leaves have full entropy, and a node has as much as its leaves, up to about two thirds of its size. Let the advice $\ell$ be under 1 kB, and let the object carry 1 MB plus 64, 190 or 540 bytes per leaf. Theorem 5(b) then allows at most $k$ classes of four or more leaves, and at most $c$ leaves in smaller ones. Theorem 6(iii) and (iv) give the depths, and Theorem 8 gives the bytes for 256 chains.

| Carried | $k$, $c$ | Depth | Mean depth | Bytes by Theorem 8(a) | Bytes by Theorem 8(b) |
| --- | --- | --- | --- | --- | --- |
| 1.26 MB | 2, 9 | 28 | 18.1 | 435 kB | 281 kB |
| 1.78 MB | 3, 13 | 11 | 7.6 | 172 kB | 119 kB |
| 3.21 MB | 7, 24 | 4 | 3.0 | vacuous | vacuous |

The first row has $q=2^{15}$ and the second $q=2^{14}$. The 435 kB, for example, are 21,504 names at 162 bits each.

These bounds are sensitive to the assumptions. With entropies 10% lower the depths are 12, 7 and 4, and once 16 MB are carried the bound on depth is 1. Nor need depth keep growing with $n$ if what is carried grows too. A further 210 bytes per leaf buy a slot for every 3,200 leaves. One chain for each slot, folding four leaves at a time, then has depth 800.

*Unmerging.* We assume commitments of 5.8 kB per column. Four fresh leaves fill 8 columns, so following the conjecture of Section H we take $\iota_j$ to be 45 kB, just under the size of eight commitments. On that basis, a strong unmerge to every level needs about 11 kB carried per leaf, against the 64 to 540 bytes above. The simple way, keeping the raw leaves and folding them again, takes 132 kB per leaf, or 0.54 GB for the whole chain.

### The token

The leading term of Theorem 14 reaches 1 when $\log_2Q=(t+b-\log_2(3.5Kf))/2$, and we give this as the token's bits of security. The next term is an error of $Kf(2\lambda+\Delta+2)2^{-b}$ per query. Both cover only the event Relabel. The last column is $\log_2$ of the classical queries in Theorem 15, at $c=1$.

We take 5 bits for the shape, $K=31$, $f=11$ and $\Delta=512$, which in two variables gives monomials for a record of up to 131,841 values. We use no work bits. Theorem 14 needs $Q\le 2^{\lambda}$, so we take $\lambda=128$ in the first two rows, 129 in the third and 256 in the last.

| Token | $t$ | $b$ | Bits of security | Error per query | Attack |
| --- | --- | --- | --- | --- | --- |
| 32 bytes | 95 | 156 | 120.4 | $2^{-138.0}$ | 127.5 |
| 32 bytes, with $f=8$ and $\Delta=1{,}242$ | 96 | 153 | 119.6 | $2^{-134.5}$ | 126.5 |
| 34 bytes, for P1 | 111 | 156 | 128.4 | $2^{-138.0}$ | 135.5 |
| 50 bytes, at the round error of P2 | 120 | 275 | 192.4 | $2^{-256.6}$ | 199.5 |

The terms added in (H1) and (H2) lower these figures. Chained tags of 256 bits take 128.4 to 127.7, and names of 256 bits take it on to 127.3, while the first two rows do not change. The last row, which sizes a token with no node to go with it, needs chained tags and names of 384 bits, and they take 192.4 to 191.7 and then 191.3. Shorter names limit the bound to half their length: 96 bits for the 192-bit names of the reference merge, and 84 for the 168-bit digests of the Module-SIS merge.

With $g=g'=14$ work bits, a 28.5-byte token gives the 120.4 bits of the first row. It costs $2^{14}$ tries at each of the two points, and nonces that stay with active records and are not in the 28.5 bytes. Its 67-bit tags collide after about $2^{47.5}$ queries.

The second row is for a node with up to eight children, as in Section G of [the Module-SIS merge](module-sis-forgetting-merge.md). It assumes a smaller field and weights of higher degree. The token has two other costs. The parent commits to a copy of each child's whole record, and for each active slot $V$ computes an inner product of the record's length.

Grover search shortens the attack of Theorem 15. At $c=1$ and two queries a step, it finds a false child with a given tag in about $(\pi/2)2^{t/2}$ queries. Given a table of $n'$ such children, as in the collision search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002), it finds a parent that matches one of them in about $(\pi/2)(2^b/n')^{1/2}$. At $n'=2^{(b-t)/3}$ the total is about $\pi 2^{b/3+t/6}$, which is $2^{69.5}$, $2^{68.7}$, $2^{72.2}$ and $2^{113.3}$ for the four rows of the table. The first three stay above the $2^{64}$ quantum queries that P1 aims at. The last falls short of the $2^{128}$ of P2. To reach it without work bits, a token needs $2b+t\ge 759$. At $b=275$ that takes a tag of 209 bits, and 62 bytes in all. Within 50 bytes it leaves a tag of at most 31 bits, far too short for Theorem 5.

## L. Ways around the law, and open problems

Each way around the history law gives up one of its hypotheses.

**Put the hash in a circuit.** Computing $G$ in the final or the recursive relation removes all the names, at the price of the random-oracle heuristic. [Our proofs that can be cut to any subset](subset-closed-stamps.md) leave 2.5 bytes per leaf and 32.5 per cut in this way.

**Use no oracle.** The merge in [our batch arguments from LWE](../short-proofs/coinless-lwe-batching.md) keeps no names, but its objects grow with a preset depth, and whether it supports cuts is open. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) use obfuscation to merge proofs at a size that is independent of depth, for languages that can be decided with a trapdoor. [Our self-incriminating recursion](self-incriminating-recursion.md) does this from circular LWE instead. Both of our constructions are asymptotic, and far too large to use.

**Carry more.** A party that keeps every sibling's body, or all the raw leaves, can rebuild short paths for any survivors.

Letting concurrent nodes share their challenges is no escape. It saves names across the width of the tree, but not along a path.

### Open problems

- Does a concrete merge provably meet (J), with fresh entropy in its bodies? Does one with short names meet (U), and (E) or (E′)? Does one meet the token's hypotheses (H2) to (H4), and can Theorem 14 be carried through a tree?
- Does the history law hold outside the node model, for all schemes with bounded bodies that keep the hash out of their circuits and do without such tools as obfuscation?
- When the removed bodies are not handed back, does the law survive copies of a body, or slots that are coded together? And what bound holds when $\mathrm{aux}$ depends on who survives, as it does with parity riders?
- Does overlap alone force bytes, as well as depth? And can some policy match Theorem 9, with depth $O(n/k)$?
- Can a token that Theorem 15 does not cover be shorter?
- Can a final proof keep the names, yet hide the tree's shape and order from those who read the chain?
- Do the lower bounds hold for quantum oracle queries, and what takes the place of Theorem 14 there?

### Lean and code

[The scripts](../../code/recursion/forgetting-merge-history-law/) compute the page's figures, and [the Lean proofs](../../lean/recursion/forgetting-merge-history-law/) cover the counting. In Theorem 6, the upper bounds of (i) to (iii) are `Touch.Run.arrivals_le`, `arrivals_le_raw` and `arrivals_le_cover`, the runs that attain them are `Touch.attain_classes` and `attain_raw`, part (iv) is `Touch.Run.shallow`, `shallow_cover`, `depth_sum_ge` and `mean` (the last claim, for the mean depth itself), and part (v), in the form $`(D+1)^k\le k!\,n<(D+1+k)^k`$ for $D=D(n,k)$, is `Touch.root_bounds`. Theorem 7(a) and (b) are `SlotLex.bound` and `SlotLex.optimal`, Theorem 9 is `Hits.depth_lower_bound`, and Lemma 12 is `NodeByteCount.nodes_le`.

On finite probability spaces, Lean also proves Theorem 2 from (J) (`Hits.hits`, `Hits.names_cost_bits`), the divergence step of Theorem 4 (`Hits.kl_event`) and the lower bound of Theorem 11 (`Undo.undo_advice`). Theorem 14 is `Cut.relabel_le`, without work bits or the terms added in (H1) and (H2), for an oracle that is sampled lazily and with records and lists that are functions of earlier answers. For the 32-byte token it gives a probability below 0.6 at $2^{120}$ queries (`Cut.token_32`), and two queries relabel with certainty if (H1) or (H2) is dropped (`Cut.without_H1`, `without_H2`). These are statements about abstract games. The model of Section A, its hypotheses (U), (E) and (E′), and the reductions are not formalized. The other results are proved on paper. Among them are Theorems 5 and 8, which tie these games to the bodies and names of a merge.
