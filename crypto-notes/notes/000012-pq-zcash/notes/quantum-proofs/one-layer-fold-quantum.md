# Quantum bounds for one hash-based proof and its fold

A hash-based proof starts as an *interactive oracle proof* (IOP). Merkle trees commit to the prover's long messages, and Fiat–Shamir supplies the challenges. Suppose that such proofs replace curves in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. How long must their digests be, and how small the error of each round, to stop a quantum forger? [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) give the form of the answer. We want it with small constants, since whatever the analysis loses is paid for in bytes.

We study the proofs of our [registry design](../systems/registry-specification.md), a ledger that merges proofs recursively using a fixed table of circuits. We analyze one layer of proofs, with the compression function as a quantum random oracle. We also analyze the *fold*, the sumcheck by which a *merge proof*, one that verifies others, combines the claims that it leaves unchecked.

A forger has two things to hope for. One is a lucky challenge, which a single try gives with probability at most $\varepsilon$, the largest *round error*. The other is an accident among the $n$-bit digests: a collision, or a new hash that lands on a digest already committed to. With $T$ quantum queries and $p=2^{-n}$, these contribute about $2T^2\varepsilon$ and $\frac89T^3p$ to our bound.

That bound is pessimistic in two ways. It counts every hash by an honest prover as a quantum query. It also lets the attacker make all its queries one after another, although a century has fewer than $2^{62}$ nanoseconds. We remove both charges from the term for lucky challenges, by following each potential challenge separately. An honest party need hash an input only once, so its luck grows only linearly with its queries. An attacker with only $D$ rounds of parallel queries gets $2DT\varepsilon$ in place of $2T^2\varepsilon$. The digest term can also gain from limited depth, but it still counts honest hashes as quantum queries.

The analysis of parallel queries brings a loss of its own. Whether a challenge is lucky depends on everything committed before it, and hence on as many as $2^{29}$ hashes. Each is a target, because the forger can commit to a tree with a gap, see the challenge, and then search for a preimage to fill the gap. A direct bound multiplies the digest term by the number of targets.

Our remedy is *slack*. Suppose that what matters is whether the committed word agrees with some codeword in 50,000 places. Filling in a subtree of eight leaves can tip the balance only if the agreement was already 49,992 or more. So the challenge was already lucky by a slightly looser standard, and such challenges are still rare. Only the nodes over large subtrees, the opened paths and the hash chains above the trees count in full, about $2^{14}$ targets in all. The protocol does not change.

## 0. Results

Let $P$ be the probability that the extractor fails to find a witness for some accepted proof. Apart from lower-order terms and honest queries, Theorem 1 gives the first bound below, at any depth. Theorems 3 and 4 give the second, at depth $D$, with $m$ about $2^{14}$:

```math
P\lesssim\frac{8}{9p^2}\Big[(\varepsilon+Tp)^{3/2}-\varepsilon^{3/2}\Big]^2,\qquad P\lesssim\Big(\sqrt{2DT\varepsilon}+\sqrt{1.5\,mDT^2p}\Big)^2.
```

Against an attacker of any depth, Theorems 2 and 3′ make the term in $\varepsilon$ grow only linearly with honest queries. Theorem 5 treats the fold. Theorem 6 shows that fresh salts, if a ledger has an honest source of them, shrink the $D$ in $DT\varepsilon$ from its lifetime to the time for which a proof is valid, at the price of a factor 4.

We use three [profiles](../../conventions.md#security-bounds), at the registry design's parameters, and on this page P1, P2 and PD are short for these sets *as specified*. P1 aims at $2^{64}$ quantum queries, P2 at $2^{128}$, and PD at $2^{128}$ within depth $2^{62}$. Challenges come from a field of size $q$. On this page, *bits* are $\log_2$ of the number of queries at which a bound reaches 1. The last column is $\log_2$ of the cost of the cheapest forgery of a proof that we sketch against our own construction (Section 7).

| Profile | $n$ | $\varepsilon$ | $q$ | Attacker | Our bound, bits | Our attack |
|-|-:|-|-|-|-:|-:|
| P1 as specified | 256 | $2^{-132}$ | $2^{192}$ | classical | 128.4 | 133.6 |
| | | | | quantum | 65.5 | 82.2 |
| | | | | quantum, depth $2^{62}$ | 69.0 | 101.3 |
| P2 as specified | 392 | $2^{-264}$ | $2^{320}$ | quantum | 130.5 | 137.2 |
| PD as specified | 336 | $2^{-192.3}$ | $2^{256}$ | quantum, depth $2^{62}$ | 128.0 | 144.7 |

The round errors are those of the proof shapes in Section 8. By [our count of bytes](../../code/quantum-proofs/one-layer-fold-quantum/rounds.py), PD's proofs take 56% to 64% of the size of P2's.

The table is for one layer, and the design has up to 15. Passing between layers needs the random-oracle heuristic, since circuits compute the hash. If the layers' errors add, P1's quantum figure falls to 63.5 bits, just under its target. P2 keeps 129.0 if its statements are also hashed to 392 bits (Section 9), but PD falls to 124.8. *Wide PD*, with 360-bit digests and $\varepsilon=2^{-197}$, regains the target at 59% to 68% of P2's size.

## 1. Objects and games

We rely on [our toolkit of oracle lemmas](quantum-oracle-kit.md), whose results have labels such as K4a and S5. "The IOP" is [our binary-field IOP](../zero-knowledge/hiding-binary-iop.md), and its hashes are laid out as in Section 1 of [the tower theorem](../recursion/tower-theorem.md).

**The proof.** The prover commits to words $u_0,\dots,u_J$, one for each *code level*. The word $u_l$ has $n_l=t_l2^{d_l}$ symbols, and its rows should be Reed–Solomon codewords of degree at most $D_l$. It is cut into $t_l$ *strata*, each with its own Merkle tree, and the verifier opens one leaf in each. A *shape* is a choice of these sizes.

There are four kinds of hash call. A chain of *leaf* calls hashes a symbol, and a *node* call hashes up to three children. A chain of *root* calls hashes the roots of one level's strata. The chain of *transcript* calls absorbs these results and the short messages, and produces the challenges.

**Cells.** A call takes a tweak, a key and a message block. We treat the compression function that answers it as a random oracle (the toolkit's model M). A *component* is a triple of a version of the circuit table, a level in the tower of merges, and a shape's number (its *geometry*). Proofs in one component share their tweaks, and different components have disjoint ones. A component's *positions* are the tweaks that its verifier can use.

A *cell* is a position together with a key and a block. A long challenge is squeezed from one input under successive counters, and we regard all these outputs as the value of a single cell, in a set $Y$. Its first $n$ bits are the digest, so each digest has density $p$ and $1/|Y|\le p$. The oracle $H$ covers the cells of any set of components, such as a layer, which is one level of the tower. The circuit table, its matrices $\mathbf M$, its digest $\mathsf{reg}$ and the relations are constants, fixed before $H$. Everything else is part of the attacker.

**Slots and classes.** A *slot* is an $n$-bit field of an input that should hold the digest from one child position. We say that it *names* that value at the child. In a chain, the key of each call after the first is a slot for the previous call. The other slots hold a node's children, the strata's roots, and the end of a root chain where the transcript absorbs it. Unused fields and zero keys name nothing. By inspection of the layout, each position has at most one parent slot (the IOP's Rule T).

We sort the $N$ positions of a component into $h$ *classes*, so that children have lower class than their parents. Tree and root positions take classes $1,\dots,h_t$ by height within their code level, and transcript call $i$ takes class $h_t+1+i$. Class $j$ has $N_j$ positions. The verifier's calls use $v$ positions in all, those of the transcript and the root chains included.

**The walk.** A database $\mathsf{Db}$ gives values to some cells. To see what a cell $z$ commits to, we *assign* $z$ to its position and walk down. An assigned input names a value $v_b$ at each child $b$, and a *match* is an entry at $b$ with digest $v_b$. If there is exactly one match, we assign it. Otherwise $b$ is *unresolved*, and nothing below it is assigned. The walk is *clean* if no named value has two matches. It reads only classes below that of $z$, looks entries up only by digest, and names at most one value at each position.

Let $z$ be the last call before a challenge. Its *reading* $\mathrm{rd}(z)$ is defined if all transcript positions below it are assigned, and the first has the key $\mathsf{reg}$ and the block $(1,X,\mathsf{id},\mathsf{level},0)$. Here $X$ is the statement, and the table must list the circuit $\mathsf{id}$ at this level and shape. The reading is the IOP's transcript so far: $(\mathsf{id},X)$, the messages, the earlier challenges and the words $u_l$. A symbol is read as zero if anything on its path or leaf chain is unresolved. Padding and unused fields are ignored.

**Bad sets.** Each reading has two sets of lucky values for the next challenge: $B^1(\mathrm{rd})$, of density at most $\varepsilon$, and a looser $B^0(\mathrm{rd})$, of density at most $\varepsilon_0$, which we need only for slack. Theorems 1 to 3′ and 6 assume the following, and Theorem 4 proves it for the IOP.

**Hypothesis RBR (round-by-round knowledge).** There is an extractor $E$ that maps every transcript which the IOP accepts, and which has no challenge in $B^1$, to a valid witness for $(\mathsf{id},X)$.

We track three kinds of event on databases:

- $g_z$: the cell $z$ is in $\mathsf{Db}$, its walk is clean, $\mathrm{rd}(z)$ is defined, and $\mathsf{Db}(z)\in B^1(\mathrm{rd}(z))$.
- $g^0_z$: the same with $B^0$, but the walk need not be clean.
- $\mathrm{CL}$: two entries have the same position and digest.

**Game KS (knowledge soundness).** A quantum attacker $\mathcal A$, unbounded between queries, makes at most $T_A$ queries in $D$ parallel rounds. At any time it may send the classical challenger $\mathcal C$ a *record*: a table version, circuit, level, statement and proof. The challenger rejects a record if the table does not list its circuit at that level, or if $H$ does not cover its component. Otherwise it runs the verifier, evaluating the matrices correctly and leaving unused fields unchecked. This verifier makes every check of the IOP's, on the messages, challenges and symbols that its hash calls give it (clause 2 of Assumption FC in the tower theorem). It reads whole cells and logs each input with its value, $\ell$ pairs in all, counted once for each record.

The challenger may include any other classical party whose queries it logs, such as honest provers or the attacker's classical machines. It keeps its whole history, and never queries an input twice. It makes at most $T_C$ queries in $D_C$ rounds, and $T=T_A+T_C$. A counter records the queries made, and a round of $\mathcal A$ is refused if the counter, less the logged queries, would pass $T_A$.

The extractor simulates $H$ by [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, which keeps a superposition of databases. It measures $\mathsf{Db}$ once, at the end. For each record it outputs $`E(\mathrm{rd}(x^*),y^*)`$, where $`(x^*,y^*)`$ is the logged pair of the last transcript call. The exact simulation takes on the order of $nT^2$ gates. With quantum RAM, $2^{64}$ to $2^{76}$ queries at P1 take about $2^{22.2}$ to $2^{22.7}$ gates each, with an error below $2^{-10}$ that adds to $P$ (Section 5 of [the quantum tower theorem](tower-quantum-theorem.md)).

**Fact 0.** Suppose that a record is accepted, $\mathsf{Db}$ contains its pairs, the walk from $`x^*`$ is clean, and no $g_z$ holds. Then the extracted witness is valid.

*Proof.* From $`x^*`$ downward, each of the verifier's pairs is a match, and so the only one. Hence $`\mathrm{rd}(x^*)`$ has the verifier's messages, challenges and opened symbols, and the IOP accepts it. The walk from the call $z$ that produced any challenge is part of this walk, so it is clean and reads the transcript up to that point. Since $g_z$ fails, the challenge is outside $B^1$. Now apply RBR. ∎

Outside $\mathrm{CL}$ every walk is clean, and by K4e the measured database misses a logged pair with probability at most $2\ell p$. So, for all records, circuits and statements at once,

```math
P\le\Pr[\mathrm{Bad}]+2\ell p,\qquad\mathrm{Bad}=\mathrm{CL}\text{ or some }g_z.
```

There is no union over circuits, because the reading shows $\mathsf{id}$ in the clear.

## 2. Sharper compressed-oracle lemmas

In the compressed oracle, a cell is a register with basis $`Y\cup\{\bot\}`$. Let $\phi$ be the uniform superposition over $Y$, and let $S$ swap $\phi$ with $\bot$. With the response in the Fourier basis, a query acts on the cell as $U=SOS$, where $O$ multiplies each value by a character and fixes $\bot$. A *block* is a subspace in which a round's inputs and characters are fixed, and where needed the contents of the other cells. On a block, the round is a tensor product of such operators. We identify each set with its projector.

How much amplitude can one query move into a set $L$ of density $q$? (In this section $q$ is a density.) The toolkit's K4a gives $\sqrt{6q}$, but that covers states which never occur. Before conjugation by $S$, a cell never holds $\bot$. So throughout a run, on every block and even between the factors of a round, each cell is orthogonal to $\phi$. Call such states *real*. Since $U\phi=\phi$, the contraction $\hat U=U-|\phi\rangle\langle\phi|$ agrees with $U$ on real states, and we may use it instead. For the trivial character we put $\hat U=1$.

**Lemma A (one cell).** Let $L\subset Y$ have density $`q<1`$, and let $\psi$ be real.

1. $`\|L\hat U(1-L)\|^2\le3q`$ and $`\|(1-L)\hat UL\|^2\le3q`$. The off-diagonal part of $L\hat UL$ has norm at most $4q$.
2. $`\|LU(1-L)\psi\|^2\le(2q+4q^2)\|\psi\|^2`$.
3. Let $P'$ be $1-L$ with the line through $(1-L)\phi$ removed. Then $(1-L)U\psi=P'U(1-L)\psi+P'UL\psi+\xi$, where $`\|P'UL\|^2\le2q`$, $P'\xi=0$ and $`\|\xi\|^2\le\frac q{1-q}\|\psi\|^2`$.

*Proof.* For a nontrivial character, $`O^*\phi`$, $\phi$ and $\bot$ are orthonormal, and $`\|L\phi\|=\|LO\phi\|=\sqrt q`$. As in K4a,

```math
LU(1-L)=-\big(|L\phi\rangle\langle O^*\phi-\phi|+|LO\phi\rangle\langle\phi-\bot|\big)(1-L).
```

(1) Passing to $\hat U$ turns the first bra into $`\langle O^*\phi|`$. On a unit vector the two bras then give amplitudes $a,b$ with $a^2+b^2/2\le1$, so $a+b\le\sqrt3$. The adjoint $`\hat U^*`$ has the same form. Also $`L(\hat U-O)L=-|L\phi\rangle\langle LO^*\phi|-|LO\phi\rangle\langle L\phi|`$ has norm at most $2q$, and removing the diagonal at most doubles that.

(2) Put $\psi'=(1-L)\psi$. The terms in $`\langle O^*\phi|`$ and $\langle\bot|$ contribute at most $`\sqrt{2q}\,\|\psi'\|`$. Since $\psi$ is real, $\langle\phi|\psi'\rangle=-\langle\phi|L\psi\rangle$ has norm at most $`\sqrt q\,\|L\psi\|`$, and it multiplies a vector of norm at most $2\sqrt q$. Combine the two by Cauchy–Schwarz.

(3) We have $`(1-L)UL=-(1-L)\big(|O\phi-\phi\rangle\langle L\phi|+|\phi-\bot\rangle\langle LO^*\phi|\big)`$. The projector $P'$ kills $\phi$ and leaves two orthogonal kets of norm at most 1, which gives $2q$. The vector $\xi$ is the component of $w=(1-L)U\psi$ along $(1-L)\phi$, and $\langle\phi|w\rangle=-\langle\phi|LU\psi\rangle$ because $U\psi$ is real. ∎

The toolkit's recursions K4b and K4d use only K4a and the fact that a query is a contraction, so they hold for $\hat U$. Its collision bound (C) therefore halves, to $6kTp$ for $k$ parallel queries. Splitting the rounds by party (S4) gives

```math
\Pr[\mathrm{CL}]\le\mathrm{cl}:=6Tp\big(\sqrt{DT_A}+\sqrt{D_CT_C}\big)^2.
```

**Unrolling.** To bound an event $Z$ that is false at the start, we follow the part of the state that lies in it. Suppose that every step $i$ satisfies $`Z_i\psi_i=X_iZ_{i-1}\psi_{i-1}+\mathrm{err}_i`$. Here $X_i$ is a contraction that commutes with the challenger's past, the counter and, within a round, the inputs. Then the final $Z\psi$ is the sum of the errors, each propagated by the later $X_i$.

In general their norms add. This is Grover's speedup: $T$ errors of norm $\sqrt\varepsilon$ can make a probability of $T^2\varepsilon$. But take a group of errors in which each new one is orthogonal to the sum of the earlier ones, as propagated up to its step. Within such an *orthogonal group* only the squares add, so we look for large groups. One example is S5. If rounds are split into single queries, the errors made as the counter moves from $s-1$ to $s$ form an orthogonal group.

**Lemma B (sequential queries, with constant 2).** Let $\mathrm{Bad}$ be a set of databases, false at the start, which may depend on the challenger's history. Suppose that for every database of fewer than $s$ entries and every new input, adding a uniform value flips $\mathrm{Bad}$, in either direction, with probability at most $`d_s<1`$. Let $\eta$ bound the sum, over the challenger's steps, of the probability that the step makes $\mathrm{Bad}$ true. Then

```math
\sqrt{\Pr[\mathrm{Bad}]}\le\sum_{s\le T}\sqrt{2d_s+4d_s^2}+\sqrt{\sum_{s\le T}\frac{d_s}{1-d_s}}+\sqrt\eta.
```

*Proof.* Unroll over single queries. On a block, $\mathrm{Bad}$ is $L$ or $1-L$, where $L$ is the set of values that flip it. In the first case take $X=LUL$, with the error of Lemma A(2). In the second take $X=P'U(1-L)$, with the errors $P'UL\psi$ and $\xi$ of Lemma A(3). Grouping all errors except the $\xi$ by counter value gives the first sum. The $\xi$ form a single group, since on a block with $\xi\ne0$ the step's $X$ sends the earlier ones into the range of $P'$. They give the second term. The challenger's steps are treated as in K4b. ∎

For collisions $d_s=(s-1)p$. We write $`\mathrm{col}(T)=\frac89T^3p\,(1+o(1))`$ for the resulting bound.

For parallel queries, we need to know how one slot behaves when $k\le T$ cells at its child position are queried together. Let $L_i$ say that cell $i$ has the named digest. The slot's *pattern* is "none" if no cell does, $(i,y)$ if only cell $i$ does and its full value is $y$, and "many" otherwise. The *off-pattern* part of an operator is the part that changes the pattern. Put

```math
\gamma=\sqrt{6Tp},\qquad\kappa=3p(1+\gamma)^2\approx3p.
```

**Lemma C (one slot).** Let $W$ be the tensor product of the $k$ operators $\hat U_i$, or of their adjoints, and let $Q$ be "not many".

1. The off-pattern part of $QWQ$ has squared norm at most $\kappa k$.
2. $`\|(1-Q)WQ\|^2\le2\kappa k`$.
3. Merge "none" and "many" into one pattern, "unresolved". Then the off-pattern part of $W$ has squared norm at most $3\kappa k$, as does its part from resolved to unresolved. Its part that moves the match to a different cell has norm at most $3kp$.
4. $`\|(1-\mathrm{none})\,W\,\mathrm{none}\|^2\le3kp`$.

*Proof.* (4) Use $1-\mathrm{none}\le\sum_iL_i$ and Lemma A(1).

(1) The moves from "none" to one match are bounded by (4), and the reverse moves by its adjoint form. Their domains and ranges are orthogonal, so together they have norm at most $\sqrt{3kp}$. The moves from one match to another form a $k\times k$ block matrix. Off the diagonal, one cell leaves and another enters, which has norm at most $3p$. On the diagonal, a change of value has norm at most $4p$. The matrix thus has norm at most $4kp\le\gamma\sqrt{3kp}$.

(2) For a unit vector $\psi$ in $Q$, put $`a_i=\|L_i\psi\|`$. Then $`\|L_iL_jW\psi\|\le\sqrt{3p}\,(a_i+a_j)+3p`$, and $`\sum_{i<j}(a_i+a_j)^2\le2(k-1)`$. Since $`1-Q\le\sum_{i<j}L_iL_j`$, the norm is at most $\sqrt{6kp}+3kp/\sqrt2$.

(3) The moves from one match to "none" and to "many" add in squares, to a norm of at most $\sqrt{9kp}+3kp/\sqrt2$. The reverse moves are the adjoint form. Add $4kp$ as in (1), and use $6.2kp\le\gamma\sqrt{9kp}$. ∎

## 3. Sequential bounds

Tweaks make the sequential case simple. A new digest matters only at its own position, and each old entry has an interest in at most one value there.

**Theorem 1 (any depth).** Against classical queries, $P\le T\varepsilon+T^2p/2$. Against quantum queries at any depth, if $`d=\varepsilon+Tp<1`$,

```math
P\le\bigg((1+d)\frac{2\sqrt2}{3p}\Big[(\varepsilon+Tp)^{3/2}-\varepsilon^{3/2}\Big]+\sqrt{\frac{Td}{1-d}}\bigg)^2+2\ell p.
```

*Proof.* We show that $d_s\le\varepsilon+(s-1)p$. Take a database of fewer than $s$ entries and a new input $x$ at position $b$. If the database is in $\mathrm{CL}$, nothing flips. Otherwise each entry forbids at most one digest: its own if it is at $b$, or the one that it names if it is at the parent of $b$. If the new digest avoids these, no collision appears and no old walk changes, so every old $g_z$ keeps its truth value. The reading of $x$ does not depend on the value of $x$, so $g_x$ has density at most $\varepsilon$.

Classically, sum these densities. Quantumly, apply Lemma B and bound its first sum by an integral. Here $\eta=0$, since $\mathrm{Bad}$ depends only on the database. ∎

For a bound in terms of $\varepsilon$, the constant is near the best possible. A Grover iteration takes two queries, so search in a set of density $\varepsilon$ succeeds with probability about $T^2\varepsilon$, against our $2T^2\varepsilon$.

But $T$ includes honest work. A prover hashes every position once and searches for its nonces, which at P1 [comes to](../../code/quantum-proofs/one-layer-fold-quantum/shapes.py) $2^{22.4}$ calls in a shape that holds an ordinary payment. So $2^{48}$ payments take $2^{70.4}$ queries, which we round up to $2^{71}$, and that alone makes Theorem 1 vacuous. We would like the errors of honest queries to add in squares, and they do if we look at one challenge at a time.

**Per-cell recursion.** Let $`\mu=\sum_z\|g_z\psi\|^2`$ in the final state, the expected number of lucky entries. Then $P\le\Pr[\mathrm{CL}]+\mu+2\ell p$. We unroll each $g_z$ separately, with rounds split by party, and combine the results by the triangle inequality in $\ell_2$ over $z$. Errors come from *own steps*, which query $z$, and from *link steps*, which query cells below it.

We arrange that an own step queries nothing that the walk from $z$ reads. On a block, $g_z$ is then a fixed set of density at most $\varepsilon$ in cell $z$, and the step's other factors commute with it. By Lemma A(2), the squared error is at most $e_2\Pr[z\text{ is queried}]$, where $e_2=2\varepsilon+4\varepsilon^2$. Summed over $z$, this is $e_2$ times the round's expected width. So the attacker's rounds give $\sqrt{e_2DT_A}$ by Cauchy–Schwarz, or $`\sqrt{e_2}\,T_A`$ if they are split into single queries.

Now consider the challenger. Its error lies in the event that it queries $z$ at this step, which the history records, and which happens at most once in each history. So all of the challenger's own steps on $z$ form one orthogonal group, and over all $z$ they give only $\sqrt{e_2T_C}$. Own steps thus contribute

```math
\mathrm{own}(\varepsilon)=\sqrt{e_2}\,\big(\sqrt{DT_A}+\sqrt{T_C}\big).
```

**Theorem 2 (mixed budget).** At any depth,

```math
P\le\mathrm{col}(T)+\Big(\sqrt{e_2}\,\big(T_A+\sqrt{T_C}\big)+\sqrt{4T^3p/3}\Big)^2+2\ell p.
```

*Proof.* It remains to bound the link steps, which we take one query at a time. For a query $x\ne z$ at position $b$, the walk above $b$ is fixed and names at most one value $v_b$. So $G=g_z$ is constant in cell $x$ outside a set $L$ of density $p$. The error $G\hat U(1-G)$ has a part that crosses the boundary of $L$, of squared norm at most $3p$ by Lemma A(1), and a part between two disjoint subsets of $L$, of norm at most $2p$ by its proof. The two have orthogonal domains if $G\subseteq L$, and orthogonal ranges otherwise. So the squared error is at most $3p+4p^2$, and it is zero unless $z\in\mathsf{Db}$. The sum over $z$ is at most $(3p+4p^2)(s-1)$ at the $s$-th query. Now group by counter value, and use $`\sum_{j<T}\sqrt j\le\frac23T^{3/2}-\frac12T^{1/2}`$. The last term absorbs the $4p^2$ if $Tp\le1$, and otherwise the bound exceeds 1. ∎

For those $2^{71}$ honest queries alone, this bound is $2^{-41.8}$, nearly all of it from the digest terms, which still count them as quantum. Section 8 of [the tower theorem](../recursion/tower-theorem.md) calls for such a mixed form of its Lemma D.

## 4. Depth-limited bound

We now make slack precise. We may treat a position as *light* if no change at or below it can carry a challenge from outside the loose set $B^0$ into $B^1$.

**Hypothesis ROB (robust bad sets).** Given a cell $z$, its value and the transcript entries that its walk assigns, the tree positions split into *strong* and *light*. Transcript and root positions are always strong. Class $j$ has at most $m_j$ strong positions, where $m_j$ depends only on the position of $z$, and $m\ge\sum_j(m_j+2)$. Suppose that two databases give $z$ the same value $y$, and walks that differ only at or below one light position, with readings $\mathrm{rd}$ and $\mathrm{rd}'$. Then $y\in B^1(\mathrm{rd})$ implies $y\in B^0(\mathrm{rd}')$.

**Theorem 3 (bounded depth).** Assume ROB, and let $m$, $N$ and $h_t$ be maxima over the components. Put

```math
\mathrm{lk}(c)=\sqrt{\kappa cDT\min(T/2,T_A)}+\sqrt{\kappa cD_CT_CT},\qquad R_0=\mathrm{own}(\varepsilon_0)+\mathrm{lk}(3N).
```

Then $P\le\mathrm{cl}+\mu+2\ell p$, where

```math
\begin{aligned}\sqrt\mu\le{}&\mathrm{own}(\varepsilon)+\mathrm{lk}(m)+\big(D\sqrt{T_A}+D_C\sqrt{T_C}\big)\sqrt{\kappa h_tN}\,R_0\\&+\frac{\kappa N}2\sqrt T\,\big(T_A\sqrt D+T_C\sqrt{D_C}\big).\end{aligned}
```

With no light positions, any sets $B^1$ that satisfy RBR will do. Then $m=N+2h$, and the last two terms are absent.

The four terms pay for querying $z$ itself, changing a strong position, changing one light position, and changing several light positions at once. To see what slack saves, take PD with $T=2^{128}$ and $N=2^{29}$. For one cell $z$, the squared amplitude of a light change is only about $\kappa NDT=2^{-115}$. It becomes too large only when we sum over the $2^{128}$ cells that the attacker may have queried. Under ROB we need sum only over cells already in $g^0_z$, and their expected number is at most $R_0^2$, about $2^{31}$ when $\varepsilon_0=2^{-160}$. The proof gives up a factor $Dh_t$ on that product, and the last two terms come to $2^{-7.7}$.

*Proof.* Apply each round class by class, lowest first, taking class $j$ of all components in one step. If $z$ has class at most $j$ and the step does not query it, $g_z$ is unaffected. So for a link step, fix $z$ of higher class, and a block that fixes all cells outside the step. Let $K_j$ of the queried cells lie in the component of $z$, with $k_b$ of them at position $b$. Nothing happens unless $z\in\mathsf{Db}$ and, for a tree class, $\mathrm{rd}(z)$ is defined. The walk above class $j$ is fixed on the block. So are the values that it names in class $j$ and, for a tree class, the split into strong and light.

*Patterns.* Take a position $b$ at which a value is named. If two unqueried entries match there, or the upper walk is unclean, then $g_z=0$. If one matches, let $Q_b$ be the single pattern "none". Otherwise take $Q_b$ and its patterns from Lemma C. The step's factors at positions where nothing is named commute with $g_z$, $g^0_z$ and the patterns, so we drop them. Different positions have different cells, so with $Q=\bigotimes Q_b$ we have $V:=Q\hat UQ=\bigotimes V_b$. Write $V_b=M_b+A_b$, where $M_b$ keeps the pattern and the off-pattern part has $`\|A_b\|\le\sqrt{\kappa k_b}`$. A tuple of patterns fixes the assigned inputs, their values and the lower walk. Hence $G:=g_z$ is a set of such tuples, inside $Q$.

*One step.* Amplitude can enter $G$ from outside $Q$, or from another tuple in $Q$. For the first, use $1-Q\le\sum_b(1-Q_b)$ and Lemma C(2) and (4) on the adjoint, to get $`\|Q\hat U(1-Q)\|^2\le2\kappa K_j`$. For the second, telescope over the strong positions and expand over the light ones:

```math
V=R+M_{\mathrm{strong}}\otimes(M_{\mathrm{light}}+V_1+V_2).
```

Here $`\|R\|\le\sum_{b\text{ strong}}\sqrt{\kappa k_b}\le\sqrt{\kappa m_jK_j}`$. The first-order part $`V_1=\sum_bA_b\otimes M_{\mathrm{others}}`$ has norm at most $\Theta=\sqrt{\kappa N_jK_j}$, and telescoping twice bounds the remainder $V_2$ by $\Theta^2/2$. The product of all the $M_b$ moves nothing into $G$. Each term of $`M_{\mathrm{strong}}\otimes V_1`$ changes the pattern of just one light position, so ROB gives

```math
G\,(M_{\mathrm{strong}}\otimes V_1)=G\,(M_{\mathrm{strong}}\otimes V_1)\,g^0_z.
```

(The subtree being replaced may be unclean, which is why $g^0_z$ does not ask for a clean walk.) Write $1_z$ for the event $z\in\mathsf{Db}$, and $\langle\cdot\rangle$ for expectation in the state $`\psi_{s,j}`$ before step $j$ of round $s$. The parts of the state inside and outside $Q$ are orthogonal, and $K_j\le T_A$, so the step's error is at most

```math
\sqrt{\kappa(m_j+2)\langle K_j1_z\rangle}+\sqrt{\kappa N_jT_A}\,\|g^0_z\psi_{s,j}\|+\frac{\kappa N_j}2\sqrt{\langle K_j^21_z\rangle}.
```

In the challenger's rounds, read $T_C$ for $T_A$. For each of the three terms we now sum over $j$, square, and sum over $z$.

*Strong positions.* Let round $s$ have width $W_s$, and let $`C_{s-1}`$ be the counter before it. Since we go lowest first, the round has not yet touched any cell above class $j$, so $`\sum_z1_z\le C_{s-1}`$. By Cauchy–Schwarz, the first term gives at most $`\kappa m\langle W_sC_{s-1}\rangle`$. The counter's expected square changes only in rounds, by $`\langle2W_sC_{s-1}+W_s^2\rangle`$, so $`\sum_s\langle W_sC_{s-1}\rangle\le T^2/2`$. This sum is also at most $T_AT$ over the attacker's rounds, and $T_CT$ over the challenger's, which we number along each history. Cauchy–Schwarz over the rounds gives $\mathrm{lk}(m)$.

*Light positions.* The second term occurs only in the $h_t$ tree classes. It gives at most $\kappa T_ANh_tR_0^2$ for each round, provided that $`\sum_z\|g^0_z\psi\|^2\le R_0^2`$ at every step. The third gives at most $(\kappa N/2)^2TT_A\langle W_s\rangle$. Adding square roots over the rounds yields the theorem's last two terms.

For the proviso, run the same recursion on $g^0_z$, which is a set of tuples of the patterns of Lemma C(3). A position with one unqueried match is covered by Lemma C(4), and one with more is constant. The squared error is at most $3\kappa N_j\langle K_j1_z\rangle$, which gives $R_0$. A run that is stopped early, even at a point that depends on its history, obeys the same bound. ∎

This argument meets the conditions S7(i)–(v) that the toolkit sets for bounds on links. In particular, $\mathrm{CL}$ is paid for once, and not in every class.

**Theorem 3′ (an attacker of any depth).** If only the challenger's depth is limited, Theorem 3 holds with these substitutions:

- in $\mathrm{own}$, replace $\sqrt{DT_A}$ by $T_A$;
- in $\mathrm{lk}$, replace the first root by $T_A\sqrt{3pT}$;
- in $\mathrm{cl}$, replace $\sqrt{DT_A}$ by $T_A/\sqrt2$;
- everywhere else, put $D=0$.

The first two also apply inside $R_0$.

*Proof.* Unrolling allows any sequence of steps. Keep the challenger's rounds, and split the attacker's into single queries. Group those by the attacker's own counter, which the challenger's rounds leave fixed. As in Theorem 2, a link step for $g_z$ or $g^0_z$ has squared error at most $(3p+4p^2)\langle1_z\rangle$. At most $T-1$ other cells are in $\mathsf{Db}$, so this sums to at most $3pT$ unless $Tp>3/4$, when the bound exceeds 1. The event $\mathrm{CL}$ flips on a set of density at most $Tp$, so by Lemma A(1) its squared error is at most $3Tp$. ∎

### Robust sets for the IOP

At code level $l$, the IOP's challenges combine the rows of the committed word in $K_l$ *row folds*, which are unrelated to the fold of Section 5. The word has up to $2^{k_l}$ rows to fold, so $K_l=k_l$, plus one for the challenge $\lambda_3$ at level 0 of a hiding proof. Call the successive words $`w_0=u_l,\ w_1,\dots,w_{K_l}=\bar u_l`$. The prover then commits to the next level and answers at an out-of-domain point $\zeta$. An *opening round* (the IOP's query round) checks the new commitment against $\bar u_l$ at one symbol in each stratum, after $g_l$ bits of grinding. After level $J$, the prover sends its last polynomial $`f_{J+1}`$ in full.

For a tuple $c$ of polynomials, let $S(c,w)$ be the set of places where it agrees with the word $w$, and let $\mathrm{ag}(c,w)=|S(c,w)|$. The IOP's soundness proof calls $c$ *live* if it satisfies the verifier's current claims. We use that predicate without its clause on agreement, so liveness depends only on $c$, the short messages, the challenges and the opened symbols. As in that proof, agreement above the degree forces a tuple's witness rows to lie in the base field, and its zero rows to vanish.

That proof uses one threshold for agreement at each level. We use a staircase, allowing each row fold to gain $s$ places. For each level choose $a=a_l$ and $s=s_l$, and put $b_i=a+(i+1)s$. We require

```math
a^2>n_lD_l,\qquad a>D_l,\qquad a-D_l>(K_l-1)s,\qquad b_{K_l}\le n_l.
```

At most $L(b)=\lfloor n_l(b-D_l)/(b^2-n_lD_l)\rfloor$ tuples agree with a word in $b$ or more places. By the IOP's Lemma 2, for all but $`B'(b)=E_b\,q/(q-1)`$ challenges of a row fold, each such tuple is the fold of a *parent* with the same agreement set. Here $E_b$ is the count in part 1 of [the theorem on mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md), for lines at agreement $b$. Our figures use the larger closed form in its part 2, at the least multiplicity that $b$ allows. There is one for every $b\ge a$, since $a^2>n_lD_l$.

For $`\chi\in\{1,0\}`$, a challenge lies in $B^\chi$ in the following cases.

- *Rounds before the first row fold,* from $\rho$ to $(\sigma,\sigma')$. Some $c$ with $\mathrm{ag}(c,u_0)\ge a+\chi s$ becomes live. The density is that of the IOP's Theorem 1, with list size $L(a+\chi s)$.
- *Row fold $i$.* Put $b=b_i-(1-\chi)s$. Some $c$ with $\mathrm{ag}(c,w_i)\ge b$ is live afterward, but no live $c'$ with $`\mathrm{ag}(c',w_{i-1})\ge\mathrm{ag}(c,w_i)-\chi s`$ folds to it. The density is at most $(B'(b)+2L(b))/q$. Indeed, if $c$ has a parent with the same agreement set, that parent is one of $L(b)$ tuples and is not live, so at most two challenges make its fold live.
- *The point $\zeta$ of level $l$.* Two tuples with $\mathrm{ag}(\cdot,u_l)\ge a+\chi s$ agree at $\zeta$. The density is at most $`\binom{L(a+\chi s)}2D_{l-1}/q`$.
- *The opening round of level $l$.* The candidates are $`f_{J+1}`$ if $l=J$, and otherwise the tuples with $`\mathrm{ag}(c,u_{l+1})\ge a_{l+1}+\chi s_{l+1}`$. The grinding bits are zero, and some candidate $c$ is live afterward although it broke the old claim or is far from $\bar u_l$. Put $`b=b_{K_l}`$. For $\chi=1$, *far* means $`\mathrm{ag}(c,\bar u_l)<b`$, and we also require the preceding $\zeta$ to be outside $B^1$. For $\chi=0$, it means that $S(c,\bar u_l)$ has fewer than $b$ places outside some stratum.
- *The last rounds.* These keep the IOP's sets, of density $2/q$.

With at most $L$ candidates, the opening round has densities at most

```math
2^{-g_l}\bigg[\Big(\frac{b-1}{n_l}\Big)^{t_l}+\frac{(t_l+1)L}q\bigg]\quad\text{and}\quad2^{-g_l}L\bigg[\Big(\frac{b-1}{n_l-2^{d_l}}\Big)^{t_l-1}+\frac{t_l+1}q\bigg]
```

for $\chi=1$ and $\chi=0$. The first is by the IOP's argument. For the second, apply the IOP's Lemma 3 to each candidate on the remaining strata. Unless every opened place is in the agreement set, the candidate's error is a nonzero polynomial in the batching challenge.

A round's *active* tree is that of its candidates' level; once $`f_{J+1}`$ is sent, there is none. The strong tree positions for $z$ are the paths and leaf chains opened up to and including the round of $z$, and the *heavy* positions of the active tree, those over more than $s$ leaves. Let level $l$ have $`\mathit{Hv}_l`$ heavy positions.

The extractor $E$ works from $l=J$ down to 0. It takes $`S=S(f_{l+1},\bar u_l)`$ and decodes each row of $u_l$ on $S$, within the unique-decoding radius $(|S|-D_l-1)/2$, to get $f_l$ and finally the witness. The IOP's own extractor only interpolates. Decoding still takes quasilinear time, and does not depend on $a$ or $s$.

**Theorem 4 (slack for the IOP).** For the IOP, these sets and this extractor satisfy RBR and ROB, with $`m=\min(N,\ v+\max_l\mathit{Hv}_l)+2h`$. At $s=0$ the densities of $B^1$ are those of the IOP's Theorem 1.

*Proof.* The densities were bounded above, using the IOP's Lemmas 1 to 5 and the root counts of its Theorem 1. For $m$, a strong position is either heavy or, in each class and level, one of $t_l$ opened positions or the single call of a chain, which $v$ counts.

For RBR, work backward. Acceptance makes $`f_{J+1}`$ live at the end, and so also after its opening round. When a candidate is live after an opening round, with that challenge and $\zeta$ outside $B^1$, it satisfies the old claim and has an agreement set $S$ of size at least $`b_{K_l}`$. At row fold $i$, a live tuple with agreement at least $b_i$ comes from a live one whose agreement set is a subset, smaller by at most $s$. So we reach a live tuple with $\mathrm{ag}(\cdot,u_l)\ge a+s$ that misses at most $K_ls$ places of $S$. Since $|S|\ge a+(K_l+1)s>D_l+2K_ls$, the extractor finds it. Read as $f_l$, it is a live candidate of the previous opening round. At level 0, liveness leads back to a valid witness.

For ROB, a light change keeps the messages, challenges and opened symbols, and so keeps liveness. If its tree is neither active nor opened by $z$, nothing else is read there, and $B^1\subseteq B^0$. If $z$ opens its tree, the change lies within one stratum. The agreement set outside that stratum is unchanged, so a far candidate still has fewer than $b$ places there.

In the active tree, at most $s$ symbols change, in the committed word and in every $w_i$. Each agreement moves by at most $s$, so a candidate for $\chi=1$ remains one for $\chi=0$. It remains to check the parents at a row fold. Suppose that in the changed words, a live $c'$ that folds to $c$ has agreement at least that of $c$. Their agreement sets are then equal. So in the original words the sets differ only in the changed places, at most $s$ of them, which contradicts $B^1$. ∎

The price of slack is that openings are analyzed at the threshold $a+(K_l+1)s$ instead of $a$. A level has fewer than $2n_l/s$ heavy positions, so a small $s$ is enough. For the P1 and PD shapes of Section 8, [we compute](../../code/quantum-proofs/one-layer-fold-quantum/rounds.py) that bringing $`\mathit{Hv}_l`$ down to $2^{14}$ costs 0.15 to 1.13 bits of $\varepsilon$.

## 5. The compiled fold

Verifying a proof requires two evaluations of the circuit matrices $\mathbf M$. A merge proof takes these as hints, and so is left with *claims* $(w_j,y_j)$, each true if $\langle\mathbf M,w_j\rangle=y_j$. A child that is itself a merge brings a third claim, its *accumulator* $(r,y)$, which says that the multilinear extension has $\tilde{\mathbf M}(r)=y$.

The fold reduces at most $N_c$ claims to a new accumulator. A challenge $\nu_0$ combines them into the running claim $c=\sum_j\nu_0^jy_j$, and a sumcheck with challenges $r_b$ updates $c$. The prover ends with $`y^*`$ such that $`y^*W_t=c`$, where $W_t=\sum_j\nu_0^j\tilde w_j(r)$, and the output is $`(r,y^*)`$.

The challenge $\nu_0$ is lucky if some claim is false but the combination is true, which happens for at most $N_c-1$ values. A challenge $r_b$ is lucky if it turns a false running claim into a true one, which happens for at most two. Without luck, a false input leaves $c\ne\tilde{\mathbf M}(r)W_t$, and the output is false. So the round error is $e_f=\max(N_c-1,2)/q$. Sixteen children bring at most 48 claims, or 64 with one more hint each, and our figures use $63/q$.

[The tower theorem](../recursion/tower-theorem.md) compiles the fold in two ways. In *layout C*, the fold's hash chain absorbs everything that defines the claims. The registry design uses the shorter *layout S*, which absorbs only each child's last transcript digest, circuit, level and hints. The claims are then bound indirectly. Their points are challenges in the child's transcript, and the child's accumulator is hashed into its statement $X$ by a chain called $\mathsf{agg}$.

**Game FOLD.** The matrices, the table and $\mathsf{reg}$ are fixed. The attacker sends *opened folds*: a fold's table version and circuit, which fix its tweaks and its number of children, its messages and, for each child, its circuit, level, root, accumulator, hints and transcript. The challenger runs the fold verifier, which looks the children up in the table and recomputes their statements, their claims and the fold. The attacker wins if this ever returns a true accumulator from a false input claim. Budgets are as in Game KS.

The oracle covers the fold's tweaks, and in layout S also the transcript and $\mathsf{agg}$ chains. Every challenge used is a prefix of a digest, so a cell is now just a digest, and $p$ is the largest density of one. In each chain, a key names the previous call. In layout S, the call that absorbs a child also names the end of its transcript, at a position determined by the same input, and a merge's statement $X$ names the end of $\mathsf{agg}$.

A position may now have many parents. But the slots of one input name distinct positions of lower rank, where $\mathsf{agg}$ ranks below transcripts, transcripts below folds, and calls within a chain go in order (the tower theorem's Rule T′). The walk from a fold call $z$ lists pairs of a position and a value in a fixed order, skipping repeats. It lists at most $`L_w<2^{14}`$ of these *names*, and at most $`m^*`$ at one position. In layout S, $`m^*\le16`$ is the number of children, and in layout C it is 1. The event $g_z$ now says that every name has exactly one match, the chains begin with the verifier's keys and words, and $\mathsf{Db}(z)$ is lucky.

The fold verifier reads everything, so a walk with a gap never counts. This is why its digest term depends on $`m^*`$ and hardly at all on the number of positions.

**Theorem 5 (the fold).** Let $P$ be the probability of winning FOLD, and put $\varepsilon=e_f$. Then Theorem 1 holds, and Theorem 2 holds with $`m^*p`$ for $p$ in its last root. At depth $D$,

```math
P\le\mathrm{cl}+\Big(\mathrm{own}(e_f)+\big(1+\sqrt{L_wm^*Tp}\big)\,\mathrm{lk}(3m^*)\Big)^2+2\ell p,
```

whose digest terms, without honest queries, come to about $78DT^2p$ at $`m^*=16`$. The substitutions of Theorem 3′ apply, with $`m^*p`$ for $p$ in the first root of $\mathrm{lk}$.

*Proof.* Fact 0 carries over: outside $\mathrm{CL}$ the walk is the verifier's own run, which fixes all the claims. So does the proof of Theorem 1, since by Rule T′ an old entry still forbids at most one digest.

For Theorems 2 and 3′, fix all cells but $x$. Names at the position of $x$ come from inputs of higher rank, which are resolved by entries of higher rank, and $g_z$ needs every name to resolve. So either $g_z=0$ or these names are fixed. There are at most $`m^*`$, so $g_z$ is constant in cell $x$ outside a set of density $`m^*p`$, which takes the place of $p$ in those proofs, in the term $4p^2$ too.

For bounded depth, split a round, separately for each $z$, into a link step on all the other cells and then an own step. Take a block of the link step, with $k$ queried cells and $\mathsf{Db}(z)$ fixed, and put $G=g_z$. Passing to the adjoint, we bound $`(1-G)\hat U^*\psi`$ for a unit vector $\psi$ in $G$.

For a sequence $\rho$ of entries, let $`W_\rho`$ say that the first $|\rho|$ names resolve uniquely to them. Then $\rho$ fixes the next name. Let $`k_\rho`$ queried cells lie at that name's position, and let $`A_\rho`$ be the off-pattern part there, bounded by Lemma C(3), or by C(4) if an unqueried entry matches. We have $`\psi=\sum_\pi W_\pi\psi`$ over complete walks $\pi$, and whatever stays in $`W_\pi`$ stays in $G$. Sorting the rest by the longest prefix that is kept,

```math
(1-G)\hat U^*\psi=(1-G)\sum_\rho W_\rho A_\rho W_\rho\psi.
```

The parts in which the next name ends unresolved are orthogonal for different $\rho$, since the walk stops there. Their total squared norm is at most

```math
3\kappa\sum_\rho k_\rho\|W_\rho\psi\|^2=3\kappa\sum_\pi\|W_\pi\psi\|^2\sum_{\rho<\pi}k_\rho\le3\kappa m^*k.
```

The parts in which another cell takes over the name have norm at most $`3k_\rho p\,\|W_\rho\psi\|`$, and are orthogonal for prefixes of equal length. They total at most $`3\sqrt{L_w}\,m^*kp`$. Finally, sum over the at most $`C_{s-1}`$ cells $z\in\mathsf{Db}$ as in Theorem 3. ∎

This last argument is the toolkit's bound (F\*), without its condition that the input be free of collisions.

## 6. A salted window

So far $D$ has been the lifetime of the system, since a forger can begin its search today for a proof that it will use in a century. Suppose instead that each proof must absorb a random salt, and be accepted within $D$ rounds of the draw. The search for a lucky challenge then has to fit in that window. The registry design has no such salts. We describe a variant, following Sections A.2 and F of [the general depth-bounded analysis](depth-bounded-quantum-soundness.md).

Add a chain of positions $c_1,\dots,c_u$ with their own tweaks, shared by all components. An input at $c_i$ has a $\lambda$-bit *field*, and for $i>1$ a slot for $`c_{i-1}`$. One more transcript call, before the first challenge, holds an index $`b^*\le u`$ and a slot for $`c_{b^*}`$. The challenger draws $n_s$ uniform $\lambda$-bit salts over a lifetime of $L$ rounds, on one clock for all parties. It accepts at most $Q$ records, each only if one of its fields is a salt drawn at most $D$ rounds earlier. A record's pairs include those at $`c_1,\dots,c_{b^*}`$, which the challenger computes once, so $\ell$ grows by at most $Q(u+1)$.

Give $c_i$ class $i$ and make it strong, moving the other classes up by $u$. A position can now have several parents, but Sections 1 to 4 use only two consequences of having one. An input names a position at most once, and never its own; and a walk names one value at each position, from a higher class. Both still hold, with the $c_i$ above $`b^*`$ left unnamed. So $N$, $h$ and $m$ grow by $u'$, $u'$ and $3u'$, where $u'=u+1$, and Theorems 1 to 4 hold whatever the fields contain.

**Theorem 6 (salted window).** Assume ROB, with $N$, $h$ and $m$ those of the unsalted shape. Put

```math
\mathrm{ow}(\varepsilon)=\sqrt{e_2}\,\big(2\sqrt{DT_A}+\sqrt{2T_C}\big),\qquad\mathrm{lw}(c)=\sqrt{2\kappa cDT^2},\qquad\mathrm{dr}=\sqrt{n_suT2^{-\lambda}},
```

```math
\begin{aligned}\sqrt{\mu_w}={}&\mathrm{ow}(\varepsilon)+\mathrm{lw}(m+3u')+\mathrm{dr}\\&+2D\sqrt{\kappa h_tNT}\,\big(\mathrm{ow}(\varepsilon_0)+\mathrm{lw}(3N+3u')+\mathrm{dr}\big)+\kappa NT\sqrt{DT},\end{aligned}
```

where the second line is absent if there are no light positions. Then

```math
P\le\min\big(6LT^2p,\ \mathrm{col}(T)\big)+\Big(\sqrt{\mu_w+2\ell p}+\sqrt{\kappa QT\min\big((N+2h+3u')L,\ T\big)}\Big)^2.
```

The term in $\varepsilon$ is about $8DT\varepsilon$. The extractor still measures only once, at the end.

*Proof.* Let slab $i$ be the rounds $iD+1$ to $(i+1)D$. Assign each record to the slab of its earliest unexpired salt, so that it is logged by time $\tau_i=(i+2)D$. Let $g^i_z$ be $g_z$ with the further condition that some assigned field is a salt drawn so far in slab $i$, and treat $g^0_z$ likewise. These events are false when the slab starts. They are still sets of patterns, and ROB still holds, since a light change keeps the transcript and the fields.

Run the recursion of Theorem 3 in $\ell_2$ over pairs $(i,z)$, each on the $2D$ rounds up to $\tau_i$. Rounds are not split by party, but an own error is split according to whether the challenger queries $z$. Each window has $2D$ rounds and each query lies in two windows, which accounts for the factors in $\mathrm{ow}$ and $\mathrm{lw}$.

A draw enlarges $g^i_z$. The new error lies outside the old event and the earlier errors inside it, so squares add. The salt is independent of the attacker and the oracle, and each of at most $T$ walks holds at most $u$ fields. So a draw adds at most $uT2^{-\lambda}$, which gives $\mathrm{dr}$.

Let $F_i$ say that some accepted record of slab $i$ has a clean walk from $`x^*`$, but $`E(\mathrm{rd}(x^*),y^*)`$ is undefined or invalid. At time $\tau_i$, Fact 0 and K4e give $`\Pr[F_i]\le\sum_z\|g^i_z\psi\|^2+2\ell_ip`$, where $\ell_i$ counts the slab's pairs.

Later queries could still spoil the extraction. If the slab has $q_i$ records, $F_i$ is a union of $q_i$ events like $G$ in Theorem 3, with every position strong. A step on class $j$ therefore has $`\|F_i\hat U(1-F_i)\|^2\le q_i\kappa(N_j+2)K_j`$. Sum over the classes and the $L$ rounds, using $\sum_iq_i\le Q$ on each history. Alternatively take single queries, at which each of the $q_i$ events has squared error at most $3p+4p^2\le\kappa$ as in Theorem 2, and group by counter value. These give the two sides of the last minimum. At the end, failure implies $\mathrm{CL}$ or some $F_i$. ∎

**Salts from block headers.** There are two ways to build the chain. In (i), validators keep a running hash of one field from each header, at one call per block. Then $u=2^{25.3}$ covers a century, and we must assume that some field at height at most $`b^*`$ was drawn honestly within $D$ rounds of acceptance. In (ii), they hash only the last $u=2^{10}$ fields, at $u$ calls per block, and assume this of one of those.

Take $D=2^{46}$, about 20 hours of nanoseconds, with $L=2^{62}$, $Q=2^{48}$, $n_s=2^{32}$ and $\lambda=256$. Then [P1 rises](../../code/quantum-proofs/one-layer-fold-quantum/bits.py) from 69.0 to 82.9 bits. PD rises from 128.0 to 130.2 with (i), or 135.4 with (ii). Alternatively, PD keeps 128 bits at $(n,\varepsilon)=(336,2^{-177.7})$ with (i), or $(328,2^{-177.2})$ with (ii), where $\varepsilon_0=2^{-157}$ suffices. Its *final proof*, the last one, which cannot be merged again, then [shrinks](../../code/quantum-proofs/one-layer-fold-quantum/rounds.py) from 143 kB to 136 or 133 kB.

The gain applies only to a proof that is verified outside any circuit, within the window, by someone with a clock. It does nothing for inner layers, or for a validator that checks old blocks. It also needs a source of salts that queries cannot buy, and heuristically proof of work is not one. Suppose that honest miners make $w$ calls per round to the puzzle's hash, which lies outside $H$. An attacker that spends half of its work on mining keeps their blocks out for $T/2w$ rounds, and searches with the other half. While $T/2w\le L$, the term in $\varepsilon$ is then $2T^2\varepsilon/w$. At an assumed $w=2^{20}$, that leaves about 75 bits at P1, and no gain at PD. This charges the attacker for mining classically, and Grover search on the puzzle would leave less. Under (ii), the attacker can even fix the fields first, search at depth $L$, and then mine those blocks.

## 7. Sketches of attacks on our construction

To see how much room the theorems leave, we sketch generic attacks on our own format, with an ideal hash. A collision takes $1.25\cdot2^{n/2}$ classical queries. The algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) takes $2.55\cdot2^{n/3}$ with quantum RAM, and at depth $D$ we count $3.2\sqrt{2^n/D}$. Grover's search in a set of density $e$ takes $\frac\pi2e^{-1/2}$ queries, or $2.4/(De)$ at depth $D$.

**J′ (collisions in strata).** Opened symbols are not absorbed into the transcript, so a root that can be opened in two ways gives the forger a free bit after all the challenges. In one stratum, combine random full subtrees into inputs for the top node, at one query each. A collision gives two subtrees that differ at every leaf. Do this in $b$ strata, and commit to these roots. At P1 there are about 70 strata in a *wallet proof*, which a wallet makes for its payment, and 181 in a *large merge*, which verifies many children.

After the challenges, choose one of two symbols in each such stratum. Each choice moves the verifier's running claim by a known amount, which later rounds multiply by nonzero challenges. The last check is thus an affine equation over $\mathbb F_2$ in $b$ bits. Vary the last message until it has a solution, a search of density $2^b/q$.

The collisions can be found in parallel, before any salt is drawn, and they serve every statement and circuit of the component. For P1's large merge, $2^{135.8}$ classical or $2^{94.2}$ quantum queries, spent once, bring each forgery down to $2^{11}$ queries plus grinding.

**J (chained collisions).** The same works with $b$ collisions in successive transcript calls that absorb $`f_{J+1}`$ or unpadded messages, as in [Joux](https://doi.org/10.1007/978-3-540-28628-8_19)'s multicollisions (CRYPTO 2004). They can make up $b$ in a shape with few strata. They must be found one after another, so at bounded depth their cost grows as $b^{3/2}$.

**S (the challenges of step 7).** In step 7 of the IOP, the prover sends 64 values $`\mathbf s'_i`$, which are checked with two challenges $(\sigma,\sigma')$. Commit to an invalid witness, reach this step with error $d$, and send $`\mathbf s'_{63}`$ wrong by $\delta$. With the IOP's known coefficients $v_1$, $`\mathbf e_{63}`$ and $`\beta_{63}`$, the error after the challenges is

```math
d+v_1\,\mathbf e_{63}\,\delta+\beta_{63}\Big[\tau(\sigma\delta)+\tau\big((\sigma'\delta)^{2^{32}}\big)\Big],\qquad\tau(x)=\sum_{j<32}x^{2^j}.
```

Since 32 divides $\log_2q$, the kernel of $\tau$ is the trace-zero part of $\mathrm{GF}(2^{32})$, of dimension 31. Choose $\delta$ so that the first two terms sum to an element of $`\beta_{63}\operatorname{Im}\tau`$. That is 31 linear conditions, and a few transcript prefixes supply enough solutions. The error then vanishes with probability $2^{31}/q$, at two queries a try. This is the IOP's bound for the round at list size 1.

**J + S.** Put $b\le60$ chained collisions in the transcript calls of steps 1, 2 and 5. Then $d$ can be moved afterward within an affine space $d_0+V$ of dimension $b$. Choose the errors in $\mathbf s'$ so that the challenges contribute an additive polynomial $`\Lambda(\sigma)=\sum_{j<32}\Delta_j\sigma^{2^j}`$. Under the trace form its image is $`(\ker\Lambda^*)^\perp`$, and $`(\Lambda^*)^{2^{31}}`$ can be any additive polynomial of degree $2^{31}$. So we can give $`\Lambda^*`$ a kernel of dimension 31 inside $V^\perp$, and the image of $\Lambda$ contains $V$. Varying the scale of the errors is now a search of density $2^{31+b}/q$. A try absorbs the 64 values again, which takes 24 queries at P1, 25 at P2 and 19 at PD. They form a chain, so they take as many rounds, and at bounded depth this factor is squared.

**R (repeated children in the fold).** In layout S, claims are bound through the child's transcript and statement. Those tweaks are shared and children may repeat, so one collision serves all $k$ copies of a child. Chain $b$ collisions. There is room for 18 in the $\mathsf{agg}$ calls that absorb $r$. There is room for 9 in any child's transcript, where the next call merges two values of a challenge that only the second claim reads. This puts $2^b$ claims under one digest, and neither the fold's chain nor $c$ depends on the choice.

Before the last sumcheck round, tabulate the $2^{kb}\le T$ possible contributions $\omega$ of the copies to the weight. The last variable multiplies them all by one factor $f$, so $W_t=W_0+f\omega$. Vary the last message until $\tilde{\mathbf M}(r)(W_0+f\omega)=c$ for some $\omega$ in the table, a search of density $2^{kb}/q$. Then send the true $`y^*=\tilde{\mathbf M}(r)`$. Against layout C this works with $k=1$, and collisions in the fold's own chain. The attack wins FOLD, which is a weaker goal than forging a merge proof, and whether it extends to a forgery is open. Theorem 0 of [the tower theorem](../recursion/tower-theorem.md) already charges for its first collision.

Here are [the costs](../../code/quantum-proofs/one-layer-fold-quantum/bits.py) at the best $b\ge1$, as $\log_2$ of classical / quantum queries. PD's quantum figures are at depth $2^{62}$.

| | P1 | P2 | PD |
|-|-|-|-|
| J′ | 134.3 / 91.0 | 203.3 / 137.9 | 174.8 / 144.7 |
| S | 162.0 / 82.2 | 290.0 / 146.2 | 226.0 / 165.3 |
| J + S | 133.6 / 87.1 | 233.6 / 137.2 | 174.3 / 146.5 |
| R, transcripts of 16 wallet proofs | 130.6 / 87.7 | 199.3 / 134.1 | 170.9 / 141.7 |
| R, $\mathsf{agg}$ chains of 8 merge proofs | 131.5 / 88.4 | 200.3 / 135.0 | 171.9 / 143.2 |
| R, layout C | 134.3 / 91.0 | 203.3 / 137.9 | 174.8 / 147.5 |
| *Theorem 5's bound for the fold* | 128.5 / 85.3 | 196.5 / 130.7 | 168.5 / 133.8 |

Without a depth limit, the digest terms are nearly tight. J′ is about 6 or 7 bits above that of Theorem 1, and R on layout S is within 2 to 5 bits of Theorem 5. At PD's depth the gap for the fold is 8 bits. For proofs it is 15, since the digest terms of Theorem 3 alone give 129.4. For 128 quantum bits, these attacks rule out digests below 363 bits at P2 and below 302 at PD. Every quantum attack here but S takes quantum RAM, since each collision is found by searching a table. It has about $2^{130}$ entries at P2's 392 bits. At PD's 336 bits and depth it has about $2^{138}$, or $\sqrt b$ times as many in a chain of $b$ collisions, which share the depth.

The gap in the round error is wider still. In this model we can place P1's quantum security only between 65.5 and 82.2 bits, because no attack is known to attain the error of the opening rounds at the Johnson radius.

## 8. Numbers

**Shapes at P1.** Here are nine of the 26 shapes of [the registry design's prototype](../../code/shared/blake3-proof/stamp/src/lib.rs), including the largest. Over all 26, the round error is at most $2^{-132.04}$. A circuit has room for at most $2^{\mathrm{nb}}$ hash calls, $`f_{J+1}`$ has $`n_{\mathrm{fin}}`$ coefficients, and each code level is listed as $(k_l,d_l,t_l,g_l)$. Wallet proofs are named by the hash calls that they prove. They commit to 50 rows and the others to 52. A *pair* merges two wallet proofs, or *wraps* one merge by verifying it in a smaller proof. A final proof wraps a pair, and its trees have binary nodes, which take more calls and fewer bytes. A *deep* one saves more bytes with longer codes. At P1 its smaller $`n_{\mathrm{fin}}`$ leaves room for 1,247 calls, too few to verify a pair, so a deep wrap comes between the two.

| Proof | $\mathrm{nb}$, $`n_{\mathrm{fin}}`$ | Code levels | Verifier's calls | kB | $h$ | $\log_2N$ | $-\log_2\varepsilon$ |
|-|-|-|-:|-:|-:|-:|-:|
| wallet, 1,983 | 11, 512 | (6,13,42,19) (4,13,26,19) | 1,453 | 84.0 | 348 | 22.1 | 132.13 |
| wallet, 2,303 | 12, 592 | (6,13,43,20) (4,13,27,17) | 1,518 | 87.9 | 380 | 22.1 | 132.16 |
| wallet, 2,943 | 12, 376 | (6,14,39,21) (5,13,25,19) | 1,524 | 87.8 | 298 | 22.9 | 132.65 |
| wallet, 4,031 | 12, 256 | (6,15,36,21) (3,15,26,19) (3,15,20,19) | 1,511 | 88.3 | 254 | 23.9 | 132.05 |
| pair | 12, 404 | (6,13,46,21) (5,13,25,20) | 1,517 | 90.3 | 299 | 22.3 | 132.36 |
| large merge | 15, 392 | (6,12,107,19) (4,12,46,20) (4,12,28,18) | 2,899 | 175.5 | 332 | 22.2 | 132.74 |
| final | 11, 416 | (6,14,35,20) (4,13,25,21) | 1,473 | 66.0 | 301 | 22.4 | 132.49 |
| deep wrap | 11, 416 | (6,16,28,19) (4,15,21,20) | 1,105 | 65.8 | 295 | 24.0 | 132.28 |
| deep final | 11, 312 | (6,17,23,27) (4,17,17,24) | 1,168 | 51.1 | 259 | 25.1 | 132.81 |

The round errors are [computed](../../code/quantum-proofs/one-layer-fold-quantum/rounds.py) without slack. Calls, mean bytes and positions are [counted](../../code/quantum-proofs/one-layer-fold-quantum/shapes.py) from the shape, leaving out the accumulator. The count gives the verifier's calls exactly on [nine shapes of the IOP's prover](../../code/short-proofs/blake3-leaf-proof/counts.out) and on eleven of [the prototype's wallet proofs](../../code/systems/registry-specification/leaf_bench.out), and the size of the latter to within a kilobyte. It also agrees with [the calls listed](../../code/recursion/tower-theorem/registry.out) for the prototype's table of circuits.

**Shapes at P2 and PD.** The wider proofs hash with BLAKE2b, in the formats of Section 9, and we count their calls and bytes in the same way. On [three runs](../../code/quantum-proofs/one-layer-fold-quantum/wide_runs.out) of the BLAKE2b-384 prover in the IOP's Section 6.1, the count for that prover's layout gives the verifier's calls, multiplications and auxiliary words exactly. The shapes of P2 and PD are in [the script](../../code/quantum-proofs/one-layer-fold-quantum/shapes.py). The IOP's Theorem 1 covers these formats (its Section 3.5), and Theorem 4 depends on the format only through that theorem and its lemmas, so the same formulas give the round errors and the slack. Wide PD is the registry design's choice for a whole tower at bounded depth, $(n,\varepsilon)=(360,2^{-197})$. Its shapes are those of PD with one or two more strata in each code level. The design fixes no signature at these widths, so we size two wallet circuits.

| Proof, in kB | P2 | PD | Wide PD |
|-|-:|-:|-:|
| wallet, $\mathrm{nb}=12$ | 358 | 227 | 238 |
| wallet, $\mathrm{nb}=13$ | 402 | 235 | 248 |
| pair | 336 | 217 | 230 |
| merge of 8 | 564 | 317 | 335 |
| merge of 16 wallet proofs | 564 | 351 | 369 |
| final | 224 | 143 | 152 |
| deep final | 195 | 125 | 134 |

So PD takes 56% to 64% of P2's bytes, and wide PD takes 59% to 68%. We [estimate](../../code/quantum-proofs/one-layer-fold-quantum/rounds.py) that the merge of 8 has room to verify children of any of these shapes, and the merge of 16 to verify wallet proofs. A pair has room for two wallet proofs or one merge, and either final proof for one pair. The exception is P2's larger wallet proof, which can be merged only by the merge of 8. The estimate counts hash calls, multiplications and auxiliary words, and carries the last two over from the verifier with 48-byte digests and P2's field.

**Bits.** [We evaluate](../../code/quantum-proofs/one-layer-fold-quantum/bits.py) Theorem 1 at unlimited depth, Theorem 3 at limited depth, and Theorem 5 for the fold. We take $N\le2^{25.2}$ at P1 and the limits of Section 9 at PD, and only one row uses slack. Figures are rounded down with tolerance 0.005, and those in parentheses are where the bound reaches 1/2.

| Profile and depth | One layer | The fold | 15 layers and the fold, added | One layer, constant 6 |
|-|-|-|-|-|
| P1, any | 65.5 (65.0) | 85.3 | 63.5 (63.0) | 64.7 |
| P1, $2^{62}$ | 69.0 (68.0) | 93.8 | 65.0 (64.0) | 67.4 |
| P1, $2^{40}$ | 90.8 (89.8) | 104.8 | 87.0 (86.0) | 89.3 |
| P2, any | 130.5 (130.1) | 130.7 | 129.0 (128.6) | 129.9 |
| PD, $2^{62}$, with slack | 128.0 (127.2) | 133.8 | 124.8 (124.0) | 126.9 |
| PD, $2^{62}$ | 122.0 (121.5) | 133.8 | 120.0 (119.4) | 121.5 |
| Wide PD, $2^{62}$ | 132.7 (131.9) | 145.8 | 129.6 (128.7) | 131.6 |

Slack is worth six bits at PD. At P1 with unlimited depth, the round error dominates. Collisions alone would allow 85.3 (85.0) bits, or 84.0 (83.7) over all 16 terms.

The added column is arithmetic rather than a theorem. [The quantum tower theorem](tower-quantum-theorem.md) justifies such sums, without slack, if a compressed oracle's query is priced as one hash call. It assumes correct circuits, and the random-oracle heuristic at each layer, in a form that preserves the attacker's depth and its quantum and classical budgets.

The table counts no honest queries. At P1 with $T_C=2^{71}$, $D_C=2^{40}$ and $T_A=0$, Theorems 3 and 3′ give $2^{-47.2}$ without slack. The term $2\ell p$ is only $2^{-203}$ at $\ell=2^{52}$.

**Constants.** Lemmas A to C treat the compression function as a random function, whereas BLAKE builds it from a block cipher. Their passage to an ideal cipher is the conjecture in the toolkit's K9, which adds terms in the density of the inputs that the format uses. In amplitude these terms are linear in $T$, at every depth. At P1 the format fixes 198 bits of the cipher's input, and the terms [total](../../code/quantum-proofs/one-layer-fold-quantum/bits.py) less than $2^{-30}$ at $2^{65.5}$ queries. At P2 and PD it fixes 710 bits (Section 9), and they are below $2^{-220}$ at $2^{130.5}$. So under the conjecture Theorem 1 keeps its 65.5 bits at P1 and 130.5 at P2, while the per-cell recursions take the constant 6. The table's last column puts 6 for both of Lemma A's constants, 2 and 3, throughout. For one layer, P1 and P2 then keep their targets, and PD does not. At P1 the added terms reach 1 near $2^{96}$ queries. They leave the last column as it is, but with them and the constant 6 the fold falls from 93.8 bits to 93.1 at depth $2^{62}$, and from 104.8 to 96.0 at depth $2^{40}$.

## 9. Layout conditions and parameter sets

**Every profile.** The tweaks, first key, public words and fold must be those of Section 1 of [the tower theorem](../recursion/tower-theorem.md), apart from the widths and public words given below for P2 and PD, and a component must never be reused for another shape. At P1 the registry design's prototype [has this layout](../../code/systems/registry-specification/payment/tests/tower.rs). The theorems do not cover the IOP's stand-alone layout (its Section 3.2), which has an 8-bit shape identifier and a first key for each circuit.

**P2 and PD.** A call is one BLAKE2b compression, and takes 16 words in the block and four in the fields for salt and personalization. The tweak takes 58 bits of the counter, and the other 710 bits of the cipher's input are constants. A slot has six words. The first call of a leaf absorbs 20 words, and any other call of a chain has a slot for its key and absorbs 14. No digest may straddle two calls, a root call takes two roots of strata, and unused bits of a slot are zero.

A block of the trace has 1,024 words, of which a call uses 616. The public 64-bit words are 1, six words of $X$, and $`\mathsf{id}+2^8\,\mathsf{level}`$, and the first call of a transcript absorbs them in place of the block in Section 1. The five fields of an accumulator's point have 20, 16, 10, 5 and 8 coordinates. A hiding shape has a masking zone of 512 positions, $t_0\le128$ and $k_l\le8$, where P1 has 256, 64 and 6, and its salts are at least 256 bits longer than a digest. A merge of 8 has $\mathrm{nb}=16$ at P2 and 15 at PD, and a merge of 16 has $\mathrm{nb}=16$. Wallet, merge and final proofs commit to 156, 82 and 80 rows at P2, and to 78, 81 and 40 at PD. The end of this section adjusts the slots and the counts of words to P2's longer digests.

**PD.** Digests have 42 bytes, and the field is $\mathrm{GF}(2^{256})$. With the thresholds of Theorem 4, each shape must satisfy

```math
\varepsilon\le2^{-192.3},\qquad\varepsilon_0\le2^{-160},\qquad m\le2^{14.4},\qquad N\le2^{29},\qquad h_t\le128.
```

There is no margin, and $\varepsilon=2^{-192}$ gives 127.8 bits. For 2% to 4.5% more bytes, 43-byte digests with $\varepsilon=2^{-193.2}$ give 129.9 bits, or 128.4 with the constant 6. Wide PD uses no slack, and needs only its round error and $N\le2^{29}$. The shapes sized in Section 8 [meet these limits](../../code/quantum-proofs/one-layer-fold-quantum/rounds.out), and the largest for wide PD has $2^{28.97}$ positions.

**P2.** A 49-byte digest is one byte too long for six words. So a node's input has three six-word fields and one word for the three last bytes, each call of a chain absorbs 13 words, and a call uses 618 words of its block. This meets Rule T, which needs only that a slot lie within one call. We give the fold and $\mathsf{agg}$ 49 bytes too, with the last byte of $X$ in bits 16 to 23 of the word that holds $\mathsf{id}$. With the registry design's 48 bytes for $\mathsf{agg}$, the fold has 128.0 bits, and the sum with 15 layers 127.9.

## 10. Limits

The theorems extract a witness for one layer's circuit. Whether that circuit expresses the intended relation is a separate question. To apply them to keyed BLAKE3 or BLAKE2b, we must assume that its calls [act as a random oracle](../systems/hash-modes.md). The circuit table is fixed before the oracle, and a table chosen afterward would need one more slot and class (remark N5 of [the tower theorem](../recursion/tower-theorem.md)).

The extractor runs only at the end, and it reads the honest provers' queries. Extraction beside simulated or hidden honest proofs is the subject of Section 3 of [the page on closing atomic runs](closing-atomic-runs.md).

## Related work

After Chiesa, Manohar and Spooner, sequential bounds for compiled proofs were developed by [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and by [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) extend the compressed oracle to parallel queries, and [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) to a mixture of classical and quantum ones. For $T_C$ classical and $T_A$ quantum queries, the latter recover the bound of [Rosmanis](https://arxiv.org/abs/2202.11443) on the search for a fixed value, of order $(T_C+T_A^2)p$. The term in $\varepsilon$ of Theorem 2 has this form. For a plain collision they get order $(T_C^2+T_CT_A^2+T_A^3)p$, where the digest terms of Theorem 2 are of order $T^3p$.

In these notes, [the general depth-bounded analysis](depth-bounded-quantum-soundness.md) treats depth and salts for any oracle proof, with the constant 6. [The quantum analysis of the whole ledger](quantum-layer-ledger-bounds.md) builds on forms of our results, and [checks the norm bounds](../../code/quantum-proofs/quantum-layer-ledger-bounds/cell_norms.py) numerically on small cases.
