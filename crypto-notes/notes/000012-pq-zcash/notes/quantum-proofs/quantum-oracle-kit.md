# Lemmas for random oracles under parallel quantum queries

Proofs in the random-oracle model keep making two moves. One says that the attacker never queries some secret input, so the answer there might as well be fresh. The other reads the attacker's list of queries and finds nothing lucky in it, such as a collision. A quantum attacker can put every input into one query, and leaves no list. Both moves have well-known quantum versions. Here we work them out, with explicit constants, for the games that a ledger brings: there are many secrets, some of them opened later, the honest parties hash too, and the attacker has many machines but limited time.

One calculation lies behind most of the bounds. Suppose that a query is lucky with probability $e$, so that $T$ classical queries succeed with probability at most $Te$. A quantum attacker accumulates *amplitude*, the square root of probability. So $T$ queries in a row reach amplitude of order $T\sqrt e$, and probability of order $T^2e$, which is Grover's speedup. But queries made side by side still add in probability. If the $T$ queries come in $D$ equal rounds, each round gains amplitude of order $\sqrt{Te/D}$, and all of them together reach probability of order $DTe$. In a search, the quantum attacker gains a factor of about its *depth* $D$.

Here are the simplest cases of the lemmas. The two middle rows leave out the probability that two of the keys or inputs coincide.

| The attacker's task | Classical bound | Quantum bound | Lemma |
|---|---|---|---|
| Find an output in a set of density $e$ | $(T+1)e$ | $(2\sqrt{DT}+1)^2e$ | K2 |
| Tell $H(k,\cdot)$ from a fresh function, for $U$ secret keys of $\kappa$ bits | $TU2^{-\kappa}$ | $2\sqrt{DTU2^{-\kappa}}$ | K3a |
| Notice that $H$ was resampled at $N$ random $\kappa$-bit inputs | $TN2^{-\kappa}$ | $2\sqrt{TN2^{-\kappa}}$ | K3b |
| Get a collision on $n$ bits into the oracle's record of queries | $`T^2\,2^{-n-1}`$ | $`12DT^2\,2^{-n}`$ | K4d |

Two of the lemmas do most of the work. K3 is a single statement for the first move, which covers pseudorandom functions, trees of derived keys, commitments that are opened adaptively, and reprogramming. K4 makes the second move for parallel queries, including for events that follow a Merkle tree down from its root, as an extractor does. Both are easy to misapply, and K7 and K8 give their conditions of use.

## 0. The model

**The oracle.** $H$ is a random function on a finite set $X$ of *points*. Its values $`H(x)\in Y_x=\{0,1\}^{w(x)}`$ are uniform and independent, and the register that holds $H(x)$ is the *cell* of $x$. Several oracles count as one, on the disjoint union of their domains. An extendable-output function keeps all its output blocks for one input in one cell. A query for one block is then a query to the cell, with the other response blocks in uniform superposition.

**Runs.** In a $(T,D)$ *run*, a quantum attacker $A$, with unlimited computation between queries, plays against a classical randomized challenger $C$. Both start independent of $H$, apart from the input $z$ of K1 and the cells left out in K4. So $T$ and $D$ also count whatever $A$ queries before the game, and no other advice about $H$ is covered. We defer all measurements. So $C$ is a register that keeps its whole history, changes only by reversible classical steps, and copies $A$'s messages in the computational basis. A run has a fixed number of steps, and the history so far decides what the next one is: a unitary of $A$, which may read $C$'s messages, a round of queries, or a step of $C$. Every step appends an entry, so that the histories form a tree whose *branches* never interfere. An *antichain* is a set of nodes of this tree, none of which lies below another.

Each branch has at most $D$ rounds, and round $s$ means the $s$-th along each branch, so that its nodes form an antichain. It asks $K_s$ inputs in parallel, not counting dummy inputs, and $K_s$ may itself be in superposition. One counter, which $A$ can only read, adds up the $K_s$ and refuses any round that would take it past $T$. All other steps commute with the counter, so $\sum_s\mathbb E[K_s]$ is the mean of its final value, and is at most $T$. The challenger's *open calls*, such as those of honest provers and verifiers, count toward $T$ and $D$. Every call is open unless it is declared closed in K3. We show in K7 that open calls can be given their own budget (S4), and that $D$ may be replaced by $\min(D,T)$ (S5).

**(E) From states to events.** Norms are Euclidean or operator norms. For unit vectors $a,b$ and a projector $P$,

```math
\big\lvert\lVert Pa\rVert-\lVert Pb\rVert\big\rvert\le\lVert a-b\rVert,\qquad\big\lvert\lVert Pa\rVert^2-\lVert Pb\rVert^2\big\rvert\le\sqrt{1-\lvert\langle a,b\rangle\rvert^2}\le\lVert a-b\rVert.
```

We compare two worlds, L and R, by the distance $\Delta$ between their final states, in which classical randomness $w$ is held as $`\sum_w\sqrt{p_w}\,\lvert w\rangle`$. The probabilities of any event in the two worlds then satisfy both $\lvert P_L-P_R\rvert\le\Delta$ and $\lvert\sqrt{P_L}-\sqrt{P_R}\rvert\le\Delta$. The second form suits rare events: one that is impossible in R has probability at most $\Delta^2$ in L.

**(G) Groups of errors.** Most proofs below follow a vector $`y_t=X_ty_{t-1}+\epsilon_t`$, where $y_0=0$, the $X_t$ are contractions and the $\epsilon_t$ are errors. Split the errors into groups, and follow each group by itself. The final vector is the sum of these parts, so groups add in norm. Within a group, suppose that each new error is orthogonal to what $X_t$ makes of the earlier ones. Then squares add, and the group's part has squared norm at most $\sum\lVert\epsilon_t\rVert^2$. This is the case when the errors of the group lie at the nodes of an antichain and the $X_t$ only extend the history.

**Model M.** The lemmas hold for any random function, and many of their uses are for [the registry design](../systems/registry-specification.md), one of our hash-based ledgers. In *model M* the oracle is the compression function $F(\mathsf{cv},\mathsf{block},\mathsf{counter},\mathsf{length},\mathsf{flags})$, from which that design builds its hashes, pseudorandom functions and chains. A cell holds the whole output, and a digest is its first $n$ bits. At profile P1 below, $F$ is BLAKE3's and has 512 bits of output, and the wider profiles take a wider function of the same form. The design's hashes outside the circuit (G, H2, B2 and the header hash) are further oracles, each taken as a whole unless a proof says otherwise.

A circuit cannot call an oracle. So we use model M where no circuit evaluates these functions, as when proofs are simulated or are replaced by their witnesses (the bottom game of [the tower theorem](../recursion/tower-theorem.md)), and for the cells of [one layer of proofs](one-layer-fold-quantum.md). The step from M to BLAKE3, BLAKE2b and cSHAKE is a heuristic, stated as IM in Section 2 of [the quantum tower theorem](tower-quantum-theorem.md) and discussed with [the hash modes](../systems/hash-modes.md).

**Profiles.** A profile sets the width of digests and the *round error*, the probability that one verifier challenge lets a false claim through. To the [two profiles used throughout these notes](../../conventions.md#security-bounds) we add PD, for attackers of depth at most $2^{62}$. At one query per nanosecond, that is over a century.

| Profile | Quantum queries aimed at | Round error | Digest bits |
|---|---|---|--:|
| P1 | about $2^{64}$, before constants | $2^{-128}$ | 256 |
| P2 | about $2^{128}$, before constants | $2^{-256}$ | 384 |
| PD | $2^{128}$, in $2^{62}$ rounds | $2^{-193}$ | 352 |

PD has 256-bit keys and a 256-bit field, and its row comes from Section I of [the depth-bounded soundness analysis](depth-bounded-quantum-soundness.md), whose bound is 0.99 at these values. A design adjusts a profile to the constants of its own bounds, and each page states the values that it uses. The registry design, for example, takes round error $2^{-132}$ for P1, and Section 12 of its specification has its wider profiles. We call its sets P1, P2 and PD *as specified*. It sizes PD twice: for one layer, with round error $2^{-192.3}$ and 336-bit digests (PD as specified), and for a whole tower, as *wide PD*, with $2^{-197}$ and 360 bits.

**Bits.** With these lemmas, *bits* are $\log_2$ of the $T$ at which a bound reaches 1, for ideal oracles. Terms that do not depend on $T$ are reported separately. By default we count $2^{40}$ transactions, as many honest secrets that share a public input, and $2^{30}$ signing keys. Honest verifiers make at most $2^{52}$ calls, in at most $2^{40}$ rounds. [A script](../../code/quantum-proofs/quantum-oracle-kit/figures.py) evaluates the bounds below at these counts.

**Generic attacks.** For comparison, a search for outputs of density $e$ takes $1/e$ classical queries. After $T$ Grover iterations it succeeds with probability about $(2T+1)^2e$, and $T/D$ machines that split $1/e$ inputs among them find a single target when $DT=\pi^2/(16e)\approx0.6/e$. In these two figures $T$ and $D$ count iterations. An iteration takes two queries, so $T$ queries in a row reach about $T^2e$. A collision on $n$ bits takes about $2^{n/2}$ classical queries, or $2^{n/3}$ quantum ones by the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002). That algorithm needs a large quantum-accessible memory, as [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847) discuss. Its parallel form needs $DT^2\approx2^n$, which [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) prove optimal.

## K1. One-way to hiding with depth

Two oracles that differ only on a set $S$ look alike unless the queries put weight on $S$. This is Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), restated for our runs. It generalizes a lemma of [Unruh](https://eprint.iacr.org/2013/606).

**Lemma K1 (one-way to hiding).** Let $(H_L,H_R,S,z)$ be jointly distributed, with $H_L=H_R$ outside $S$. Run $A$ and $C$ on input $z$, with the oracle $H_L$ in world L and $H_R$ in world R. Let $\alpha_s$ be the probability that round $s$, if measured in world R, has an input in $S$. Then

```math
\Delta\le2\sqrt{D\sum_s\alpha_s},
```

and events may depend on all of $(H_L,H_R,S,z)$. Suppose also that $\Pr[x\in S\mid z,H_R]\le e(z,H_R)$ for every $x$, and let $e$ be the mean of $e(z,H_R)$. Then $\sum_s\alpha_s\le Te$, so $\Delta\le2\sqrt{DTe}$. For a classical attacker, $\lvert P_L-P_R\rvert\le Te$.

*Proof.* Fix $(H_L,H_R,S,z)$. The difference between the states of L and R obeys the recursion of (G), where $X_t$ is the step of world L and an error arises only at a round. If $O_L$ and $O_R$ are the round's two actions and $\psi$ is the state of world R before it, the error is $(O_L-O_R)\psi$. Let $P$ project onto "some input lies in $S$". The two oracles act alike outside $P$, so the error has norm at most $2\lVert P\psi\rVert$. Group the errors by $s$, and write $a_s$ for the sum of $\lVert P\psi\rVert^2$ over the nodes of round $s$. The final states are then within $2\sum_s\sqrt{a_s}$, whose square is at most $4D\sum_sa_s$ by Cauchy–Schwarz. The mean of $a_s$ over $(H_L,H_R,S,z)$ is $\alpha_s$, and the mean of the squared distance is $\Delta^2$. A projector that is controlled by $(H_L,H_R,S,z)$ is a projector on the joint state, so (E) covers such events.

World R depends only on $(z,H_R)$. Given these, its rounds ask at most $T$ inputs on average, with a distribution that is independent of $S$, and each lies in $S$ with probability at most $e(z,H_R)$. A union bound over the inputs of a round, and the mean over $(z,H_R)$, give $\sum_s\alpha_s\le Te$. For a classical attacker, run both worlds on the same randomness. They agree until an input lies in $S$, which has probability at most $Te$ in world R. ∎

If $S$ is hidden only by a computational assumption, there is no bound $e$, and a reduction has to find a point of $S$. Suppose that it can run world R, oracle included (K6). It measures a uniformly chosen round, whose inputs meet $S$ with probability $P_{\mathrm{guess}}=\sum_s\alpha_s/D$, so $\Delta\le2D\sqrt{P_{\mathrm{guess}}}$. This is the form that Ambainis, Hamburg and Unruh state. At $D=2^{62}$ it says nothing unless $`P_{\mathrm{guess}}<2^{-126}`$. A reduction that cannot recognize points of $S$ must output one input, and loses a further factor $\sqrt k$ if rounds have at most $k$ inputs.

## K2. Search for targets fixed in advance

**Lemma K2 (search).** Let $z$ be independent of $H$, and let it fix target sets $`\mathrm{Tg}_z(x)\subseteq Y_x`$ of density at most $e(z)$, whose mean is $e$. The attacker gets $z$ and outputs $g$ points. It wins if $`H(x)\in\mathrm{Tg}_z(x)`$ for one of them. It does so with probability at most $(2\sqrt{DT}+\sqrt g)^2e$, or $(T+g)e$ if it is classical.

*Proof.* Given $z$, do the following independently for each $x$. Let $H_R(x)$ be uniform outside $`\mathrm{Tg}_z(x)`$, or arbitrary if there is no such value. Put $x$ in $S$ with probability equal to the density of its target. Let $H_L(x)$ be uniform in the target if $x\in S$, and equal to $H_R(x)$ if not. Then $H_L$ is a uniform oracle, independent of $z$, and $H_L(x)$ lies in the target exactly if $x\in S$. So the attacker wins against $H_L$ exactly if it outputs a point of $S$. Given $z$, the set $S$ is independent of $H_R$, and so of the run in world R. There each output lies in $S$ with probability at most $e(z)$, and the event has probability at most $ge$. K1 applies with $e(z,H_R)=e(z)$, and (E) gives $\sqrt{P_L}\le\sqrt{ge}+2\sqrt{DTe}$. The classical form of K1 gives $P_L\le ge+Te$. ∎

Lemma 2 of Ambainis, Hamburg and Unruh gives $4(D+2)(T+1)e$ for one output, and does not need independent values. The trade between depth and queries goes back to [Zalka](https://arxiv.org/abs/quant-ph/9711070). K2 does not cover targets that depend on the oracle's answers or on what $A$ sends after a query. S6 of K7 treats those.

## K3. Closed points

Take a commitment $H(s,m)$, with a secret salt $s$, which the challenger may open later. We would like to say that until then it is a fresh random string. So let the challenger *close* the point $(s,m)$, and take its value from a second, private oracle. When it opens the commitment, it *releases* the point, and from then on everyone's queries there go to the second oracle too.

The change can show in two ways. Someone may query the point while it is closed and unreleased, or may have queried it before it was closed. The lemma charges for these two, and for nothing else. "Having queried" takes its meaning from the compressed oracle of K4, which holds $H$ as a superposition of *databases* $\mathsf{Db}$, partial tables with at most one entry per query.

In general, $C$ keeps two growing sets of points, $\mathsf{Rel}\subseteq\mathsf{Cl}$, which are functions of its history. It has three extra steps:

- $\mathrm{Close}(Z)$ adds the set $Z$ to $\mathsf{Cl}$.
- $\mathrm{Release}(Z)$, for $Z\subseteq\mathsf{Cl}$, adds $Z$ to $\mathsf{Rel}$.
- $\mathrm{Call}(a)$, for $a\in\mathsf{Cl}$, is a *closed call*, and does not count toward $T$ or $D$.

In world L, the oracle $H$ answers everything. In world R, an independent oracle $H'$ answers the closed calls, and the counted queries at points that are in $\mathsf{Rel}$ at the time. All other queries go to $H$. Both $A$ and $C$ run the same programs in the two worlds.

We measure the two kinds of query in world R. Let $\alpha_s$ be the probability that round $s$ has an input in $\mathsf{Cl}\setminus\mathsf{Rel}$. For the $r$-th Close, of a set $Z_r$, let $\beta_r$ be the probability that the database of $H$, measured just before, has an entry in $Z_r\setminus\mathsf{Cl}$. A Close is *coined*, with bound $p_r$, if $Z_r$ is a function of the history and of randomness drawn at that very step, and if $\Pr[x\in Z_r]\le p_r$ over that randomness, for every $x$ and every history. Our commitment's Close is coined if the salt is drawn on the spot.

**Lemma K3 (closed points).** The probabilities of an event in the two worlds, and their square roots, differ by at most

```math
\Delta\le2\sqrt{D\sum_s\alpha_s}+\sum_{r\text{ not coined}}\sqrt{2\beta_r}+2\sqrt{T\sum_{r\text{ coined}}p_r}.
```

If the right side is at most 1, it also bounds the distance between the final states, once world R's cells of $H$ and $H'$ are swapped on $\mathsf{Cl}$. Events may read $A$'s output, $C$'s history and the oracle. In world R, "the oracle" is the merged function that equals $H'$ on $\mathsf{Cl}$ and $H$ elsewhere. If $A$ can choose when Closes occur, $\sum p_r$ stands for a bound on that sum along every branch. For a classical attacker, $\lvert P_L-P_R\rvert\le\sum_s\alpha_s+\sum_r\beta_r$, where $\mathsf{Db}$ is the list of queries, and $\beta_r\le Tp_r$ for a coined Close.

A ledger closes a great many points, so it matters that the coined Closes share one square root. They do so because the error made so far cannot depend on randomness that has not yet been drawn. Each new error is therefore nearly orthogonal to it, and the errors add in squares.

*Proof.* Purify both oracles, so that every cell starts in the uniform superposition $\phi$. In world L the cells of $H'$ stay that way. Let $W$ be the unitary that reads $C$'s history and swaps $H(x)$ with $H'(x)$ for all $x\in\mathsf{Cl}$. It leaves $A$ and the history alone, and turns the merged function into $H$. So with $\Psi$ and $\Phi$ the states of L and R, we compare $\Psi$ with $\chi=W\Phi$. Their difference $d=\Psi-\chi$ starts at zero.

If a step acts as $V_L$ and $V_R$ in the two worlds, then $d$ becomes $V_Ld+(V_L-WV_RW)\chi$. The attacker's unitaries commute with $W$, and so do the steps of $C$ that keep $\mathsf{Cl}$, including Release. At a closed point, $W$ turns a call to $H'$ into a call to $H$, so closed calls cost nothing. In a round, $W$ sends an input in $\mathsf{Rel}$ from $H'$ to $H$, leaves an input outside $\mathsf{Cl}$ at $H$, and sends an input in $\mathsf{Cl}\setminus\mathsf{Rel}$ to $H'$. So $WV_RW$ and $V_L$ agree unless there is an input of the last kind. Whether there is one is read from the history and the inputs, which $W$ does not change, so round $s$ adds at most $2\sqrt{\alpha_s}$ to $\lVert d\rVert$.

For $\mathrm{Close}(Z)$ we may take $Z$ disjoint from $\mathsf{Cl}$. Then $W$ gains the swap $`\mathrm{sw}_Z`$ on $Z$, and $d$ becomes $`d'=d+(1-\mathrm{sw}_Z)\chi`$. World R touches $H'$ only at closed points, so $\chi$ and $d$ both still have $\phi$ in the cells $H'(Z)$. Let $Q$ be 1 minus the projector onto $\phi$ in all the cells $H(Z)$. In the basis of databases, $Q$ says that $\mathsf{Db}$ has an entry in $Z$, so $\lVert Q\chi\rVert^2=\beta_r$. Swapping $\phi$ with $\phi$ does nothing, so $`(1-\mathrm{sw}_Z)\chi=Q\chi-\mathrm{sw}_ZQ\chi`$. The last vector is orthogonal to everything that has $\phi$ in $H'(Z)$, and so to both $Q\chi$ and $d$. Hence

```math
\lVert d'\rVert^2=\lVert d\rVert^2+2\,\mathrm{Re}\langle d,Q\chi\rangle+2\lVert Q\chi\rVert^2,
```

and in any case $\lVert d'\rVert\le\lVert d\rVert+\sqrt{2\beta_r}$.

If the Close is coined, then $d$ and $\chi$ do not depend on its randomness, and we may replace $Q$ by its average. On each history, this average is diagonal in the databases on the cells outside $\mathsf{Cl}$. Its entry at $\mathsf{Db}$ is the probability that $Z$ meets $\mathsf{Db}$, which is at most $Tp_r$ on the support of $\chi$. So while $\lVert d\rVert\le1$,

```math
\lVert d'\rVert^2\le\lVert d\rVert^2+2Tp_r\lVert d\rVert+2Tp_r\le\lVert d\rVert^2+4Tp_r.
```

Suppose first that the steps come in the same order on every branch. We keep a bound $\lVert d\rVert\le u+\sqrt v$ by induction. Rounds and uncoined Closes add to $u$. Coined Closes add $4Tp_r$ to $v$, since $(u+\sqrt v)^2+b\le(u+\sqrt{v+b})^2$. By Cauchy–Schwarz over the rounds, the final $u+\sqrt v$ is at most the right side of the lemma. If that is at most 1, then so are all the earlier bounds, and the induction goes through. An event that reads $A$'s output, the history and the merged function of world R is, on $\chi$, the same projector as in world L, so (E) applies. If the right side exceeds 1, the claims about probabilities are trivial. Schedules that $A$ chooses are treated in S1 of K7.

For a classical attacker, sample the tables lazily, and give both worlds the same randomness and the same sequence of fresh values. Call a step bad if a counted query lies in $\mathsf{Cl}\setminus\mathsf{Rel}$, or a Close meets the list of queries to $H$. Until a bad step, world R answers each point from one table only, $H'$ if the point is or becomes closed and $H$ if not. So the runs agree, and the merged function of R can be completed to equal the oracle of L. A bad step has probability at most $\sum_s\alpha_s+\sum_r\beta_r$ in world R. ∎

**Evaluating $\alpha$ and $\beta$.** This takes only classical reasoning. Both quantities are probabilities in world R, of events that read the history, a round's inputs and the database of $H$. Every step of that world is diagonal in the standard basis of $H'$, so for these events $H'$ is a classical table, and an unreleased cell is fresh randomness when it is first called.

Let $w$ be any part of $C$'s randomness or of $H'$. Let the *view* $V$ hold, with their times, all messages, the steps at which $A$ acts or queries, the inputs and answers of open calls up to and including the current input, the set $\mathsf{Rel}$, and $H'$ on $\mathsf{Rel}$. Given $(w,V)$, the state of $(A,H)$ is independent of the rest of $(C,H')$. Indeed, fix all of $C$'s randomness and $H'$, and follow one branch. Each step acts on $(A,H)$ by an operator that $V$ determines: a unitary controlled by the messages so far, a round that is routed by $\mathsf{Rel}$ and reads $H'$ only there, or the projector onto a message or an answer that $C$ copies. So the branch is a product of a vector that depends only on $V$ and an amplitude that depends only on the randomness, for every choice of the randomness that is consistent with $V$. Now suppose that

```math
\Pr[x\in\mathsf{Cl}\setminus\mathsf{Rel}\mid w,V]\le e\quad\text{for all }x,w,V.
```

Given $(w,V)$, each input of a round lies in $\mathsf{Cl}\setminus\mathsf{Rel}$ with probability at most $e$, so $A$'s queries contribute at most $e\sum_s\mathbb E[K_s]\le Te$ to $\sum_s\alpha_s$. Typically $e=\mu2^{-\kappa}$, where secrets have $\kappa$ bits, and $\mu$ counts the closed sets that agree with the public part of $x$. In the same way $\beta_r\le Te'$, since the database has at most $T$ entries, where $e'$ bounds the probability that $x\in Z_r$, given $w$, $V$ and that the $r$-th Close happens now. So $B$ uncoined Closes cost at most $B\sqrt{2Te'}$.

For a Close that comes before the first counted query, $\beta_r=0$. In world L, a closed call, like every query, is diagonal in the standard basis of $H$. This lets us move it ahead of the first counted query, with its Close, if both depend only on $C$'s randomness and on the answers to other such calls. The points then stay closed for all of $A$'s rounds, and the hypothesis on $e$ must apply to them. The halting rule in S2 of K7 charges for the challenger's own open calls, and for accidents such as two secrets coinciding.

**Corollary K3a (pseudorandom functions with many keys).** Let $C$ draw $U$ uniform $\kappa$-bit keys $k_1,\dots,k_U$. At the start, let it close the *row* $`\{(k_u,\cdot)\}`$ of each key, and let it release nothing. Let each closed call be at a point $(k_u,m)$, where $u$ and $m$, like $C$'s messages, its open calls and the kind of each next step, are functions of its other randomness, the messages so far and the answers to earlier calls. Then $\Delta\le2\sqrt{DTU2^{-\kappa}}$. In world R the rows are random functions, independent of $H$ and of each other, unless two keys collide, which has probability at most $`U^2\,2^{-(\kappa+1)}`$.

*Proof.* The Closes come before the first query, so $\beta_r=0$. Let $w$ consist of $C$'s other randomness and the functions $f_u=H'(k_u,\cdot)$, together with the pattern of which keys are equal. By hypothesis, world R uses the keys only through the $f_u$, so the view depends on them only through $w$. A permutation of the key space, applied to all keys and to the rows of $H'$, preserves the joint distribution and fixes $w$. So each $k_u$ is uniform given $(w,V)$, and any $x$ lies in $\mathsf{Cl}$ with probability at most $e=U2^{-\kappa}$. This covers the inputs of open calls too, so all $T$ counted queries contribute at most $Te$ to $\sum_s\alpha_s$. Distinct keys have disjoint rows of $H'$. ∎

These conditions matter. If $C$ calls $H(k,0)$, $H(k,1)$ and then $H(k,b)$ for each bit $b$ of $k$, the answers show the key. So does the order of the steps, if each bit decides whether a round or a unitary of $A$ comes next.

For $2^{40}$ keys of 256 bits, this bound reaches 1 at $2^{107}$ queries with no limit on depth, and at $2^{152}$ with depth $2^{62}$. The classical bound does so at $2^{216}$. To last to the $2^{128}$ queries of P2 with no limit on depth, the quantum bound needs keys of 298 bits.

**Opened keys.** Suppose that $C$ also opens keys when $A$ asks: it releases the row of $k_u$, sends $k_u$, and may use that key freely from then on. The conditions of K3a still apply to the unopened keys. Apply S2 of K7, where the one bad step is that two keys are equal. In $R_0$ each key has a private table $f_u$, which answers its closed calls and, once it is opened, the queries to its row. The view does not depend on the unopened keys, so they are uniform given it, and $e=U2^{-\kappa}$. Hence $`\lvert P_L-P_{R_0}\rvert\le2\sqrt{DTU2^{-\kappa}}+U^2\,2^{-(\kappa+1)}`$, where $U$ counts all keys, opened or not.

**Corollary K3b (adaptive reprogramming).** Compare a run in which the oracle never changes with one in which $C$ resamples it on sets $Z_1,\dots,Z_N$, each drawn as in a coined Close with bound $p_r$ and resampled at the step that draws it. Let $P_L$ and $P_F$ be the probabilities of an event in the two runs, and let $\mathsf{ov}$ say that some $Z_r$ meets an earlier one. Then, whatever the depth,

```math
\lvert P_L-P_F\rvert\le2\sqrt{T\sum_rp_r}+P_F(\mathsf{ov}),\qquad\sqrt{P_L}\le2\sqrt{T\sum_rp_r}+\sqrt{P_F+P_F(\mathsf{ov})}.
```

*Proof.* Let $C$ make a coined $\mathrm{Close}(Z_r)$, followed at once by $\mathrm{Release}(Z_r)$. In world L nothing changes. In world R the answers on $Z_r\setminus\mathsf{Cl}$ now come from untouched cells of $H'$, so they are resampled. No point is closed and unreleased during a round, so $\alpha_s=0$ and K3 gives $\Delta\le2\sqrt{T\sum_rp_r}$. World R is the resampling run until $\mathsf{ov}$ happens, which $C$'s history shows. So $\lvert P_R-P_F\rvert\le P_F(\mathsf{ov})$. ∎

For a classical attacker, $T\sum_rp_r$ takes the place of the first term in the first bound. For $N$ points, or rows, named by fresh $\kappa$-bit strings, $`P_F(\mathsf{ov})\le N^2\,2^{-(\kappa+1)}`$. At $N=2^{40}$ this is $2^{-177}$ for 256 bits and $2^{-49}$ for 128, and the first term reaches 1 at $T=2^{214}$ and $2^{86}$.

These figures need fresh strings. Suppose instead that each string is a value $H(k_u,m)$, first called at the step that resamples, under keys as in K3a whose rows have a domain apart from the $Z_r$. Then we first apply K3a in each of the two runs, much as in S3 of K7. That adds twice its bound, which depends on the depth, and twice the probability that keys collide. With $2^{40}$ keys and strings of 256 bits, the sum reaches 1 at $2^{106}$ queries with no limit on depth, and at $2^{150}$ with depth $2^{62}$.

[Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) prove a bound for reprogramming with a square root for each $r$ (their Theorem 1). [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) bring the sum under one root (their Theorem 7). Their constant is $2\sqrt2$, and they average $p_r$ over histories, where we take the worst one.

## K4. The compressed oracle

[Zhandry](https://eprint.iacr.org/2018/276) found how a quantum random oracle can keep a record of its queries. Instead of sampling each cell, hold it in the uniform superposition $\phi$. A cell that nobody has queried is still exactly $\phi$, so we may as well call that state "empty".

Formally, a cell has the basis $`Y\cup\{\bot\}`$. With $a=\phi-\bot$, the reflection $S=1-\lvert a\rangle\langle a\rvert$ swaps $\phi$ and $\bot$. After $S$ is applied to every cell, the cells start at $\bot$, and a basis state is a database $\mathsf{Db}$ with no more entries than the counter shows. Put a query's response register in the Fourier basis. Then a query at $x$ acts on the cell of $x$ alone, as $U=SOS$, where $O$ multiplies the values in $Y$ by a character and fixes $\bot$. The trivial character gives $U=1$.

A round preserves its inputs and characters, so we can fix them and study one such *block* at a time. Repeated inputs merge, and on a block the round is a tensor product with one factor for each queried cell. We call this product $U$ too, and write a set of values or databases also for its projector. Cells in a set fixed before the run, such as those that derive public constants, may be *left out* of the database: we sample them and give them to $A$.

### One query at a time

Everything rests on the fact that one query moves little amplitude into or out of a small set of values.

**Lemma K4a (one cell).** Let $L\subseteq Y$ have density $q$. Then $\lVert LU(1-L)\rVert^2\le6q$ and $\lVert(1-L)UL\rVert^2\le6q$, and the same holds for $`U^*`$. Also $\lVert LS(1-L)\rVert^2\le2q$, and the off-diagonal part of $LUL$ has norm at most $6q$.

*Proof.* For a nontrivial character, $\langle a\rvert O\lvert a\rangle=1$, so $U=O-\lvert a\rangle\langle a\rvert O-O\lvert a\rangle\langle a\rvert+\lvert a\rangle\langle a\rvert$. Since $LO(1-L)=0$ and $La=L\phi$,

```math
LU(1-L)=-\big(\lvert L\phi\rangle\langle b_1\rvert+\lvert LO\phi\rangle\langle b_2\rvert\big)(1-L),\qquad b_1=O^*\phi-\phi,\quad b_2=\phi-\bot.
```

The matrix with columns $L\phi$ and $LO\phi$ has squared norm at most $2q$. The Gram matrix of $b_1,b_2$ has 2 on the diagonal and $-1$ off it, so its norm is 3. This gives $6q$. The adjoint $`U^*`$ has the same form, which also gives the bound for leaving $L$. Next, $LS(1-L)=-\lvert L\phi\rangle\langle a\rvert(1-L)$. Finally, $L(U-O)L$ is a sum of three terms of norm at most $q$, and removing the diagonal at most doubles a norm. ∎

Now let $\mathsf{Bad}$ be a set of databases that may depend on $C$'s history $c$, so that its projector is $`\sum_c\lvert c\rangle\langle c\rvert\otimes\mathsf{Bad}_c`$. Throughout K4, only rounds touch the cells of $H$, and only steps of $C$ change the set. Amplitude can enter $\mathsf{Bad}$ through a round, or through such a step.

**Lemma K4b (adding up amplitudes).** Let $\mathsf{Bad}$ be false at the start. Suppose that round $s$, acting as $U_s$ on the state $\psi_s$, satisfies $`\lVert\mathsf{Bad}\,U_s(1-\mathsf{Bad})\psi_s\rVert\le e_s`$. Let $\eta$ bound the sum, over $C$'s steps, of the probability that $\mathsf{Bad}$ holds after the step and not before. Then at the end of the run, $\sqrt{\Pr[\mathsf{Bad}]}\le\sum_se_s+\sqrt\eta$.

*Proof.* Let $B_t$ be the projector after step $t$, which acts as $V_t$. Then $`y_t=B_t\psi_t`$ obeys the recursion of (G), with $`X_t=B_tV_t`$ and $`\epsilon_t=B_tV_t(1-B_{t-1})\psi_{t-1}`$. The attacker's unitaries commute with $\mathsf{Bad}$ and make no error. The errors of round $s$ lie at an antichain, so they form a group, of norm at most $e_s$. (Here $\psi_s$ is the sum of the states at those nodes.) The errors of all the steps of $C$ form one more group. Indeed, whatever is carried to step $t$ lies in the range of $`B_{t-1}`$. A step of $C$ commutes with $`B_{t-1}`$, read on the older history, and so does $B_t$, since both are diagonal. So the carried vector stays in that range, while $\epsilon_t$ is orthogonal to it. This group has squared norm at most $\eta$. ∎

For sequential queries, $e_s$ comes from a classical question: how likely is one new entry to change whether the database is bad? The next lemma is a form of the lifting lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), with the same constant 6. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) also analyze hash-based proofs under sequential queries.

**Lemma K4c (sequential queries).** Take a database with fewer than $s$ entries, and a point $x$ outside it. Its *flip density* at $x$ is the fraction of values $y$ for which adding $(x,y)$ changes whether $\mathsf{Bad}$ holds, in either direction. Let $\delta_s$ be its maximum over these databases and points, and over all histories. Then the $s$-th query has $e_s\le\sqrt{6\delta_s}$, so

```math
\sqrt{\Pr[\mathsf{Bad}]}\le\sum_{s\le T}\sqrt{6\delta_s}+\sqrt\eta\le\sqrt{6T\sum_{s\le T}\delta_s}+\sqrt\eta.
```

For a classical attacker, $\Pr[\mathsf{Bad}]$ is at most $\eta$ plus the sum of the densities of flips into $\mathsf{Bad}$.

*Proof.* Fix the history, a block with input $x$, and the contents of the other cells. These form a database with fewer than $s$ entries, since the counter is below $s$. Let $L$ be the set of values at $x$ that flip. On the queried cell, $\mathsf{Bad}$ is $L$ if that database is good, and $1-L$ if it is bad. In both cases K4a bounds $`\lVert\mathsf{Bad}\,U(1-\mathsf{Bad})\rVert^2`$ by $6\delta_s$. The query is a direct sum over the data that we fixed, so $e_s\le\sqrt{6\delta_s}$. Apply K4b and Cauchy–Schwarz. For a classical attacker the database is the list of queries, each new answer is uniform, and we take a union bound over the step at which $\mathsf{Bad}$ first holds. ∎

From here on, let each cell's value contain a *digest*, which equals any given string with probability $p$, so that $p=2^{-n}$ for $n$ bits. For a collision between digests, $\delta_s=(s-1)p$. Since $`\sum_{s<T}\sqrt s\le\frac{2}{3}T^{3/2}`$, the database holds a collision with probability at most $\frac{8}{3}T^3p$. By S5 of K7, K4c also holds for parallel queries, but it gains nothing from their small depth. The next lemma does, and we use whichever bound is smaller.

### Parallel queries

[Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) set up the compressed oracle for parallel queries, with rounds of a fixed width, and we follow their outline. K4b extends the case of their Lemma 5.6 in which the set is the same before and after a round. (U) below is their Theorem 5.17, with 6 in place of 10, and (L) is a form of their Theorem 5.26, with 6 in place of $10\exp(2)\approx74$. The events of (C) are those behind their Theorem 5.29, whose leading constant is $40\exp(2)\approx296$ where ours is 12. Their Corollary 5.34 also splits a round by classes of inputs.

**Lemma K4d (classes and components).** Split $X$ into *classes* $1,\dots,h$. Suppose that $`\lVert\mathsf{Bad}\,U(1-\mathsf{Bad})\rVert^2\le ka_j`$ on every block of $k$ distinct inputs from class $j$, whatever the other cells hold, as long as their entries and the $k$ inputs number at most $T$. Then

```math
\sum_se_s\le\sqrt{DT\sum_ja_j}.
```

More generally, let $X$ split into *components*, each with its own classes, and let $\mathsf{Bad}$ be a union of one such event for each component, which reads only that component. Then the bound holds with the largest of the components' sums $\sum_ja_j$.

*Proof.* Apply a round class by class. The factors commute and keep the input registers. For a projector $B$,

```math
BU_1U_2(1-B)=BU_1(1-B)\,U_2(1-B)+BU_1\,BU_2(1-B),
```

so the classes add in norm. Each factor meets the hypothesis. Before a round that is not refused, the entries and the inputs number at most $T$ together, and the factors and $B$ create entries only at inputs. So while class $j$ is applied, the entries in other cells and the inputs of class $j$ number at most $T$. A block of $k$ inputs, with $k_j$ in class $j$, thus gives at most $\sum_j\sqrt{k_ja_j}\le\sqrt{k\sum_ja_j}$.

With components, let $`B_\iota`$ be the event of component $\iota$, which has $`k_\iota`$ of the inputs. It commutes with the factors for other components, so $`\lVert B_\iota U(1-B_\iota)\rVert^2`$ is at most $`k_\iota`$ times its own sum. Since $`\mathsf{Bad}\le\sum_\iota B_\iota`$ and $`1-\mathsf{Bad}\le1-B_\iota`$, these squares add, to at most $ka$ for the largest sum $a$. Blocks are orthogonal and $k\le K_s$, so we may take $e_s^2=\mathbb E[K_s]\,a$. Cauchy–Schwarz over the rounds gives $\sum_se_s\le\sqrt{Da\sum_s\mathbb E[K_s]}\le\sqrt{DTa}$. ∎

To find $a_j$, fix a block with $k$ queried cells, and fix the contents of all other cells. If $\mathsf{Bad}$ is a union of events $E$, then $`\lVert\mathsf{Bad}\,U(1-\mathsf{Bad})\rVert^2\le\sum_E\lVert EU(1-E)\rVert^2`$, as for components. So we can price the events one at a time, much as in a classical proof.

**(U) One cell.** The event that cell $i$ lands in a set of density $q_i$, fixed by the unqueried cells, costs $6q_i$. It commutes with the factors for the other cells, and K4a bounds its own.

**(L) A few cells.** Suppose that $E$ reads $m$ queried cells, and has flip density at most $q$ in each, whatever the others hold. It costs $6m^2q$. Apply the $m$ factors one at a time, as in K4d. Each moves amplitude at most $\sqrt{6q}$, as in K4c, and these norms add.

**(C) Collisions.** Let $\mathsf{CL}$ be the event that two entries of one class have the same digest. If two unqueried entries collide, nothing can change. Otherwise, against the at most $T-k$ unqueried entries, each queried cell costs $6(T-k)p$ by (U). Each of the $k(k-1)/2$ pairs of queried cells costs $24p$ by (L). This makes $6kp\,(T+k-2)\le12kTp$ in all. When $\mathsf{CL}$ is the only event, each class is a component of its own, and K4d gives $\Pr[\mathsf{CL}]\le12DT^2p$. Beside events that join several classes, each class pays its $12Tp$ (S7).

### Following links

An extractor for a hash-based proof starts from a Merkle root, and looks in the database for an entry with that digest. The entry's input names the digests of its children, and the extractor follows these *links* in turn. A parallel round makes this hard to analyze. It can query a whole tree at once, and then the digest that one cell has to hit depends on what the others hold. The outcome may read all $k$ queried cells, and (L) would charge $k^2$ where we need $k$.

Classes remove the dependence. Give each height of the tree its own class. While a round acts on one class, everything above it stands still, so the digests sought in this class are fixed. We call them *slots*. Slot $`b\in\{1,\dots,m\}`$ seeks a digest $v_b$, and $k_b$ of the queried cells are *eligible* to fill it. If inputs carry their position in the tree, each cell is eligible for at most one slot, so the eligible sets are disjoint.

Let $Q$ say that for each slot, at most one eligible cell has its digest. Inside $Q$, a *pattern* says of each slot either that it is empty, or which cell fills it and with what full value. The first bound allows any event on patterns, as when an extractor puts a default in place of a missing subtree.

**Lemma (W) (links with defaults).** Let $G$ be any set of patterns, and let $p\le2^{-11}$. Then

```math
\lVert GU(1-G)Q\rVert\le\sum_b\sqrt{13k_bp}.
```

The square is at most $13mkp$ if the eligible sets are disjoint, and $13m^2kp$ in general.

*Proof.* Take one slot $b$, with its part $Q_b$ of the condition $Q$. Write a state in $Q_b$ as $\psi_0+\sum_i\psi_i$, where the slot is empty in $\psi_0$ and filled by cell $i$ in $\psi_i$. The slot's pattern can change in three ways.

1. The empty slot fills. By (U), this part has norm at most $`\sqrt{6k_bp}\,\lVert\psi_0\rVert`$.
2. The cell that fills it loses the digest. This has norm at most $`\sum_i\sqrt{6p}\,\lVert\psi_i\rVert\le\sqrt{6k_bp}\,\lVert\sum_i\psi_i\rVert`$.
3. That cell keeps the digest and changes its value. This is a direct sum of operators of norm at most $6p$, by K4a.

Put $V_b=Q_bUQ_b$. Let $\Pi_b$ be the *pinching* that keeps the part of an operator that preserves the pattern of slot $b$; it never increases the norm. The first two parts add to at most $\sqrt{12k_bp}$ on a unit vector, by Cauchy–Schwarz. So $\lVert V_b-\Pi_bV_b\rVert\le\sqrt{12k_bp}+6p\le\sqrt{13k_bp}$ for $k_b\ge1$, since $6\sqrt p\le\sqrt{13}-\sqrt{12}$, and it is zero for $k_b=0$. All the projectors are diagonal, so the pinchings commute with each other and with multiplication by $Q\le Q_b$. Hence $V=QUQ$ satisfies

```math
V-\Pi_1\cdots\Pi_mV=\sum_b\Pi_1\cdots\Pi_{b-1}\big(Q(V_b-\Pi_bV_b)Q\big).
```

The operator $\Pi_1\cdots\Pi_mV$ changes no pattern, so it moves nothing from $1-G$ into $G$. Since $G\le Q$, we have $GU(1-G)Q=GV(1-G)$, and the sum bounds its norm. The squares follow by Cauchy–Schwarz, with $\sum_bk_b$ at most $k$ or $mk$. ∎

If the event needs every slot to be filled, we save a factor $m$. Run the round backward from a full pattern. Outcomes that differ in their first empty slot are orthogonal, so in the leading term the slots add in squares.

**Lemma (F) (full openings).** Suppose that $G$ contains only patterns with every slot filled, and depends only on which cell fills which slot. Put $\sigma=6p\sum_bk_b\le6mkp$. Then

```math
\lVert GU(1-G)Q\rVert\le\sqrt\sigma+\sigma.
```

The square is at most $24kp$ if the eligible sets are disjoint, and $24mkp$ in general.

*Proof.* We bound the adjoint $`Q(1-G)U^*`$ on a unit vector $`\psi=\sum_\pi\psi_\pi`$ in $G$, where $\pi$ lists the cells that fill the slots. If all the cells of $\pi$ keep their digests, an outcome in $Q$ is still in $G$, and contributes nothing. Otherwise some slot $b$ is the first to lose its cell $i$, after a prefix $\rho$ of $\pi$ that is kept. Write $\psi^\rho$ for the sum of the $`\psi_\pi`$ that extend $\rho$. What remains is $`Q(1-G)\sum_\rho r_\rho`$, where

```math
r_\rho=\sum_i[\rho\text{ is kept}]\,[\text{cell }i\text{ loses }v_b]\;U^*\psi^{(\rho,i)}.
```

Split $`Qr_\rho`$ in two. In the first part, slot $b$ is now empty. Its norm is at most $`\sum_i\sqrt{6p}\,\lVert\psi^{(\rho,i)}\rVert\le\sqrt{6k_bp}\,\lVert\psi^\rho\rVert`$. Here the database shows $\rho$, as the cells that come before the first empty slot. So the first parts are orthogonal, and their sum has norm at most $\sqrt\sigma$.

In the second part, another cell $i'$ fills the slot. One cell has lost the digest and another has gained it, which has norm at most $6p$, by K4a for each. Inside $Q$, different $i'$ are orthogonal, so this part has norm at most $6k_bp\lVert\psi^\rho\rVert$. Prefixes of one length are also orthogonal inside $Q$, and the triangle inequality over $b$ gives $\sigma$. Finally, the square is at most $4\sigma$ if $\sigma\le1$, and trivially so otherwise. ∎

To use (W) or (F), let $\mathsf{Bad}$ be "$`\mathsf{CL}`$, or $g_z$ for some entry $z$". Here the event $g_z$ follows links down from $z$, always into strictly lower classes, and depends only on the entry at $z$ and the entries that the links reach. Suppose that class $j$ is being queried, that $z$ lies above it, and that no unqueried entries collide. Every link into class $j$ starts in a higher class, so the unqueried entries fix the list of slots. Drop those that an unqueried entry fills: outside $\mathsf{CL}$, no queried cell has such a digest. For the other slots, $1-\mathsf{CL}\le Q$, and a pattern settles every link into class $j$. The links below then end at unqueried entries. So there is a set $G$ of patterns that equals $g_z$ outside $\mathsf{CL}$, and hence $g_z(1-\mathsf{CL})\le G$ and $1-\mathsf{Bad}\le(1-G)Q$. The lemma therefore prices $g_z$ outside collisions. We add these prices over at most $T$ entries $z$, and pay for collisions by (C). S7 gives the exact conditions, and the resulting $a_j$.

For full openings, we can also do without a class for each height. The proof of (F) adapts if the kept prefix determines the next digest sought, which is true of links at any height, and no two of the cells that links can reach have the same digest. The number of eligible cells then varies among prefixes of one length, and this costs a factor in the second-order term.

Let all $k$ queried cells lie in one set of *link cells*, whose value is just a digest. Let $Q$ now say that no two link cells, queried or not, have the same value. A *walk* from a root is a deterministic procedure that repeatedly names a new value and a set of eligible inputs, both functions of the root and of the entries found so far. It reads the entry with that value, and stops as incomplete if there is none or if it is not eligible. A pattern $\pi$ is the sequence of queried cells that a complete walk uses, and $`B_\pi\le Q`$ says that they hold the values named for them.

**Lemma (F\*) (full openings without classes).** Suppose that a walk names at most $L$ values, and that any one input is eligible for at most $`m^*`$ of them. Let $`G=\sum_\pi B_\pi\otimes P_\pi`$, where the $`P_\pi`$ are any projectors on registers that $U$ does not touch. Put $`\sigma=6m^*kp`$. Then

```math
\lVert GU(1-G)Q\rVert\le\sqrt\sigma+\sqrt L\,\sigma.
```

The square is at most $`6(1+\theta)^2m^*kp`$, where $`\theta=\sqrt{6Lm^*Tp}`$.

*Proof.* Inside $Q$ the walk is a function of the database, and $`B_\pi`$ says that it is complete and uses the queried cells $\pi$. So the $`B_\pi`$ are orthogonal, and $G$ is a projector. Follow the proof of (F), with $`\psi_\pi`$ in $`B_\pi\otimes P_\pi`$. If all the cells of $\pi$ keep their values, an outcome in $Q$ stays in $`B_\pi\otimes P_\pi\le G`$. A kept prefix $\rho$ fixes the next value $`v_\rho`$ that no unqueried entry holds, and the number $`k_\rho`$ of queried cells that are eligible for it. These replace $v_b$ and $k_b$. Over the proper prefixes of one pattern, $`\sum_\rho k_\rho\le m^*k`$. Since $`\lVert\psi^\rho\rVert^2`$ is the sum of $`\lVert\psi_\pi\rVert^2`$ over the extensions of $\rho$, this gives $`\sum_\rho k_\rho\lVert\psi^\rho\rVert^2\le m^*k`$ and $`\sum_\rho k_\rho^2\lVert\psi^\rho\rVert^2\le(m^*k)^2`$.

In the first part of $`Qr_\rho`$, no eligible cell holds $`v_\rho`$, so the walk stops exactly after $\rho$. These parts are again orthogonal, and their squares add to at most $`6p\sum_\rho k_\rho\lVert\psi^\rho\rVert^2\le\sigma`$. In the second part, the cell that gains $`v_\rho`$ lies outside $\rho$, whose values differ, so the norm is again at most $`6k_\rho p\lVert\psi^\rho\rVert`$. Two prefixes of one length cannot both be kept inside $Q$, since the cells where they first differ would hold the same value. So their parts are orthogonal. By Cauchy–Schwarz over at most $L$ lengths, the second parts add to a vector whose squared norm is at most $`L\sum_\rho(6k_\rho p)^2\lVert\psi^\rho\rVert^2\le L\sigma^2`$. ∎

If every input is tagged with its position in the walk, then $`m^*=1`$. For small $\theta$, and collisions aside, completing a whole walk then costs about $6kp$, the price of hitting a single digest. In K4d the link cells form one class, with $`a=12Tp+6(1+\theta)^2m^*Tp`$. This allows at most $T$ roots, held in registers or in the cells of another class. K8 gives the conditions.

[A second script](../../code/quantum-proofs/quantum-oracle-kit/links.py) computes these norms on blocks of up to five cells. For small $p$, they come within 1% of the bound (F), and reach two thirds of (W).

### Reading the database

A game is won or lost on the oracle's answers, and our bounds speak of the database. The last lemma connects the two. It is Lemma 2.6 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), who removed the square roots from Lemma 5 of Zhandry, and we state it for calls made at any time. We measure the database only once, at the end. The same authors [show how to read it during a run](https://eprint.iacr.org/2021/280).

**Lemma K4e (read-out).** Suppose that a classical register holds $l$ pairs $(x_i,y_i)$, each obtained at some time by a call to $H$ that read the whole cell. Then the database, measured at the end, contains all these pairs except with probability at most $`\sum_i2/\lvert Y_{x_i}\rvert`$. This holds conditionally on every value of the classical registers.

*Proof.* Fix the classical registers, and undo $S$. A call that copies $y_i$ applies the projector onto $\lvert y_i\rangle$ to the cell of $x_i$, and all later queries are diagonal on it. So the cells of the distinct $x_i$ are exactly $\lvert y_i\rangle$, in a product with everything else. In the database they are $S\lvert y_i\rangle$, and $`\langle y_i\rvert S\lvert y_i\rangle=1-1/\lvert Y_{x_i}\rvert`$. All the pairs are found with probability $`\prod_i(1-1/\lvert Y_{x_i}\rvert)^2\ge1-\sum_i2/\lvert Y_{x_i}\rvert`$. ∎

Thus if a win implies $\mathsf{Bad}$ whenever the database contains the verifier's $l$ pairs, then $\Pr[\text{win}]\le\Pr[\mathsf{Bad}]+2l/\lvert Y\rvert$, for the smallest range $Y$. The same goes for the event that the attacker wins and extraction from the database fails.

**Combining K3 and K4.** Take an event $E$ that reads $A$'s output, $C$'s history and values of the oracle in the standard basis, such as a win. K3 gives $\sqrt{P_L(E)}\le\Delta+\sqrt{P_R(E)}$. The rest takes place in world R, where every step is diagonal in the standard basis of $H'$. There $(C,H')$ is a classical challenger, a wrapper around $A$ serves the released points, and $H$ is a plain oracle that only rounds touch. So K2 bounds $P_R(E)$ directly, or we compress $H$ alone, and K4 bounds a $\mathsf{Bad}$ that reads its database and the honest values in $C$'s history. K4e, for the calls that $H$ answers, ties $E$ to $\mathsf{Bad}$. An extractor likewise runs in world R and reads that database: we split $E$ there by whether extraction succeeds. The database of world L plays no part.

## K5. A quadratic bound for static keys

K3a bounds a distinguishing advantage by the square root of a search probability. For keys that are fixed at the start and never shown, the polynomial method of [Beals et al.](https://arxiv.org/abs/quant-ph/9802049) removes the square root.

**Lemma K5 (static keyed rows).** Draw $U$ uniform $\kappa$-bit keys $k_u$, and give $C$ functions $f_1,\dots,f_U$, which it may pass to $A$. In the real game $f_u=H(k_u,\cdot)$, and in the ideal game the $f_u$ are uniform and independent of each other and of $H$. The keys are used nowhere else, and events read only $A$'s output and $C$'s history, not the keys or $H$. Put $m_0=\lfloor2^\kappa/U\rfloor\ge1$. Then for $T$ queries to $H$, at any depth,

```math
\lvert P_{\mathrm{real}}-P_{\mathrm{ideal}}\rvert\le\frac{4T^2}{m_0}+U^2\,2^{-(\kappa+1)}.
```

*Proof.* Start from the ideal game, and draw $m_0$ lists of $U$ keys, all distinct. For $`b\in\{0,1\}^{m_0}`$, and each $i$ with $b_i=1$, overwrite the rows of the $i$-th list with $f_1,\dots,f_U$. On each input a query is affine in one $b_i$, and no other step depends on $b$. So the amplitude of a basis state with counter $N$ is a polynomial in $b$ of degree at most $N$, and the acceptance probability has degree at most $2T$. Now set each $b_i$ to 1 independently with probability $\lambda$. A product of $j$ distinct $b_i$ averages to $\lambda^j$, so the mean acceptance probability $p(\lambda)$ is a polynomial of degree at most $2T$, with values in $[0,1]$ on $[0,1]$.

Let $P_0$ and $P_1$ be the mean acceptance probabilities for $b$ of weight 0 and of weight 1. The terms linear in $b$ give $p'(0)=m_0(P_1-P_0)$, and Markov's inequality for polynomials gives $\lvert p'(0)\rvert\le(2T)^2$. Here $P_0$ is the ideal game. At weight 1 the oracle is uniform, the $f_u$ are its rows at $U$ uniform distinct keys, and the other lists play no part. So $P_1$ is the real game with distinct keys, which is within $`U^2\,2^{-(\kappa+1)}`$ of the real game. ∎

For $2^{40}$ keys of 256 bits and $2^{64}$ sequential queries, this gives about $2^{-86}$, where K3a gives $2^{-43}$. At $D=T$ its first term is about the square of the bound in K3a. Unlike K3a, it does not bound the difference of square roots, and it gains nothing from a small depth. It reaches 1 at $2^{107}$ queries for every $D$, and at $D=2^{62}$ the bound of K3a is the smaller one from $T=2^{92}$ on.

## K6. Reductions

[The one-run lift](../../12-quantum-proofs.md#the-one-run-lift) carries a classical proof over to a quantum $A$ that exchanges only classical messages with the game, and starts independent of the game's randomness and of any oracle's table. The proof's statistical steps must hold for every deterministic strategy and, where there is an oracle, for each fixed table. Its reductions must run $A$ once from the start, show it exactly the distribution of a game, and read neither its randomness nor its queries. Their success must be tied to the games' probabilities by linear relations that hold in the same way, for every strategy and table. Where a reduction passes $A$'s queries on to the oracle of an assumption's game, that game must admit queries in superposition. Each assumed advantage is then taken against quantum algorithms of the reduction's cost, with quantum advice if $A$ has any. A term that counts queries to a random oracle holds only on average over tables, so the lift does not cover it. Such terms are what K1 to K5 replace. The lift is [proved in Lean](../../lean/quantum-proofs/one-run-lift/).

The reduction may also have to supply the oracle. Suppose that it answers $q$ queries in all, closed calls included, and does not read $A$'s. Then a $2q$-wise independent function is a perfect simulation, as [Zhandry](https://eprint.iacr.org/2012/076) shows. A random polynomial of degree $2q-1$ is one, over a field that holds the inputs and outputs. Computing and uncomputing it takes about $4q$ multiplications for each query, and so $4q^2$ in all.

That is $2^{130}$ at $q=2^{64}$ and $2^{258}$ at $q=2^{128}$. It passes [the estimated quantum cost](../../conventions.md#block-sizes) of ML-DSA-65's LWE instance, $2^{165}$, near $q=2^{81.5}$, and that of ML-DSA-87's, $2^{229}$, near $q=2^{113.5}$. Beyond those sizes, an assumption on the instance gives no bound by this route. The reduction also stores $2q$ coefficients, and Horner's rule gives each round a depth of about $4q$. A tree of products cuts the depth to order $\log q$, and needs on the order of $q$ multipliers side by side for each input.

A pseudorandom function that is secure against quantum queries costs less time, and adds its advantage. A reduction that reads the database has to run a compressed oracle. As a sorted list on plain gates, this takes on the order of $q^2$ gates times the width of an entry. With quantum RAM it takes some millions of gates for each query, with an error below $2^{-10}$ (Lemma 6 of [the quantum tower theorem](tower-quantum-theorem.md)). A use has to say which of these it takes, and in what model of time and memory.

## K7. Conditions of use

**S1 (Closes at times that the attacker chooses).** The induction in K3 ran over one sequence of steps. In a ledger game, $A$ decides when to ask for a signature or an opening, and so when each Close happens. Reserving a place for every Close in every round would multiply the coined term by up to $\sqrt D$. We avoid this loss by counting each kind of error on its own clock.

*Proof of K3 for these schedules.* Each step takes $d$ to $Vd+\mathrm{err}$, where the isometry $V$ is that step in world L. So $d=d^q+d^u+d^c$, the errors from rounds, uncoined Closes and coined Closes, each carried forward by $V$. Grouping by rounds, as in (G), gives $\lVert d^q\rVert\le2\sqrt{D\sum_s\alpha_s}$. Next, number the uncoined Closes along each branch of $C$'s tree of histories. The nodes where the $r$-th one happens form an antichain, so their errors form a group, of norm $\sqrt{2\beta_r}$.

For the coined Closes, write $d_v$ and $\chi_v$ for the parts of $d^c$ and $\chi$ at a node $v$. Since $V$ never touches $H'$, the vector $d_v$ has $\phi$ in $H'$ outside $\mathsf{Cl}$, and it does not depend on later randomness. So the calculation in K3 applies, and a coined Close at $v$ adds to $\lVert d^c\rVert^2$ at most

```math
Tp_v\big(2\lVert d_v\rVert\lVert\chi_v\rVert+2\lVert\chi_v\rVert^2\big)\le Tp_v\big(\lVert d_v\rVert^2+3\lVert\chi_v\rVert^2\big).
```

Where $\chi_v=0$ the first form vanishes, so we put $p_v=0$ at nodes that world R does not reach. Let $P$ bound $\sum_vp_v$ along every branch, and let $M$ be the largest sum of $\lVert d_v\rVert^2$ over an antichain. An isometry that extends the history passes the squared norm at a node on to its children, so $M$ is at most the sum of the displayed bounds over all nodes. For each $\theta\in[0,P]$, the nodes at which the running sum of the $p_v$ crosses $\theta$ form an antichain, and a node $v$ belongs to it for a set of $\theta$ of length $p_v$. On an antichain the $\lVert\chi_v\rVert^2$ are probabilities of disjoint events. So integrating over $\theta$ gives $\sum_vp_v\lVert\chi_v\rVert^2\le P$ and $\sum_vp_v\lVert d_v\rVert^2\le PM$. Hence $M\le TP(M+3)$, so $M\le4TP$ if $4TP\le1$. The leaves form an antichain, which gives $\lVert d^c\rVert\le2\sqrt{TP}$. If $4TP>1$, the claim is trivial. ∎

In the coined term, $T$ need only bound the counter at the last coined Close. Both it and $P$ must be worst-case bounds, over the branches that world R can reach.

**S2 (the halting rule).** The challenger's open calls count in $\alpha_s$, and the challenger knows the secrets. Suppose that it draws $k$, closes and calls the point $k$, and then makes the open call $H(k)$. The attacker does nothing, and yet $\alpha=1$. The two $n$-bit answers always agree in world L, and agree with probability $2^{-n}$ in world R. So whenever $C$ means to evaluate a closed point again, as when it verifies honest data, it must use a closed call.

That leaves accidents, which we call *bad steps*. The closed sets of two secrets may overlap, a newly closed point may already be released, a test for equality with a secret may succeed, or an open call may land in $\mathsf{Cl}\setminus\mathsf{Rel}$. These can show in the view, and so spoil the hypothesis on $e$. Charging them inside $\alpha$ would cost $2D\sqrt{\Pr[\mathsf{bad}]}$, and we want to pay only $\Pr[\mathsf{bad}]$.

So let $`C^*`$ be the challenger that tests for a bad step before it takes one, and halts there, in both worlds. Apply K3 to it. Let $R_0$ be any ideal run that equals world R of $`C^*`$ until a bad step, and in which everything outside $(A,H)$ is again classical. Typically it has a private table for each secret and gives ideal answers, so that the hypothesis on $e$ holds in it exactly. With the values of $\alpha_s$ and $\beta_r$ in $R_0$, and the resulting $\Delta$, every event $E$ satisfies

```math
\lvert P_L(E)-P_{R_0}(E)\rvert\le\Delta+P_{R_0}(\mathsf{bad}),\qquad\sqrt{P_L(E)}\le\Delta+\sqrt{P_{R_0}(E\text{ or }\mathsf{bad})}.
```

*Proof.* After a halt there are no queries and no Closes, and on histories without a bad step world R of $`C^*`$ has the same vectors as $R_0$. So the values of $\alpha_s$ and $\beta_r$ for $`C^*`$ are at most those in $R_0$, and "$`E`$ or $\mathsf{bad}$" has the same probability in both. World L of $C$ agrees with that of $`C^*`$ until a bad step, so $P_L(E)$ is at most the probability of "$`E`$ or $\mathsf{bad}$" in the latter. K3 for this event gives both upper bounds, and the lower bound follows from the complement of $E$. ∎

The open calls of $`C^*`$ add nothing to $\alpha$. So Cauchy–Schwarz runs over the attacker's rounds only, and the first term of $\Delta$ is $2\sqrt{D_AT_Ae}$, with its own depth and queries. The view holds the input of the current call, so $l$ open calls add only $le$ to the probability of a bad step.

**S3 (layers).** In a tree of derived keys, a lower key is an oracle answer, so its Close is not coined. We can instead apply K3 once for each layer, from the top, so that each pass makes the next layer's keys fresh randomness. The first terms then add, and pass $j$ costs $2\sqrt{DT\mu_j2^{-\kappa}}$, where $\mu_j$ is the $\mu$ of layer $j$. If the layers have separate domains, a single pass would have $\mu=\max_j\mu_j$. Against that, we lose up to the number of layers, and not just its square root, because each pass measures in a different world how $A$ divides its queries.

In pass $j$, the calls of deeper layers are open. They count toward $T$ in the terms for Closes, though S2 removes them from the first term. A secret of layer $j$ may appear in no open call, so if it lies in one block of a longer input, pass $j$ closes that block under every chaining value. A coined Close must fix its set at the step that draws the randomness, so a key's whole row is closed then, or at the start. A table that is revealed at a Release is sampled lazily.

**S4 (separate budgets).** Since open calls count toward $T$ and $D$, a bound at $T=2^{64}$ says nothing about $A$ if honest parties make about that many calls. So split each round by party, as their queries commute. Let $A$ make $T_A$ queries in $D_A$ rounds, and let $C$ make $l$ open calls in $D_C$ rounds, with each party's rounds numbered along every branch. With $a=\sum_ja_j$, K4d becomes

```math
\sum_se_s\le\sqrt{D_AT_Aa}+\sqrt{D_Cla},
```

where the $a_j$ now allow for $T_A+l$ entries. Indeed, a party's $r$-th rounds lie at an antichain and form a group, and we apply Cauchy–Schwarz to each party's groups separately. Groups add in norm however they are formed, so the attacker's part may use K4c while the challenger's uses K4d, with the same $\mathsf{Bad}$. Then $\delta_s$ is taken over databases with fewer than $s+l$ entries. K1 and K2 split in the same way.

Each use states $D_C$ and reports the second term, which need not be small. With our default counts it is $2^{46}\sqrt a$. For one class at P1's round error, $a$ is about $6\cdot2^{-128}$, so the term is $2^{-16.7}$. The bound on $\Pr[\mathsf{Bad}]$ then starts at $2^{-33.4}$, where the classical count $l\cdot2^{-128}$ would give $2^{-76}$ (see the classical calls in K9). Where the game permits, $l$ can instead count just one verification of the winning objects.

**S5 (serializing).** One might expect that $T$ queries can always be made one after another, so that $D\le T$. But a round's width may be in superposition, and asking $T$ inputs and then none can interfere with asking none and then $T$. In a serialized run, the time of $C$'s next step would be in superposition too, which our model does not allow. The bounds hold with $\min(D,T)$ all the same.

*Proof.* Split every round into steps $t$ of one input each, real or dummy, where a refused round has only dummies and a real input adds 1 to the counter. The errors of K1, K3 and K4b now arise step by step. Let $`\epsilon_{t,n}`$ be the part of the error at step $t$ that has a real input and moves the counter from $n-1$ to $n$. For fixed $n$ these form a group in the sense of (G). Indeed, the counter never falls and commutes with $\mathsf{Bad}$, so what is carried of the earlier errors has counter at least $n$ before step $t$. After the step, it has a dummy input there or a counter above $n$, and so it is orthogonal to $`\epsilon_{t,n}`$. (Only this is needed: (G) compares each new error with the sum that is carried at that moment.)

Let $`\pi_{t,n}`$ be the probability that step $t$ makes the $n$-th query. It is the increase in the probability that the counter is at least $n$, so $`\sum_t\pi_{t,n}\le1`$. For K4c, $`\lVert\epsilon_{t,n}\rVert^2\le6\delta_n\pi_{t,n}`$, and the $T$ groups give the lemma with $s=n$. For K4d, its hypothesis at $k=1$ gives $`a\,\pi_{t,n}`$, and the groups add to $T\sqrt a$. For K1 and K3, let $`\alpha_{t,n}`$ be the probability that the input of such a step is also in the set at issue. The groups add to at most $`2\sqrt{T\sum\alpha_{t,n}}`$. So $\alpha$ is now summed input by input, and the bound $Te$ on its sum still holds. K2 follows from K1. ∎

**S6 (bounding $\eta$ in K4b).** Suppose that a step of $C$ makes some digest a target, so that an entry with that digest is now bad. This adds at most $Tp$ to $\eta$ if the digest is uniform and independent of $(A,H)$, as a fresh random string or a fresh closed answer is. If the target is the answer to an open call $H(x)$, and any other entry with that digest is bad, the attacker may have searched for one already. Then the step can add of order $T^2p$ if $x$ was known early, or $T^3p$ if $A$ chose $x$. So open answers should enter $\mathsf{Bad}$ through the database, with K4e tying them to it at the end. $\mathsf{Bad}$ must not read a response register during a round.

**S7 (using (W) and (F)).** While class $j$ is being queried, the following conditions apply.

- (i) The list of slots, their digests, their eligible sets and $G$ must be functions of the history, the inputs and the unqueried cells. A slot whose existence depends on a cell of class $j$, or on what lies below it, must always be listed.
- (ii) If cells of two classes are eligible for one slot, $\mathsf{CL}$ must include collisions between classes. The bound $12kTp$ covers these. The form of K4d with components needs the two classes to lie in one component.
- (iii) Any left-out cells, cells of $H'$ and honest values that $\mathsf{Bad}$ reads count toward $T$, both in (C) and in the sum over $z$. So $\mathsf{Bad}$ must not read a whole left-out row.
- (iv) Each class pays for collisions, for $z$ itself being queried, and for links: $a_j=12Tp+6\varepsilon_j+\gamma Tp$. Here $\varepsilon_j$ bounds the density of the values of a cell $z$ in class $j$ that make $g_z$ true. With disjoint eligible sets $\gamma$ is $13m$ for (W) and 24 for (F), and otherwise it is $m$ times as large. Looking up $\mathsf{Db}(x)$ at an input $x$ that the links lead to is not a pattern, and needs (L).
- (v) Links must go to strictly lower classes. Where they do not, use K4c, or only $\mathsf{CL}$ with K4e. In the registry design this affects trees whose inputs carry no level ($`H_{\mathrm{sn}}`$), the middle blocks of inputs over 192 bytes, and last blocks of equal length ($`H_{\mathrm{leaf}}`$ and $`H_{\mathrm{cm}}`$).

**Side conditions.**

1. The limit $T$ is enforced in every world, including intermediate ones. Each round records a refusal in a fresh bit, since adding only when the sum fits is not reversible.
2. There is one counter for all oracles. The number of queries to one of them is known only in expectation, and its database may hold up to $T$ entries. A wrapper that answers a query itself must still count it, as a query with the trivial character.
3. In K4e, winning and extraction are events on the registers and $\mathsf{Db}$, not on $H$, and the registers may select the $l$ pairs. If $C$ reads only part of a cell, use $\lVert(1-L)SL\rVert^2\le2q$ for each output block.
4. Left-out cells may be chosen adaptively by calls made at the start, but never by their own values. They need not be given to $A$. A constant that closed calls need at the start is itself closed, called and released.
5. Released points are served by a wrapper around $A$ that holds $H'$ on $\mathsf{Rel}$, since a classical step of $C$ cannot answer in superposition.
6. In K3a, an unopened key appears only as the first part of a closed call, and not in the rest of an input, a message, an open call, a Release or the order of the steps.
7. In K3b, the overlap term is at most $\sum_r\Pr[Z_r\text{ meets an earlier set}]$.
8. In (W) and (F), two slots may have the same digest and share eligible cells. In K3, the proof does not need $\mathsf{Rel}$ to grow, but the view must then hold $H'$ on every point that was ever released.

## K8. Conditions for (F\*) and for separate budgets

A use of (F\*) must respect the following.

- (a) For K4b, the $`P_\pi`$ must be diagonal in the history and the database.
- (b) Output bits beyond the digest may be left out, as public constants, and then no event may rely on their randomness. If the walk reads only the inputs of its entries, those bits can stay in the cell: apply K4a to the set of values with the given digest. If a cell is split into a link part and a root part, with costs $a_1$ and $a_2$, one query hits both classes, and $a_1+a_2$ becomes $(\sqrt{a_1}+\sqrt{a_2})^2$. For a cell cut down to its digest, K4e has $\lvert Y\rvert=1/p$.
- (c) A value that repeats, through equal children or a cycle, is resolved from the entries already found, and is not named again.
- (d) $`m^*=1`$ needs tags that are unique within the walk. If tags give only the level, $`m^*`$ is the largest number of values opened at one level.
- (e) Several walks from one root count as several roots, and roots held in registers count toward $T$.
- (f) The class of the roots needs its own $a$, which (U) gives only if $g_z$ reads one cell of that class. Defaults for missing links need (W).

With separate budgets, each party can be held to its own limit at no cost, since $C$'s count is in its history. When $`C^*`$ halts, all later rounds are dummies. The term $\sqrt{D_Cla}$ of S4 adds in amplitude, and $a$ may grow with $T$. So it can be reported separately only for the part of $a$ that does not depend on $T$.

## K9. Extensions, and a conjecture

**Smaller constants.** K4a holds for every vector, but in an actual run each compressed cell is orthogonal to $\phi$. Lemmas A to C of [the one-layer bounds](one-layer-fold-quantum.md) use this. The constant 6 becomes 3 in K4a, (U) and (L), or 4 for the off-diagonal part, and 12 becomes 6 in (C). For sequential queries it becomes 2, up to lower-order terms, which gives $2T^2e$ for search and $\frac{8}{9}T^3p$ for collisions. The proofs of (F) and (F\*) use only K4a and contractions, so there too 6 becomes 3. In (W), Lemma C(1) of that page takes the place of the bound for one slot, and 13 becomes $3(1+\sqrt{6Tp})^2$.

**Classical calls.** Honest provers and verifiers query classically, so they should not be charged like a Grover search. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) record classical and quantum queries together, and [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend their framework. Our bounds of this kind are Lemmas 3, 3C and 3′ of [the quantum tower theorem](tower-quantum-theorem.md), and Theorems 2 and 3′ of [the one-layer bounds](one-layer-fold-quantum.md). Some of their terms still mix the two budgets.

**Hidden points.** Lemma K3c of [the page on atomic runs](closing-atomic-runs.md) closes a whole computation that grows from fresh randomness, such as an honest prover's hash trees, in one pass. Lemma 7 of [the page on hiding commitments](../zero-knowledge/bijective-hash-hiding.md) extends K1 to $k$ points that must be hit together.

**Other notes.** Four other notes prove lemmas of these kinds, each in the form that its games need and in a Lean model of its own. The table gives the names that they use. Note 000001's bounds, like ours, fall with the attacker's depth.

| Lemma | Here | [Note 000001](../../../000001-threshold-ml-dsa/proofs/quantum-lift.md#4-the-rules) | [Note 000005](../../../000005-pq-voprf/writeup/app/qrom.tex) | Note 000006 ([oracles](../../../000006-faest/faest-v3-security/tex/qrom.tex), [ciphers](../../../000006-faest/faest-v3-security/tex/ideal-cipher.tex)) | [Note 000007](../../../000007-verified-ml-dsa/writeup/5-proofs.tex) |
|---|---|---|---|---|---|
| One-way to hiding | K1, K3 | Hide, Never shown | Hiding, Hidden points | Averaged one-way to hiding | `hide_split` |
| Search | K2 | Search | Search | Search with classical queries | |
| Adaptive reprogramming | K3b | Reprogram | Resampling | Resampling | `Quant.fresh` |
| Collisions | (C) | Collide | Search (`coll_list`) | Typed compressed-oracle bound | [`Quant/Q`](../../../000007-verified-ml-dsa/lean/common/Quant/Q/) |
| Reading linked values from the database | (L), (W), (F), K4e | Hash chain, Closed chain | Extraction | Typed compressed-oracle bound | |

**Ideal ciphers.** All these lemmas are for a random function, whereas BLAKE builds its compression function from a block cipher, which an attacker can also run backward. Suppose that a protocol uses only a *slice* of the cipher's inputs, of density at most $\nu$ under each key. Then a backward query rarely lands in the slice, unless it undoes a forward one. Lemmas 1 and 2 of [the short proof tower](../recursion/short-proof-tower.md) use this to replace the cipher on the slice by a random function, and to answer backward queries from the database. For $T$ queries, the two steps add at most $2T\sqrt\nu$ and $T\sqrt{32\nu}$ to an amplitude. This suggests the following.

**Conjecture.** Lemmas A to C of [the one-layer bounds](one-layer-fold-quantum.md) pass to the ideal-cipher model with these added terms, and the per-cell recursions in Section 3 of that page pass with the constant 6 of K4a.

## Lean

[The Lean development](../../lean/quantum-proofs/quantum-oracle-kit/README.md) proves K1 to K5, (U), (L), (C), (W), (F) and (F\*), with these constants and the classical forms, for runs given as trees of histories with the counter in superposition (`k1`, `k2`, `k3`, `k3a`, `k3b`, `k4a` to `k4e`, `k5`, `links_defaults`, `full_openings`, `walks`). It covers schedules that the attacker chooses (S1), the halting rule (S2), separate budgets (S4), the bounds with $\min(D,T)$ (S5), the evaluation of $\alpha$ and $\beta$ (`k3_views`), and K4d for events that follow links or walks (`links_in_run`, `walks_in_run`).

Registers are finite, and $T$ is the whole budget. The limits on depth and on Closes hold on every branch of the tree, cells of different widths are parts of one range, and the $`P_\pi`$ of (F\*) are diagonal. The classical forms are for a single range, and the links that an input names depend on the input alone. Where S4 mixes K4c with K4d, the challenger's rounds have a fixed width, and both counts are bounded on every branch that occurs. Zhandry's theorem in K6 is `few_points`, in [the folder of the lift](../../lean/quantum-proofs/one-run-lift/README.md). S3, S6, the reduction after K1, opened keys in K3a, derived strings in K3b, the move of closed calls to the start, the bound $\beta_r\le Te'$ for a classical list of queries, the combination of K3 with K4 and the smaller constants of K9 are argued on paper.
