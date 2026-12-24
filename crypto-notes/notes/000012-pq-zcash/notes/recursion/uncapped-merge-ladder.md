# Merging with no declared size or depth

In [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, [anyone can merge proofs of payments and take them apart again](../../goals.md#r26). This page continues [merging and cutting proofs](merging-cutting-proofs.md), the *base scheme*, which does so with hash-based proofs and no random oracle in any circuit. Each merge leaves a few digests in a public log, and the verifier derives every challenge from them. Anyone can *cut* part of a merge, leaving a digest in its place.

The base scheme's extractor wants the tree of merges to be small. So each merge declares its size and height, and the verifier caps them at 4,096 payments and 64 levels. The caps are a nuisance. Every merge spends some of the allowance, no cut gives any back, and anyone can declare the maximum and hand on a proof that cannot be merged again. Can we drop the declarations?

We can, with a better extractor. Proofs then declare no size or depth. The analysis still needs a bound $\Delta$ on how much is ever shown below one merge, but it can be so generous that a ledger gets it from limits on the size of a block and the length of the chain (Part III). A direct argument pays a factor $\Delta$ in extraction time. Our extractor repairs a failed step by climbing up to $g$ levels toward the root, and this *ladder* pays $\Delta^{1/g}$, times a factor that grows with $g$ (Theorem L).

For merges of two proofs and $\Delta=2^{40}$, our bound gives 111.9 bits, against 114.0 under the caps and 98.0 by the direct argument. These figures are for ideal oracles and 62-byte digests, whose collisions we assume to cost $2^{247.5}$. We also assume the errors of the wallet proofs, the proofs of payments that wallets make at the leaves of the tree of merges, and of the final proof that ends the merging. The price is that one field element per child grows from 16 bytes to 32. The attackers here are classical; [the bound for quantum attackers](../quantum-proofs/logged-pcd-quantum-bound.md) uses a different merge proof.

## The idea

A merge proof has a *slot* for each child. The witness of a slot is the child's *body*, its messages and Merkle openings, which the merger discards. We lay this witness out as a matrix $\Omega$, called the slot's *word*. After the prover has committed, the oracle picks a row $a$ and a column $a'$, and the prover puts the *evaluation* $y=a\Omega a'$ in the log.

The extractor runs the attacker once, and then reruns it from that challenge. Each rerun that shows the slot claims a new linear equation on $\Omega$. Some of the claims may be lies, and the extractor cannot check them, so it accepts a piece of $\Omega$ when two reruns agree with each other and with this first, *main* run. We call this a *blind read*. It *misses* if the main run told the truth and yet the word is not recovered. For about $5k/\alpha$ reruns on average, where $k$ is the number of entries in the word, misses are at most a share $\alpha$ of lies, up to a tiny error.

Lies should be rare, because a lie in a proof whose body we hold is *caught*: it takes an unlucky challenge or a collision. But one caught lie or one miss can deprive us of every body beneath it, and the attacker may then lie in all of those slots. If there are at most $\Delta$ of them, then on average, and apart from that error,

```math
\text{lies}\le\Delta\cdot(\text{caught}+\text{misses}),\qquad\text{misses}\le\alpha\cdot\text{lies}.
```

This circle shrinks if $`\alpha<1/\Delta`$, so the cost of a read grows in proportion to $\Delta$. Nor is $\Delta$ limited by the size of a block, since one proof can be shown many times under different cuts, each revealing another part of what lies below it. Two observations let us do better.

**A read is cheap when we know that the main run told the truth.** The extractor can then stop as soon as two reruns agree. If the attacker seldom tells the truth the wait is long, but the main run was just as seldom truthful, and the two effects cancel. So we can allow an enormous number of reruns, which makes misses very rare, and still use about two for each piece on average. We call this an *informed read*. To use it we need the body of the merge proof itself, which vouches for $y$, and that body lies in its parent's word.

**A failed read can be noticed and repaired from above.** We can test whether the bodies that we have read pass their checks. If they do not, we read the parent's word blindly. That gives us the body we need, and we try again with an informed read. If the parent's read fails too, we climb to the grandparent, and so on for up to $g$ rungs. The first success starts a chain of informed reads back down.

Among truthful slots, and apart from the very rare informed misses, the ladder fails only if $g$ blind reads miss in a row. A child is finished before its parent's challenges are drawn, so whether its read misses is settled by then, and the shares multiply. We now need only $`\alpha_1\cdots\alpha_g<1/\Delta`$. For $\Delta=2^{40}$, two rungs with shares near $2^{-20}$ do the work of one read with a share of $2^{-40}$.

More rungs are not always better. A read from above serves one descendant, and a slot has more descendants at each level down. For merges of two proofs and this $\Delta$, the balance falls at six or seven rungs.

## Part I. The setting and the tools

Our definitions and lemmas are close to the base scheme's, with some different letters and constants. We give them in a form that lets the ladder choose which reruns count and how bodies are obtained.

### 1. Merging and cutting

The wallet proofs are the *leaves* of the tree. A leaf proves knowledge of a witness for a relation $\mathrm{Rel}(x,\pi;\mathsf{wit})$, where $x$ is its statement and $\pi$ are its *ports*, values that it shares with its parent, off chain. The merge proofs are the *nodes*. A node takes other proofs into its slots, and proves that their bodies pass and that their ports meet a predicate.

A cut deletes everything below a slot. That slot is then *dead*, and vouches for nothing; other slots are *live*. A *final proof* replaces the bodies of the topmost proofs, and cannot be merged again. Merging, cutting and making the final proof need no secret and no state.

### 2. Proofs, objects and the verifier

**Hashes.** $G$ is a random oracle that no relation calls, with a label for each use. An answer $(\mathsf{gr},\mathsf{tag},\rho)$ holds *grinding* bits for a small proof of work, a $\lambda$-bit *link* and a challenge. A long challenge is expanded by further queries on $\mathsf{tag}$, whose answers count as part of the answer that drew $\mathsf{tag}$.

Commitments use a fixed hash $h$. The game $\mathsf{CR}$ asks for a collision of $h$, and $\mathsf{CR}'$ for a collision of $h$ truncated to the length of a digest. A game has *work factor* $W$ if each algorithm built below, with mean time $\tau$, wins it with probability at most $\tau/W$. The two games have work factors $W$ and $W'\le W$.

**Proofs.** A *type* fixes all parameters of a proof. It has $r$ rounds, with $b_i$ grinding bits in round $i$, and a committed table of $l$ columns, of which $t$ are opened. It fixes a test $\mathrm{ok}(\rho)$ on the challenges, a decision predicate $\mathrm{Dn}$, and for each slot $c$ a map $`\mathrm{Nat}_c`$ and the lists of types that the slot *admits*.

A proof's header $\mathsf{hd}$ holds its type and a *name* $`\mathsf{nm}_c`$ for each slot. Its *stub*, the part that stays in the log, holds a digest $d_i$ and clear data $`\mathsf{cl}_i`$ for each round. The challenges come from the queries

```math
q_1=(\mathsf{hd},d_1,\mathsf{cl}_1),\qquad q_i=(\mathsf{tag}_{i-1},d_i,\mathsf{cl}_i),\qquad G(q_i)=(\mathsf{gr}_i,\mathsf{tag}_i,\rho_i),
```

and the prover varies a nonce in $`\mathsf{cl}_i`$ until $`\mathsf{gr}_i`$ starts with $b_i$ zeros.

The proof's *record* is its type, its stub, $`\mathsf{tag}_r`$, the challenges that $\mathrm{Dn}$ reads, and a *native value* $`\mathsf{nv}_c`$ for each slot. The verifier computes that value outside the circuit, and it is the only way in which a child enters its parent's check. The *content* $\mathsf{Ct}$ of a node's slot is an admitted list $R$ of records that pass $\mathrm{ok}$. A leaf has one slot, numbered 0 and always live, whose content is $x$.

A body determines messages $\mu_1,\ldots,\mu_r$ and the columns $`\mathsf{sy}_p`$ at the $t$ positions $p\in\mathrm{Pos}(\rho)$. The first message holds the table's root and the ports $\pi(\mu_1)$. Write $`\mathsf{val}_i=(\mu_1,\ldots,\mu_i)`$. The check $\mathrm{Chk}(\text{record},\text{body})$ calls no oracle, and implies $`\mathrm{Dn}(\mathsf{cl},\rho,\mathsf{nv};\mathsf{val}_r;\mathsf{sy})=1`$.

**Hypotheses.** Soundness is round by round: cheating needs a challenge in a small *bad set* that was fixed before it was drawn. A *prefix* for slot $c$ is $`\mathsf{pre}_i=(\mathsf{hd},\mathsf{Ct},\Pi,\mathsf{val}_i,\mathsf{cl}_1,\ldots,\mathsf{cl}_i,\rho_1,\ldots,\rho_{i-1})`$, where $\Pi$ is a table in which some columns may be $\bot$. The pair $`(\mathsf{pre}_r,\rho_r)`$ is *accepting* if $\mathrm{ok}(\rho)$ holds, $\Pi$ has no $\bot$ on $\mathrm{Pos}(\rho)$, and $\mathrm{Dn}=1$ on those columns for some $\mathsf{nv}$ with $`\mathsf{nv}_c=\mathrm{Nat}_c(\mathsf{hd},\mathsf{Ct},\rho)`$. The other slots' native values are arbitrary, since those slots may be dead.

Each slot of each type has bad sets $`\mathcal{B}_i(\mathsf{pre}_i)`$ of density at most $\varepsilon_i$. They need not be efficiently computable, and nor need the maps $\Omega_c$ and $`\mathsf{wit}^*`$ below.

**(B) Bodies are binding.** Take two pairs of a record and a body, of one type, that pass $\mathrm{Chk}$. If $d_1,\ldots,d_i$ agree and $`\mathsf{val}_i`$ differs, they give a win of $\mathsf{CR}'$. If $\mu_1$ agrees and a column opened in both differs, they give a win of $\mathsf{CR}$.

**(N) Nodes are sound slot by slot.** Let $K$ be a finite field of characteristic 2. In some round $`i^\circ<r`$, the challenge holds a *point* $(a,a')$, uniform in $K^{k_1}\times K^{k_2}$ and independent of the rest. The next clear data hold an evaluation $y_c\in K$ for each slot. A word $\Omega\in K^{k_1\times k_2}$ has a *slice*, a would-be body, for each record $R_j$ of the content, at a place fixed by $(\mathsf{hd},c,R_j)$. The word *passes* if each slice passes $\mathrm{Chk}$ with its record. It is *valid* for ports $\pi$ if it passes and meets the slot's predicate $\varphi_c(\mathsf{hd},R,\pi,\Omega)$. There is a map $`\Omega_c(\mathsf{pre}_{i^\circ})`$ such that, if $`(\mathsf{pre}_r,\rho_r)`$ is accepting and no challenge is bad, then $\Omega_c$ is valid for $\pi(\mu_1)$ and $y_c=a\Omega_ca'$.

**(L) Leaves decode from columns.** The positions are split into $t$ strata, of sizes $l_1,\ldots,l_t$, and $\rho_r$ is one uniform position in each. A pair $(p,\Pi[p])$ is *clean* for $`\mathsf{pre}_r`$ if some accepting last challenge opens $p$. There are a map $`\mathsf{wit}^*(\mathsf{pre}_r)`$, integers $v>t$ and $e\ge0$, and an algorithm Dec that reads $`\mathsf{pre}_r`$ without $\Pi$, with this property. If $`(\mathsf{pre}_r,\rho_r)`$ is accepting and no challenge is bad, then $`\mathrm{Rel}(x,\pi(\mu_1);\mathsf{wit}^*)`$ holds, and Dec returns $`\mathsf{wit}^*`$ from any $v$ pairs at distinct positions, all but $e$ of them clean.

**The verifier.** An *object* holds a list of trees, whose roots are its *tops*. Each vertex is an *occurrence* of a proof: a type and a stub, with each slot marked live or dead. The object also holds public values, and either the bodies of the tops or a final proof.

The verifier rebuilds the records from the leaves up, testing the grinding bits and $\mathrm{ok}$. At a live slot it reads $x$, or rebuilds an admitted list $R$ from the children. It takes $`\mathsf{nm}_c`$ to be the link in $G(\mathsf{Ct})$, and computes $`\mathsf{nv}_c`$ by $`\mathrm{Nat}_c`$. At a dead slot it simply reads $`(\mathsf{nm}_c,\mathsf{nv}_c)`$. On the tops, the verifier or the final proof enforces $\mathrm{Chk}$ and a predicate $`\varphi_\top`$ of the public values, records and bodies. Nothing mentions a size or a height.

### 3. The experiment

We rewind the whole experiment, so we treat it as one probabilistic machine without input, called Main. It runs the attacker, the honest parties, a simulator, the verifier and the final proof's straight-line extractor. It ends with an ordered list of accepted objects.

Main draws randomness when it is first used. For a new query it draws $\mathsf{gr}$ first, and then the whole rest of the answer, as a table filled on demand. Let $T$ bound the time of every run, including this bookkeeping and the decoding and calls of $\mathrm{Chk}$ for one read or one Dec. Let $Q\le T$ bound the distinct queries to $G$.

The simulator may program $G$, but only at new queries $q_i$ of leaves. It programs whole answers, with links uniform given the past, and programs $q_i$ only if it programmed $`\mathsf{tag}_{i-1}`$. For each programmed $q_1$ that the verifier can accept, it holds a record and a body that pass. A record is *fresh* if its $q_1$ was not programmed.

A top is *open* if the bodies shown with its object, or extracted from the final proof, pass $\mathrm{Chk}$ and $`\varphi_\top`$. Let $`\kappa_{\mathrm{seal}}`$ be the probability that some top is not open.

A *clash* is a new link that equals an earlier one, or equals a field parsed as a link in this or an earlier query, the final proof's queries included. Each field costs a step, so a clash has probability $`\kappa_G\le1.5\,QT/2^\lambda`$. Main halts at a clash with an empty list. Hence each link that the verifier recomputes has one preimage, which was answered before any query that contains the link.

**What must be extracted.** An *item* $u=(q_1,c)$ is one slot of one proof. It is a *unit* if the proof is a node, and otherwise a leaf. It is *needed* if $c$ is live in a fresh occurrence with first query $q_1$, at or below an open top. Let $\mathrm{rec}(u)$ be the record of the first such occurrence. The *parent* of $u$ is $\top$ if that occurrence is a top, and otherwise the unit $u'$ in whose slot it lies. That occurrence also fixes the *place* of $u$ in its parent's list, which may hold a record twice. The slice of $u$ is always the one at that place.

That parent is needed too. Its name fixes one list of records, which holds $\mathrm{rec}(u)$ and was complete before the first query of $u'$. So the needed items form a forest, even when proofs are reused, and each child is finished before its parent begins.

The extractor's goal is an *explanation* of the run. This assigns ports $\pi(q_1)$ to the first query of each occurrence, and bodies that pass $\mathrm{Chk}$ and $`\varphi_\top`$ to the tops. To each live slot of a fresh occurrence it assigns a word valid for $\pi(q_1)$ or, at a leaf, a witness for $(x,\pi(q_1))$. Every slice, body of a top and simulated body must show the ports of its record's first query.

### 4. Forks

A *fork point* of round $i$ is the state $s$ of Main just after the grinding bits of a new, unprogrammed query $q_i$ have come out zero. Its links must lead back, within $s$, through fork points $`s_{i-1},\ldots,s_1`$ of the earlier rounds. The state includes the whole tables of earlier answers. A *draw* from $s$ replays Main up to $s$ and finishes it on fresh randomness, in time at most $T$.

A *site* is a pair $(s,c)$. A run through $s$ *occupies* it if $(q_1,c)$ is needed and its record has $q_i$ as its $i$-th query. A needed item occupies one site $(s_i,c)$ in each round, since its queries were answered in order, with zero grinding bits and without programming. The slot's content can be read from $s_1$, or else the site is never occupied.

For a weight $w\ge0$ fixed by the header and the slot, $Q_i[w]$ is the mean sum of $w$ over the round-$`i`$ sites of a run, occupied or not. Let $\bar\Delta\le T$ bound the number of needed items in every run.

**Lemma 1 (three ways of counting).**

(a) If $\chi\ge0$ is fixed by the header and the round, its mean sum over the fork points of a run is at most $Q\max2^{-b_i}\chi$.

(b) Let a loop repeat independent trials of mean cost $\tau$, on randomness of its own, until an event of probability $P>0$. If the loop is entered with probability $P'$, its mean cost is $\tau P'/P$.

(c) Let $Y(u)$ be a procedure on needed items that wins a game of work factor $W_0$ on the event $\mathrm{Win}(u)$, and let $w\le\bar w$. Then

```math
\mathbb{E}\sum_{u:\,\mathrm{Win}(u)}w\le\Big(\bar w\bar\Delta T+\mathbb{E}\sum_uw\cdot\mathrm{time}(Y(u))\Big)\Big/W_0.
```

*Proof.* (a) Given the past, a new query becomes a fork point with probability at most $2^{-b_i}$. (b) This is Wald's identity. (c) Run Main, pick one of $\bar\Delta$ indices into the list of needed items, and run $Y$ there with probability $w/\bar w$. This algorithm's success, and its time beyond $T$, are the two sums divided by $\bar w\bar\Delta$. ∎

Part (b) is the cancellation that we use throughout. If we wait for a rerun to meet a fixed event only when the main run met it, we pay at most one trial on average, however rare the event is.

### 5. Reading a word from one evaluation

Fix a site $(s,c)$ of round $i^\circ$, and an event $\mathrm{Lv}$, decided by the run, which implies that the site is occupied. A run *counts* if it lies in $\mathrm{Lv}$. Suppose that the main run counts, with point $`(a_0,a'_0)`$ and evaluation $`y_0=a_0\Omega a'_0`$. Along a line through that point, with direction $(U,U')$, the true evaluation is

```math
(a_0+\xi U)\,\Omega\,(a'_0+\xi U')=y_0+\xi\,(U\gamma+\gamma'U')+\xi^2\,U\Omega U',\qquad\gamma=\Omega a'_0,\quad\gamma'=a_0\Omega.
```

So lines with $U'=0$ reveal $\gamma$, lines with $U=0$ reveal $\gamma'$, and other lines then reveal $\Omega$. The blind read does these in three stages $\iota=1,2,3$, which have $k_1$, $k_2$ and $k_3=k=k_1k_2$ unknowns. Write $\mathrm{pw}(z)=(1,z,z^2,\ldots)$.

1. Stage $\iota$ takes $`N_\iota\ge k_\iota`$ distinct values $z\in K$. For each it takes the line with direction $(\mathrm{pw}(z),0)$, $(0,\mathrm{pw}(z))$ or $(\mathrm{pw}(z^{k_2}),\mathrm{pw}(z))$, according to the stage.
2. On each line it makes $`m_\iota\ge6`$ *trials*. A trial draws from $s$, with the point set uniformly on the line, until a run counts.
3. A trial at $\xi\ne0$ with evaluation $y$ *votes* for $(y-y_0)/\xi$ in the first two stages, and for $(y-y_0-\xi(U\gamma+\gamma'U'))/\xi^2$ in the third. The line's value is the first vote seen at two distinct $\xi$. If there is none, the line is erased.
4. The right values are those of a polynomial in $z$ whose coefficients are the unknowns. Reed–Solomon decoding to degree below $`k_\iota`$ recovers them.

The vote is the collinearity test of [Goyal, Richelson, Rosen and Vald](https://eprint.iacr.org/2014/586). It works because a rerun cannot tell where on the line the main run sits.

**Lemma 2 (the blind read).** Let $`\Omega^*`$ be a word or $\bot$, independent of the run after $s$ and of the trials. A run that counts is *true* if $`\Omega^*\ne\bot`$ and $`y_c=a\Omega^*a'`$, and otherwise *false*. With $`\beta_\iota=N_\iota/(N_\iota-k_\iota+1)`$, let

```math
\alpha\ge\sum_\iota\frac{0.84\,\beta_\iota}{m_\iota-2},\qquad\zeta=\sum_\iota\frac{\beta_\iota m_\iota(m_\iota-1)}{2|K|},\qquad n=1+\sum_\iota N_\iota m_\iota.
```

Then the blind read $B$ satisfies

```math
\Pr[\text{true},\ B\ne\Omega^*\mid s]\le\alpha\Pr[\text{false}\mid s]+\zeta,\qquad\mathbb{E}[1_{\mathrm{Lv}}\,\mathrm{time}(B)\mid s]\le nT.
```

*Proof.* The lines of one direction partition the points, and given its line the main run is distributed as a draw on that line. By Lemma 1(b) each direction costs $`m_\iota`$ draws. Decoding is one more $T$.

For the error it is enough to bound each stage, with the third given the right $\gamma$ and $\gamma'$. Fix a line, with a coordinate that does not depend on the main run. Let $p_1$ and $p_0$ be the probabilities that a draw on it is true and false. The $m$ trials are independent of the main run, which is true and at a given place $\xi_0$ with probability at most $1/|K|$. Let the line cost 0, 1 or 2 for a right, erased or wrong value, and nothing unless the main run is true.

A trial at $\xi\ne\xi_0$ whose evaluation is off by $\epsilon$ votes for the right value plus $\epsilon/(\xi-\xi_0)^\varrho$, where $\varrho=1,1,2$ by stage. So false trials at $\xi_1\ne\xi_2$ agree only if $\epsilon_1(\xi_2-\xi_0)^\varrho=\epsilon_2(\xi_1-\xi_0)^\varrho$. In characteristic 2 this is linear in $\xi_0^\varrho$, and it fails at $\xi_0=\xi_1$, so it holds for at most one $\xi_0$.

Let $J$ trials be true, and put $\bar m=\binom m2$. Given $J\le1$, the cost is at most 1 unless a false pair agrees, so its mean is at most $p_1+\bar m/|K|$. Given $J\ge2$, there is a cost only if two of the main run and the first two true trials share a place, or if a false pair agrees before the second true trial. Let $\pi(\xi)\le1/|K|$ be the probability that a draw sits at $\xi$ and is true. A true trial sits at $\xi$ with probability $\pi(\xi)/p_1$, so each of the three coincidences, jointly with a true main run, has probability $\sum_\xi\pi(\xi)^2/p_1\le1/|K|$. A given false pair comes that early with probability $6/((J+2)(J+1))\le1/2$. The mean is then at most $(6+\binom{m-2}{2})/|K|\le\bar m/|K|$.

It remains to see that few true trials and a true main run seldom go together. With $\vartheta=p_1/(p_1+p_0)$ and $o=(m-2)\vartheta$,

```math
p_1\Pr[J\le1]=p_0\,\vartheta(1-\vartheta)^{m-2}\big(1+(m-1)\vartheta\big)\le\frac{p_0}{m-2}\,o\,(1+o+\vartheta)\exp(-o-o\vartheta/2).
```

The factor after the fraction is at most $`o(1+o)\exp(-o)<0.84`$ for $o\ge1$, and at most $`o(1+1.25o)\exp(-o)<0.83`$ for $`o<1`$. Now average over lines. A stage decodes correctly if its costs sum to at most $`N_\iota-k_\iota`$, and Markov's inequality gives the factor $`\beta_\iota`$. ∎

### 6. Catching lies and filling leaves

Hypotheses (N) and (L) speak of a prover whose messages and table are fixed before each challenge. Our attacker sends only digests. We close the gap by letting independent reruns define what the digests stand for. A body in the main run then either agrees with those reruns or gives a collision.

Let $\mathrm{Out}(u)$ be any randomized procedure, with coins independent of the run, that takes a finished run and a needed item, and returns either a body that passes $\mathrm{Chk}$ with $\mathrm{rec}(u)$, or $\bot$. The item is *opened* if $\mathrm{Out}(u)\ne\bot$. Write $\mathrm{Op}[w]=\mathbb{E}\sum_uw\cdot\mathrm{time}(\mathrm{Out}(u))$. A *probe* of a site is a draw, followed by $\mathrm{Out}$ on fresh coins if the site is occupied. It is *useful* if it returns a body.

**References.** For the analysis, give every site its own infinite sequence of probes, independent of all else, and let $\mathrm{ref}(s,c)$ be $`\mathsf{val}_i`$ of the first useful one. Give each site of round 1 another sequence for each position $p$. Let $\Pi(s,c)[p]$ be the column at $p$ in the first useful probe that has $`\mathsf{val}_1=\mathrm{ref}(s,c)`$ and opens $p$. Either is $\bot$ if such a probe has probability 0. The *candidate* at $(s,c)$ is the prefix with messages $\mathrm{ref}(s,c)$ and table $\Pi(s_1,c)$, whose other parts are read from $s$.

An opened item is *caught* if it lies in one of three sets.

- $\mathsf{Dev}$: its body has $`\mathsf{val}_i\ne\mathrm{ref}(s_i,c)`$ for some $i$.
- $\mathsf{Col}$: its body has $`\mathsf{val}_1=\mathrm{ref}(s_1,c)`$, but an opened column differs from $\Pi(s_1,c)$.
- $\mathsf{Bad}$: some $\rho_i$ is bad for the candidate at $(s_i,c)$.

Otherwise its candidates are the prefixes of one accepting transcript, with the messages of $\mathrm{Out}(u)$ and no bad challenge, so (N) or (L) applies. The native value is the right one because $c$ is live in the occurrence that gave $\mathrm{rec}(u)$.

**Lemma 3 (few items are caught).** For weights $w\le\bar w$ fixed by the header and the slot,

```math
\mathbb{E}\sum_{\mathsf{Bad}}w\le\sum_iQ_i[w\varepsilon_i],
```

```math
\mathbb{E}\sum_{\mathsf{Dev}}w\le\frac{\bar w\bar\Delta T+T\sum_iQ_i[w]+\mathrm{Op}[(r+1)w]}{W'},\qquad\mathbb{E}\sum_{\mathsf{Col}}w\le\frac{\bar w\bar\Delta T+TQ_1[(l+1)w]+\mathrm{Op}[(t+2)w]}{W}.
```

*Proof.* The candidate is a function of $s$ and the sequences, and $\rho_i$ is uniform given both. That bounds $\mathsf{Bad}$.

For $\mathsf{Dev}$, use Lemma 1(c), where $Y$ computes $\mathrm{Out}(u)$ and then, if $u$ is opened, each $\mathrm{ref}(s_i,c)$. The two records share $q_1,\ldots,q_i$, so a difference wins $\mathsf{CR}'$ by (B). The loop at a site is entered with the probability of a useful probe, so it costs one probe. Over the sites of one round this sums to $TQ_i[w]+\mathrm{Op}[w]$.

For $\mathsf{Col}$, $Y$ computes $\mathrm{Out}(u)$ and $\mathrm{ref}(s_1,c)$ and, if they agree, $\Pi[p]$ for each opened $p$. In the loop for $p$ it runs $\mathrm{Out}$ only on draws that occupy the site and open $p$. For each first message $\mu$, that loop is entered with $\Pr[\mathrm{ref}=\mu]$ times the probability of the event that it awaits. Summed over $\mu$, it costs one draw, and $\mathrm{Out}$ if that draw opens $p$. There are $l$ positions and a draw opens $t$ of them. ∎

**Filling a leaf.** A leaf's body shows $t$ columns, and Dec needs $v$. The procedure Fill collects the rest from reruns of the last challenge. Put

```math
M=v-t+\Big\lfloor\frac{v}{t+1}\Big\rfloor,\qquad A=\frac{M}{e+1},\qquad\mathrm{St}(v')=\frac{(v'/t)^t}{l_1\cdots l_t}.
```

For an opened leaf with $`\mathsf{val}_r=\mu`$, Fill computes $\mathrm{ref}(s_r,0)$ and gives up unless it is $\mu$. It starts a table with the body's columns and takes $M$ *samples*, useful probes with $`\mathsf{val}_r=\mu`$. While the table has fewer than $v$ entries, each sample adds its first new position, if it has one. Then Fill runs Dec.

**Lemma 4 (leaves).** The mean number of opened leaves that are not caught, and for which Fill does not return $`\mathsf{wit}^*`$ of the last candidate, is at most $`Q_r[2\,\mathrm{St}(v)]+\mathbb{E}\sum_{\mathsf{Col}}A`$. All Fills together take mean time at most $TQ_r[M+2]+\mathrm{Op}[M+1]$. The sums are over leaves.

*Proof.* Let $`P_\mu`$ be the probability that a probe is useful with $`\mathsf{val}_r=\mu`$. Sampling for $\mu$ is entered with probability $`P_\mu\Pr[\mathrm{ref}=\mu]`$, so it costs at most $M$ probes in the sum over $\mu$. The reference costs one more, and Dec costs $T$.

If the leaf is not caught, its own columns are clean, and so are those of any sample that agrees with $\Pi(s_1,0)$. By (L), Fill can then fail in only two ways.

First, more than $\lfloor v/(t+1)\rfloor$ samples may *stall*, offering no new position to a table of size $`v'<v`$. By the inequality of means, a sample stalls with probability at most $`\mathrm{St}(v')/P_\mu`$. If $`P_\mu\ge2\,\mathrm{St}(v)`$, the mean number of stalls at size $v'$ is at most twice that. Since $`\sum_{v'<v}\mathrm{St}(v')\le\mathrm{St}(v)\,v/(t+1)`$, Markov's inequality bounds this failure by $`2\,\mathrm{St}(v)/P_\mu`$, a bound that is trivial for smaller $`P_\mu`$.

Second, more than $e$ samples may differ from $\Pi$. Given the sequences of round 1, let $`P^\circ_\mu`$ be the probability that a probe is useful, has $`\mathsf{val}_r=\mu`$ and differs from $\Pi$. Markov's inequality gives $`AP^\circ_\mu/P_\mu`$. Now multiply both bounds by the probability of entry. A leaf outside $\mathsf{Dev}$ has a $\mu$ that extends $\mathrm{ref}(s_1,0)$. Summed over the sites and over these $\mu$, the $`P^\circ_\mu`$ count $\mathsf{Col}$. ∎

### 7. From opened items to an explanation

The candidates tell us which word each unit ought to have. At a site of round $i^\circ$, let $`\Omega^*`$ be $\Omega_c$ of the candidate, provided that the reference is not $\bot$ and this word is valid for the candidate's ports. Otherwise let $`\Omega^*=\bot`$. A needed unit is true or false for $`\Omega^*`$ as in Lemma 2, and the false units are the lies of our opening count. We will use two facts.

1. An opened unit that is not caught is true, and its $`\Omega^*`$ is valid for the ports of $\mathrm{Out}(u)$. This is (N).
2. Suppose that there is no clash, all tops are open, and every needed item is opened and not caught. Suppose also that the extractor has read $`\Omega^*`$ at every needed unit, and that every Fill returns $`\mathsf{wit}^*`$. Then it holds an explanation, unless two passing bodies with the same $q_1$ show different ports. These may be slices, bodies of tops, simulated bodies or results of $\mathrm{Out}$, and by (B) such a pair wins $\mathsf{CR}'$.

So the task is to open every item without spending too long. The base scheme does it with one blind read per unit, and uses the declared sizes to choose each share $\alpha$.

## Part II. The ladder

### 8. The informed read

The informed read $I(m,H)$, for $m\ge6$ and $H\ge2$, is the blind read with early stopping. Its stages use $3k_1$, $3k_2$ and $2k$ lines, and it makes its draws one at a time.

- A line ends at the first vote seen at two distinct $\xi$.
- A line is erased by a trial at $\xi=0$ or at a repeated $\xi$, or after $m$ trials. It is also erased after $8H$ draws in the first two stages, or $H$ draws in the third.
- The read gives up if stage $\iota$ has more than $`k_\iota`$ erasures. Each stage decodes only up to half the distance of the code on its remaining lines, and the read gives up if that fails.

The limit $m$ on trials sets the share of misses, and can be huge. The limit $H$ on draws protects our running time in the rare case that we trust a main run that lied.

**Lemma A (the informed read).** Let $`\Omega^*`$, true and false be as in Lemma 2, and put

```math
\alpha^\circ=\frac{6.72}{m-2},\quad\eta=\frac{2.31}{H-1},\quad\psi=\frac{m^2}{|K|},\quad n^\circ=1+4k+6(k_1+k_2),\quad c^\circ=2k+24(k_1+k_2).
```

(a) $`\Pr[\text{true},\ I\ne\Omega^*\mid s]\le\alpha^\circ\Pr[\text{false}\mid s]+\eta+12\psi`$.

(b) Let the read be run on an event $\mathrm{En}\subseteq\mathrm{Lv}$ that is independent of its randomness. Then

```math
\mathbb{E}[1_{\mathrm{En}}\,\mathrm{time}(I)\mid s]\le T\Big(n^\circ+c^\circ H\big(\Pr[\mathrm{En},\ \text{false}\mid s]+6\psi\big)\Big).
```

The point is that $n^\circ$ does not depend on $m$.

*Proof.* (a) Give the third stage the right $\gamma$ and $\gamma'$, and fix a line, with $p_1$ and $p_0$ as in Lemma 2. Let $H'$ be its limit on draws. Make the draws first, and place the main run last. A true main run gets the right value unless one of four things happens. Each bound is on the probability that it happens and the main run is true.

- Fewer than two of the first $m$ trials are true: $`0.84\,p_0/(m-2)`$, as in Lemma 2.
- Fewer than two of the first $H'$ draws are true: $p_1(1-p_1)^{H'-1}(1+(H'-1)p_1)\le0.84/(H'-1)$.
- Two trials share a place, or one has the main run's: $(\binom m2+m)/|K|$.
- A false pair agrees: $\binom m2/|K|$. Only this can give a wrong value, at cost 2.

The third bound holds only jointly with a true main run, since an attacker may count at few places. A draw on the line counts with probability $p_1+p_0$, so a trial falls at any one place with probability at most $1/(|K|(p_1+p_0))$. Multiplied by the probability $p_1$ of a true main run, each coincidence has probability at most $1/|K|$.

A stage is right if its costs sum to at most $`k_\iota`$. Markov's inequality gives factors of 3, 3 and 2 for the three stages, and the sum is at most the stated bound.

(b) The read never makes more than $c^\circ H$ draws. From a true main run, and with the right $\gamma$ and $\gamma'$ in the third stage, a line ends by its second true trial. By Lemma 1(b) that costs two draws per direction, which with the decoding gives $n^\circ$. Each of the first two stages returns a wrong vector only if it has more than $`k_\iota/2`$ wrong values, and this happens with a true main run with probability at most $6\binom m2/|K|$. ∎

### 9. The ladder

Let a node have at most $f$ slots. Let an admitted list hold at most $L$ leaves, and node records with at most $F$ slots in all. For merges of two proofs, $f=F=2$.

**Chains.** A *chain* of length $j$ is a list $(u_1,\ldots,u_j)$ of needed units, each the parent of the one before. Its *route* $\theta$ says how to descend from the proof of $u_j$ to $u_1$: it lists the slot of each unit, and the place of each unit below $u_j$ in its parent's list. A node has at most $\nu_j=fF^{j-1}$ routes of length $j$, and we put $\nu_0=f$.

A run occupies the *routed site* $(s,\theta)$ if it has a chain with route $\theta$ whose highest record, $\mathrm{rec}(u_j)$, goes through the fork point $s$. A unit $u_1$ has at most one chain of each length, and a routed site is occupied by at most one chain.

Let $B_j$ and $I_j$ be the blind and informed reads of the word of $u_j$, made at the chain's routed site of round $i^\circ$. A rerun counts only if it occupies that routed site, so it must show the whole route down to $u_1$. Each read has its own randomness, which we think of as a tape attached to the routed site; probes use fresh tapes. The parameters depend only on the rung $j$, and we write $\alpha_j,\zeta_j,n_j$ for those of Lemma 2 and $m_j,H_j,\alpha^\circ_j,\eta_j,\psi_j$ for those of Lemma A, each large enough for every type of node and within the range of its lemma. Rung 0 stands for the last informed read $I_0$ below.

**The extractor.** For a needed unit $u_1$ and $j\le g$, the procedure $E_j$ tries to read a passing word at $u_j$.

1. Run $B_j$. If its word passes, return it.
2. Otherwise, try to get a body $`\mathrm{Out}_j`$ for $\mathrm{rec}(u_j)$. If the parent of $u_j$ is $\top$, take the top's body. If not, take the slice of $u_j$ from $`E_{j+1}`$, or $\bot$ if that returns $\bot$ or $j=g$.
3. If $`\mathrm{Out}_j\ne\bot`$, run $I_j$, and return its word if it passes. In all other cases return $\bot$.

Write $E(u_1)=E_1$. For any needed item $u$, let $\mathrm{Out}(u)$ be the top's body if its parent is $\top$, and otherwise its slice of $E(u')$ at its parent $u'$, or $\bot$ if there is none.

The extractor runs Main, then $E$ once at each needed unit, and Fill at each opened leaf. A word that passes need not be $`\Omega^*`$, so it makes one more informed read $I_0$ at the site of each opened unit, and outputs that word.

**The bound.** Outside a sum or maximum that ranges over types, $k_1$, $k_2$, $M$ and $A$ stand for their largest values. Let $Q^\circ$ be the mean number of fork points of nodes in round $i^\circ$. Let $\Lambda$ and $\Lambda_L$ be the mean sums, over the fork points of nodes and of leaves, of the charges

```math
\chi=\varepsilon_i+\frac{T}{W'}+[i=1]\,\frac{(l+1)T}{W},\qquad\chi_L=\varepsilon_i+\frac{T}{W'}+[i=1]\,\frac{(1+A)(l+1)T}{W}+[i=r]\,2\,\mathrm{St}(v),
```

each with its own type's parameters. A bracket is 1 if its condition holds and 0 otherwise. Lemma 1(a) bounds $Q^\circ$, $\Lambda$ and $\Lambda_L$.

Time spent opening an item is also time spent by the collision finders of Lemma 3, so it adds to the error. The rates, for units and for leaves, and the finders' fixed cost are

```math
c_N=\max_{\text{nodes}}\Big(\frac{r+1}{W'}+\frac{t+2}{W}\Big),\qquad c_L=\max_{\text{leaves}}\Big(\frac{r+1}{W'}+\frac{(1+A)(t+2)}{W}\Big),\qquad\delta=\frac{2\bar\Delta T}{W'}.
```

We account for time from the top rung down. Below, $X_j$ will bound the mean time of all reads at rung $j$, and $C_j$ that of the rungs above it. The number $V_j$ will bound how often rung $j$ trusts a main run that lied. For $j=g,\ldots,1$, put

```math
C_j=\sum_{i>j}X_i,\qquad V_j=\nu_j\Lambda+c_NC_j+\delta,\qquad X_j=T\Big(\nu_jQ^\circ(n_j+n^\circ)+c^\circ H_j\big(V_j+6\nu_jQ^\circ\psi_j\big)\Big).
```

Finally put $`C=\sum_{j\ge1}X_j`$ and $V_0=f\Lambda+Fc_NC+\delta$. The formula for $X_j$, with $n_0=0$, gives the time $X_0$ of the last reads, and $X_L=(M+1)LC+TQ_r[M+2]$, with $Q_r$ taken over leaves, is that of the Fills.

**Theorem L (extraction with no declared sizes).** Assume (B), (N), (L) and the work factors $W'\le W$. Suppose that in every run, at most $\Delta$ needed units lie at or below any one unit in the forest of parents. Let $\alpha_j+\alpha^\circ_j\le1$ for $1\le j\le g$, and let

```math
\Theta=\Delta\Big(\prod_{j=1}^{g}\alpha_j+\sum_{j=1}^{g}\alpha^\circ_j\prod_{i=1}^{j-1}\alpha_i\Big)<1,\qquad p=\frac{V_0+\sum_{j=1}^{g}\nu_jQ^\circ(\zeta_j+\eta_j+12\psi_j)}{1-\Theta}.
```

Then the extractor outputs its run of Main and takes mean time at most $T+C+X_0$ for words and ports, and $X_L$ more for witnesses. It explains the run except with probability at most

```math
\kappa=\kappa_{\mathrm{seal}}+\kappa_G+(1+\alpha^\circ_0\Delta)\,p+fQ^\circ(\eta_0+12\psi_0)+\frac{T+C+X_0}{W'}+Lc_LC+\Lambda_L+(1+A)\,\delta.
```

In the *plain form*, the extractor makes one blind read per unit, with $`\alpha\Delta<1`$, and uses its word both as its output and, if it passes, for opening children. The same bounds then hold with $\alpha^\circ_0=\eta_0=\psi_0=X_0=0$, with $C=fQ^\circ nT$, and with $p=(V_0+fQ^\circ\zeta)/(1-\alpha\Delta)$.

The plain form is the direct argument of our opening, and the base scheme's variant with no declared sizes. In the ladder, $\Theta$ takes the place of its $\alpha\Delta$.

*Proof.* **Time.** We go down from $j=g$. Computing $`\mathrm{Out}_j`$ calls only higher rungs, so its mean cost over all chains of length $j$ is at most $C_j$. Now repeat Section 6 with these chains as the items, routed sites as the sites, $`\mathrm{Out}_j`$ as the opening procedure, and references of their own. Lemma 3 shows that at most $V_j$ chains are caught on average. By (N), an opened chain that is not caught is true for the word $\Omega_c$ of its candidate.

Apply Lemma A(b) to that word, with $\mathrm{En}$ the event that the chain is opened, and Lemma 2 to the blind read. A run has at most $\nu_jQ^\circ$ routed sites of round $i^\circ$ on average, so rung $j$ costs at most $X_j$. All ladders together cost at most $C$.

Next apply Section 6 to $\mathrm{Out}$ itself. One ladder serves at most $F$ units and $L$ leaves below it, and Lemmas 3 and 4 use only the distribution of each single $\mathrm{Out}(u)$ with its run, so sharing does no harm. Thus at most $V_0$ units are caught on average. Lemma A(b) then gives $X_0$, and Lemma 4 gives $X_L$.

**Lies.** From here on we use only the references of $\mathrm{Out}$, with $`\Omega^*`$, true and false as in Section 7. Call a needed unit $u_1$ *lost* if $E(u_1)=\bot$ although every unit of its chain, up to length $g$ or to a top, is true. Let $p'$ be the mean number of caught units plus that of lost units, which is finite.

Take a false unit with no false unit above it. If it is opened, it is caught. If it is not, its parent is a unit, since tops are open, and that unit is lost. Every false unit lies at or below such a one, so the number $Z_0$ of false units has $\mathbb{E}Z_0\le\Delta p'$.

**Misses multiply.** Let $\Phi_i$ be the event that $u_i$ is true and $`B_i\ne\Omega^*`$. Let $\Phi^\circ_i$ be the same for $I_i$. A read's tape defines its result whether or not the read is run. Among chains of length $j$, let $Z_j$ count those with $\Phi_1,\ldots,\Phi_j$, and $Y_j$ those with $`\Phi_1,\ldots,\Phi_{j-1},\Phi^\circ_j`$.

At a true unit $`\Omega^*`$ passes, so a word that fails is a miss. Follow a lost unit's ladder up to the first rung $j$ with $`\mathrm{Out}_j\ne\bot`$. The blind reads below it missed, and so did $I_j$. If there is no such rung, all $g$ blind reads missed. Hence at most $Z_g+\sum_jY_j$ units are lost. We claim that

```math
\mathbb{E}Z_j\le\alpha_j\,\mathbb{E}Z_{j-1}+\nu_jQ^\circ\zeta_j,\qquad\mathbb{E}Y_j\le\alpha^\circ_j\,\mathbb{E}Z_{j-1}+\nu_jQ^\circ(\eta_j+12\psi_j).
```

For $j=1$ these are Lemmas 2 and A(a), summed over sites. For $j>1$, fix a routed site $(s,\theta)$ of round $i^\circ$. Along $\theta$, the names in $s$ fix the records of $`u_{j-1},\ldots,u_1`$, whose fork points, challenges and evaluations all lie within $s$. So on runs that occupy $(s,\theta)$, whether $`\Phi_1,\ldots,\Phi_{j-1}`$ hold is a function of $s$, the references and the lower tapes. Read along $\theta$, that function is defined on all runs through $s$. Given $s$, it is independent of the rest of the run and of the tapes at $(s,\theta)$.

We may therefore condition on it and apply the two lemmas at $(s,\theta)$, bounding the probability of a false run by that of a run that occupies the routed site. Each occupied routed site at which $`\Phi_1,\ldots,\Phi_{j-1}`$ hold extends a different chain counted by $`Z_{j-1}`$. This proves the claim, and it is why a rerun must show the whole route to count.

Unroll the claim. Since $\alpha_j+\alpha^\circ_j\le1$, each additive term is counted with total weight at most 1. So $p'\le V_0+\Theta p'+\sum_j\nu_jQ^\circ(\zeta_j+\eta_j+12\psi_j)$, that is, $p'\le p$.

**The explanation.** If no unit is caught or lost, then none is false and every needed item is opened. By Lemma A(a), the last reads miss at most $\alpha^\circ_0\Delta p+fQ^\circ(\eta_0+12\psi_0)$ times on average. Lemmas 3 and 4, with weight $1+A$ on $\mathsf{Col}$, bound the caught leaves and failed Fills by the last three terms of $\kappa$. Two sets of ports under one $q_1$ win $\mathsf{CR}'$ in mean time $T+C+X_0$. In every other case with no clash and all tops open, Section 7 gives an explanation.

**The plain form.** Call a unit lost if it is true and its read misses $`\Omega^*`$. Then $\mathbb{E}Z_0\le\Delta p'$ as before, and Lemma 2 gives $p'\le V_0+\alpha\Delta p'+fQ^\circ\zeta$. ∎

**Choosing the rungs.** Rung $j$ has $\nu_j$ routes per fork point, and a blind read costs about $5k/\alpha_j$ draws. We make all rungs equally expensive by taking $\alpha_j=\nu_j/x$, with $`x^g=5\Delta\prod_{j\ge1}\nu_j`$ and $g$ small enough that $\alpha_g\le1/2$. The blind reads then contribute $1/5$ to $\Theta$, and $`m_j\approx220\,g\Delta\prod_{i<j}\alpha_i`$ makes the informed reads contribute about 0.03. For $f=F$, the blind reads take about

```math
5k\,g\,F^{(g+1)/2}\,(5\Delta)^{1/g}
```

draws per fork point. With $f=F=2$, $\Delta=2^{40}$ and seven rungs, the shares run from $1/529$ at the bottom to $1/8$ at the top. For the words of Section 10 that is $2^{28.7}$ draws, against $2^{56.9}$ in the plain form with $\alpha\Delta=0.9$.

The limits $H_j$ trade time against error. For any $\sigma_j>0$, taking $H_j\approx\sigma_j\nu_jQ^\circ/V_j$, if that is large, adds about $c^\circ\sigma_j$ draws per routed site, and about $`2.31\,V_j/\sigma_j`$ to the numerator of $p$. So the extractor must be given bounds on $Q^\circ$ and $V_j$, as well as on $\Delta$. Its running time, and not just its error, rests on the work factors.

A reduction will go on to use what was extracted, and it pays for the extractor's time again.

**Corollary 1 (using the witnesses).** Let $\mathrm{Win}$ be a set of pairs of a run and an explanation. Take two games that need no instance, such as finding a collision of a fixed hash, with work factors $W_P$ and $W_R$. Take two deterministic algorithms of time $\tau_B$, and suppose that on each pair in $\mathrm{Win}$, either the first wins the first game from the run and the ports, or the second wins the second from the whole pair. Then the extractor fails or lands in $\mathrm{Win}$ with probability at most

```math
\kappa+\frac{T+C+X_0+\tau_B}{W_P}+\frac{T+C+X_0+X_L+\tau_B}{W_R}.
```

*Proof.* Run the extractor, without its Fills in the first case, and then the algorithm. ∎

A bound on theft needs more than this, because in a rerun the attacker may corrupt a key that stays secret in the main run.

### 10. What the bound gives

[We evaluate](../../code/recursion/uncapped-merge-ladder/ladder_bits.py) Theorem L and Corollary 1 for the proofs of the base scheme, in setting 4 of its Section 6. Digests have 62 bytes, round $i^\circ=2$ has $b_2=18$ grinding bits, and a slot holds one node or a payment of $L=3$ leaves. The witnesses are searched for collisions of the truncated hash, with $W_R=W'=2^{247.5}$ and $W=2^{255}$, and there is no game on ports alone. Words are $64\times182$ matrices over $`K=\mathbb{F}_{2^{256}}`$, in the plain form too.

Each figure is $\log_2T$, to the nearest tenth, where the bound reaches $1/2$ with $Q=T$. The errors of the leaves and the final proof come from [the base scheme's instance](merging-cutting-proofs-instance.md), which derives them for that scheme's wording of (L), given its Assumption P on the spend's constraints. Here we assume them.

| Bits, for ideal oracles | Nodes of up to two slots | Nodes of up to four slots |
| --- | --: | --: |
| Base scheme: 4,096 payments, 64 levels, 16-byte evaluations | 114.0 | 113.7 |
| Ladder, $\Delta=2^{13}$ | 114.0 | 112.9 |
| Ladder, $\Delta=2^{26}$ | 112.9 | 111.4 |
| Ladder, $\Delta=2^{40}$ | 111.9 | 110.0 |
| Ladder, $\Delta=2^{64}$ | 110.6 | 108.2 |
| Plain form, $\Delta=2^{13}$ | 111.5 | 110.9 |
| Plain form, $\Delta=2^{26}$ | 105.0 | 104.5 |
| Plain form, $\Delta=2^{40}$ | 98.0 | 97.5 |

The main terms grow as $QT$, so doubling the number of draws costs half a bit. The plain form pays that for every doubling of $\Delta$. The ladder adds rungs instead: with two slots it goes from three rungs to eight, and loses 3.4 bits over 51 doublings. Wider nodes cost it more, because they have more routes.

Not far beyond $\Delta=2^{64}$ the field becomes the limit, and at $2^{80}$ our choice of parameters gives about 90 bits. The cause is the term $Q^\circ\psi_1=Q^\circ m_1^2/|K|$, in which $m_1$ grows with $\Delta$. The same term rules out the base scheme's 128-bit field: at $\Delta=2^{40}$, $m_1$ is about $2^{50}$ and $Q^\circ$ about $2^{94}$.

As in the base scheme, the extractor is slow. At the table's values of $T$ for the ladder and the plain form, our bound on its mean time is about $2^{235}$ for words and ports, and $2^{246}$ with the witnesses, about two bits below the $2^{248}$ of a birthday search on a digest. So at these values Corollary 1 says nothing about a game whose work factor is below the matching time.

**A merge proof with 32-byte evaluations.** Only the evaluation needs the larger field. The rest of the six-round merge proof, in Section 4 of [the base scheme](merging-cutting-proofs.md), can stay over $`\mathbb{F}_{2^{128}}`$. We use that section's letters, except that $K$ is now the larger field and our $y_c$ is its $\omega$. Only the point $(a,a')$ moves to $K$. All other challenges and weights stay in the sets from which that section draws them.

There the prover sends a polynomial $P'$ whose values are the entries of $\Omega a'$. It is linear in the committed rows, with weights $U'$, and it joins the proof's sumcheck under a challenge $\xi_3$. Write $`K=\mathbb{F}_{2^{128}}[\beta]`$, pack the word by 256 bits, which halves $k_2$, and draw $(a,a')$ over $K$. Then $`U'=U'_0+\beta U'_1`$ and $`P'=P'_0+\beta P'_1`$, with all four parts over the smaller field. The prover sends both parts of $P'$, each of degree below $k_1$, and the verifier draws a second challenge $`\xi'_3\in\mathbb{F}_{2^{128}}`$ beside $\xi_3$. Three checks change:

- The test of $y_c$ in check (1) becomes $`\sum a_{\pi_1}(P'_0+\beta P'_1)(\pi_1)=y_c`$, which is two linear equations over $`\mathbb{F}_{2^{128}}`$.
- Check (2) becomes $`\sum_{\Pi_2}P_2=(P_1+\xi_3P'_0+\xi'_3P'_1)(\xi_1)`$.
- Check (3), like the definition of $P_2$, uses the weights $`U+\xi_3U'_0+\xi'_3U'_1`$.

**Proposition (32-byte evaluations).** Theorem 2 of the base scheme holds for this merge proof, with the same round errors as there, those of $`\mathbb{F}_{2^{128}}`$.

*Proof.* Suppose that an equation of the slot, or $y_c$, is false. As in that proof, off the earlier bad sets, check (1) forces one of $P_1$, $`P'_0`$ and $`P'_1`$ to differ from its honest value. The right side of check (2) then differs from its honest value by a polynomial in $`(\xi_1,\xi_3,\xi'_3)`$. It is nonzero, because the three parts multiply $1$, $\xi_3$ and $`\xi'_3`$. The parts of $P'$ contribute total degree at most $k_1$, so the degree is still at most that of $P_1$, namely $(\bar d+1)(k_1-1)$, or 315 at our parameters. So round 3 keeps its error, and off its bad set $P_2$ is not the honest polynomial. The later rounds use only that the weights are fixed by then, and their analysis is unchanged. ∎

We encode both parts of $P'$ as Theorem 3(ii) of the base scheme asks, and the changed checks are still linear. So that theorem applies as before, and (N) holds for slots laid out by its part (i).

The eight-round merge proof with four slots, in Part 5 of [the instance](merging-cutting-proofs-instance.md), has the same first four rounds and takes the same change. The second part of $P'$ has 64 coefficients of 16 bytes, so the body grows by 1 kB per slot. Hashing it costs the parent 7.5 calls per slot, which is 1 to 2% of the check. The log grows by 16 bytes per slot.

For the merge proof to nest, a slot must have room for these calls. [We tally them](../../code/recursion/uncapped-merge-ladder/layouts.py) for every layout. The largest layouts of the base scheme, whose words our figures use, fit 1,776 calls, and a child now uses at most 1,606 with two slots, or 1,766 with four. For a merge of two nodes, the base scheme's tighter layout would need 1,524 calls but fits only 1,520. Adding a single block of 64 calls lets it contain children of its own layout once more, requiring 1,560 of the 1,584 calls then available. Without that block, the only two-slot children that fit the tighter layout are merges of two payments, which need 1,515 calls. A tree that merges in pairs must then use the larger layout at every level from the third up.

## Part III. A ledger without declared sizes

A ledger's own limits supply $\Delta$. Let a block show at most $2^{14}$ slots of nodes, and let the experiment's objects be at most $2^{32}$ blocks of one chain. Then there are at most $\Delta=2^{46}$ needed units in all. This limit is on what a block shows, so unlike a declared size, it is relieved by a cut.

Apply this to the payments of [the base scheme's prototype](merging-cutting-proofs.md#the-prototype), with 32-byte evaluations, no fields for size or height, nodes of up to four slots, and $b_2=20$. For these parameters, and otherwise as in Section 10, Theorem L gives 110.5 bits, or 97 if the error is to be $2^{-20}$. With 56-byte digests it would give 98.9, and with 62 bytes and at most two slots, 112.4. These figures are for ideal oracles, and reading real challenge hashes as such is [a further assumption](../systems/hash-modes.md).

These payments are merged with the queries in Part 6 of [the instance](merging-cutting-proofs-instance.md), less their sizes and heights. Theorem L carries over to that format, with clashes and programming as in Lemma S6 there. The first query still holds each slot's type, and the proof of that lemma gives what Sections 3 and 4 use: each link and name has one preimage, asked earlier, and a node's fork points are at its outer queries only.

By [our count](../../code/recursion/uncapped-merge-ladder/layouts.py), a node with one, two or four slots leaves 421, 453 or 645 bytes in the log, against 405, 421 and 581 in the base scheme. The table gives on-chain bytes per payment, with no cuts and 910 payments sharing one final proof. A payment has two inputs, a payee and change, no memo, and two lookups in the history of spent coins. It has one or two *seats* for signers, each with a leaf of its own. [The prototype](../../code/recursion/oracle-free-merging) of the base scheme also runs this variant, with two seats, and [its blocks](../../code/recursion/oracle-free-merging/tests/bench_unsized.out) have the sizes that we count.

| Shape of the merges | One seat | Two seats | Base scheme, two seats |
| --- | --: | --: | --: |
| Pairs | 1,506 | 1,754 | 1,720 |
| Fours | 1,269 | 1,517 | 1,495 |

So dropping the declarations costs 22 to 34 bytes per payment. For Tachyon [we estimate](../../conventions.md#tachyons-sizes) 0.77 kB for a merged payment of this shape.

Merging takes 6% longer than in the base scheme in fours. It takes 16% longer in pairs, where there are three times as many merges and the prototype uses the larger layout from the third level up, for a quarter of them. Both figures include the two extra grinding bits in round 2, which raise the bound for four slots from 109.6 to 110.5 bits. Verifying the log takes 0.77 ms per payment in pairs and 0.65 ms in fours, about as in the base scheme. One payment lifted again and again [reaches depth 16,383](../../code/recursion/oracle-free-merging/tests/deep.out), just under the limit on slots, and its block of 6.9 MB is accepted.

The base scheme's other costs remain. The log and the verifier's time are linear in the number of merges shown, the shape of the tree is visible, and a cut cannot empty a top under a final proof. Junk merges can also fill a block's $2^{14}$ slots. A cut removes those beside a payment, but not those stacked above it. So anyone can still hand on a proof that cannot be merged again without dropping payments, though this now takes up to $2^{12}$ four-slot merges, about ten minutes on one core.

Two questions are open.

**Question T (counts by type).** Theorem L takes each count at its maximum over types, so one four-slot type is charged as if every level could have four slots. Does the theorem hold with its counts taken type by type?

**Question C (the ledger).** For the base scheme's payments, [we conjecture](merging-cutting-proofs.md#the-prototypes-ledger) that payments balance, no value is created and no coin is spent twice. Does this hold without its caps, for $\Delta\le2^{46}$?
