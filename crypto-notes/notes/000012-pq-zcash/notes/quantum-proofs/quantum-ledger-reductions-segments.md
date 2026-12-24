# Supplement: rewinding by segments, parallel queries, and the numbers

This page continues [our quantum reductions for a shielded ledger without recursion](quantum-ledger-reductions.md), which we call the main page. Those reductions turn an attacker on the ledger into programs that attack a hash, and the programs are far slower than the attacker. A slow reduction is paid for in bytes, because the digests must be wide enough to withstand the slow programs. How fast can we make them, and what is the bound then worth?

Section S1 gives the reduction a *clock*, so that it can rewind one segment of the run at a time. On a machine that can address the run's steps in superposition, this cuts the slowdown of the reduction's basic test from about $q$ to about $\sqrt{q}$, when the number $q$ of queries is large. Section S2 treats an attacker whose queries come in $D_q$ parallel layers, and replaces $q^2$ by $qD_q$ in the main terms. Section S3 bounds what a quantum program can do against a truncated random function, and puts such ideal values in for the hash. With the clock, the bound then reaches 1/2 near $2^{55}$ queries at the ledger's original sizes, and near $2^{63}$ if its proofs are given smaller soundness errors. These figures count the honest work of making and checking payments. Wallets' scans, on a large enough network, lower them or make the bound vacuous, and so does mining, unless the proof of work is ideal too, miners draw a fresh random nonce for each try and publish only a try that wins, and the rule on difficulty bounds the blocks that they can be led to find.

The second half supplies details for the main page: another way to fix a transaction's history (S6), the circuits and bytes of the changed ledgers (S7), the assumptions in one place (S8), and wider parameter sets (S9).

Unless a section says otherwise, the notation is the main page's, and so are sections and results whose numbers have no S. The other S sections are in the supplements on [options](quantum-ledger-reductions-options.md) (S4, S5, S10–S12), [set W](quantum-ledger-reductions-set.md) (S13–S16, S20, S21) and [memos](quantum-ledger-reductions-memos.md) (S17–S19).

## The setting in brief

**The ledger.** In [the flat ledger](../systems/flat-ledger-theorems.md), a transaction comes with a *wallet proof* of $r$ rounds, whose *type* fixes the circuit. The proof takes its challenges from a random oracle $G$. It commits under a fixed hash $h$, which is TurboSHAKE256, a sponge on twelve rounds of Keccak by [Bertoni et al.](https://eprint.iacr.org/2023/342) Only the proof's digests, the *stub*, stay on chain. A *block proof*, made with a second oracle $G'$, shows that the rest, the *proof body*, exists. In round $i$ the prover must *grind* for an answer with $b_i$ zero bits. A *round error* is the soundness error of one round after grinding, and is $\hat{\varepsilon}$ for wallet proofs and $\epsilon$ for block proofs. The attacker is a quantum program that makes $q$ superposed queries to each oracle, and the chain holds at most $N$ transactions.

The main page changes this ledger in two ways, so that a transaction is true or false by itself, given its history. The *ledger with pins* adds statistically binding commitments to the proof body. The *ledger with a searched key* adds an encryption of the short part of the witness. The sender's computer knows the key, and the reduction finds it by a Grover search.

**Reading the oracles.** The reduction keeps the answer at a *point* $z$, which holds a challenge, in a register $`\mathsf{C}_z`$ called its *cell*. It keeps the oracles' digests, called *names*, in [Zhandry's](https://eprint.iacr.org/2018/276) compressed database $\mathsf{D}$ of the queries made. A name takes any one value with probability $p_0=2^{-256}$. Each call declares a *place*, and a *lookup* finds the call that has a given name at a given place. A *reading* is a sequence of lookups, at most $\Gamma$ of them at any one place. The reading Rd starts from the history digest $zid$ in a statement and recovers the history $Z$, and $M_Z$ is the projector on this outcome. In the same way Pf reads a block proof, and Bd runs that proof's *reader* to recover the proof bodies.

**Rewinding.** A *site* $\mathsf{s}=(z,Z)$ is a point with a value of its reading, and the projector $`\Pi_{\mathsf{s}}`$ says that a proof using it is accepted. The site's *filter* $`\Phi_{\mathsf{s}}`$ measures luck. Roughly, it is near 1 on states whose probability of being accepted again, with the challenge redrawn, is well below a threshold $`\tau_{\mathsf{s}}`$. The projector $\bar{P}$ does the redrawing, in one of many *frames*, which are moments to rewind to. The procedure *Test* measures a filter by a sequence of Grover-like rotations, called *turns*. A second use of Test, the *read* $`E_{\lambda}`$, detects a valid secret inside the proof. Here the *label* $\lambda$ specifies a transaction, its proof's first message and its history.

The *energy* is the sum of the read and the filters, the latter with weights $`\gamma_{\mathsf{s}}`$. False transactions have little energy, unless the *entry games* of Lemma 7 succeed against $h$. From a state of low energy, *Fill* collects the proof's columns by rewinding, and *Find* turns them into a collision. Theorem Q puts this together using the read, and Theorem D using the search. Their bounds contain $\mathrm{Col}$, the probability that one of our programs finds a collision, and $\mathrm{Clp}$, its *gap* in [Unruh's](https://eprint.iacr.org/2015/361) collapsing game. The gap is its advantage in telling whether a register of preimages has been measured. The resulting safety theorems are A1 for pins and A2 for the key, and Theorem E carries A2 to our main parameter set, W.

As on the main page, running times are estimates made by counting steps. [The main page's Lean proofs](../../lean/quantum-proofs/quantum-ledger-reductions/) include Lemmas S1.1 to S1.4, the effects of Lemma S1.5, Lemmas S2.1 and S2.2, bounds of the form of Lemma Y, and the bound of Claim (many sessions) with its hybrid step, all as inequalities between explicit operators. They take Bad in Lemma S1.3 to be a predicate, and do not model time.

## S1. A clock

### The idea

In Section 4, every turn of Test rewinds the run to one frame, tests the cell there and runs forward again. A threshold small enough to give a useful bound takes about $q$ turns, so a single Test costs about $q$ whole runs. Nearly all of that time is spent traveling.

Instead, let the reduction stay where it is. We add a register, the clock, which says how far the run has been rewound, and we put it in a superposition of times. A turn moves the clock by one segment, forward or backward, and tests the frames in that segment. This is a quantum walk on a line. For the simplest case, take a run of $q$ steps, with one query in each and no grinding, and cut it into about $\sqrt{q}$ segments. Test still takes about $q$ turns, but each now costs about $\sqrt{q}$ steps in place of $q$.

Why does such a short stride suffice? To show that luck is rare, Lemma 3 splits the accepted state by the query that touched the cell. On the line, each piece enters at the time of its query and must be carried to the end, like a current along a wire, and we pay for the square of the current in each segment. That square is the weight of the part of the state in which the point has been touched so far. An attacker can touch few points, so these weights sum to about $q$ at most. With $\mathsf{v}$ segments, the walk then needs about $\mathsf{v}\sqrt{q}$ turns, which together are as long as $\sqrt{q}$ runs.

The construction follows Lemma 10 of [the quantum bound for logged proofs](logged-pcd-quantum-bound.md). We build a new filter and a new read, and prove for them the few properties that Section 4 uses. The letters $\mathcal{J},\mathcal{S},\mathcal{X},\mathcal{Y},\pi,\mathsf{g},\mathsf{k},\mathsf{l},\mathsf{v},\mathsf{x}$ are local to this section.

### The run and the machine

We allow layers of $\mathsf{k}$ parallel queries on a fixed schedule, as in Section S2. The model of Section 2 is the case $\mathsf{k}=1$, $D_q=q$. Since deciding acceptance can take long, we make that part of the line too. So the run has a head, in which the parties act, and a tail, which computes the verdict.

**The head** has $T_A$ steps, and holds all parties and the validator's queries. A step begins with a layer of challenge queries to the oracle of our set $\mathcal{P}$ of points, diagonal in all their addresses. The layer of step $t$ asks at most $`k_t\le\mathsf{k}`$ points of $\mathcal{P}$, a number that is fixed in advance. Then come $\mathsf{k}$ name queries to that oracle, $\mathsf{k}$ queries to the other oracle, and a unitary on the workspace $\mathsf{A}$ with $\mathsf{k}$ parallel calls of $h$. The challenge layer has one *flag*, which is set if its queries are classical, and its addresses are then logged. Step $t$ and all later steps are diagonal in its flag and logged addresses. An idle layer asks no point and counts as classical. On the final state $\varphi$, at most $D_q$ flags are unset, the $k_t$ of these steps sum to at most $q\le\mathsf{k}T_A$, and at most $q_c$ classical queries ask points of $\mathcal{P}$.

For an operator $Y$, we write $Y^{(t)}$ for rewinding to just after step $t$, applying $Y$ and running forward again. The projector $P$ says that $`\mathsf{C}_z`$ is still in its starting state $|+\rangle$. Since the challenge queries come first in a step, $M_Z^{(t-1)}$ commutes with both $P^{(t-1)}$ and $P^{(t)}$. The projectors of Section 3 are now indexed by steps.

- $`\mathsf{N}_t`$ says that no classical query up to step $t$ asks $z$, and $\mathsf{N}$ that none ever does. Thus $`\mathsf{F}_t=\mathsf{N}_{t-1}-\mathsf{N}_t`$ says that step $t$ holds the first.
- $`X_t=1-P^{(t)}\mathsf{N}_t`$ says that $z$ has been touched at time $t$.
- $`\mathsf{Q}_t`$ says that step $t$ has an unset flag, and is among the first $D_q$ such steps.
- $I_t=[\text{step }t\text{ has an unset flag and asks }z]^{(t-1)}$.

By Lemma 1, one step barely moves the reading:

```math
\sum_Z\lVert(M_Z^{(t)}-M_Z^{(t-1)})v\rVert^2\le\bar{p}\,\lVert v\rVert^2,\qquad\bar{p}=64\,\mathsf{k}^2\Gamma p_0.
```

If $Z$ is as in Lemma S2.1, and a step has one layer of name queries for each oracle, we may take $`\bar{p}=160\,\mathsf{Lk}\Gamma p_0`$ instead.

The projector $`\mathsf{X}_z`$ says that the output shows $z$. It shows at most $\bar{r}$ points in all, and at most $N$ of each round, or $N_0$ if $`\mathsf{X}_z`$ also asks for one of the $N_0$ candidates of Section 4. Let $b_i$ be the least number of grinding bits that any type has in round $i$. We assume that $b_i\ge 3$, and that the types' sets of grinding bits are nested. The projector $\mathsf{Z}$ says that all $`b_{\mathsf{s}}`$ grinding bits of a site are zero, and $`\mathsf{Z}_z\succeq\mathsf{Z}`$ says so of the common $b_i$.

**The tail** is a reversible classical circuit of $T_V$ steps. It reads $\mathsf{A}$, $\mathsf{D}$, the challenge cells and the *controls*, and changes none of them. The controls are the registers that hold the site, the messages $\mu$ and the label, and they do not include Fill's table. From clean ancillas, the tail writes the bit $`\Pi_{\mathsf{s}}`$ and any other function of the basis state that we need. It makes no name query, and its reads of cells do not count as queries. The whole line has $T=T_A+T_V$ steps.

Let $T_0$ bound the time to compute and erase two small tests: $\bar{P}$ on one cell, and the read's test of validity. The second is short (Section S7), given an index of $Z$ that is written once, together with $\lambda$.

The gain needs a machine on which different branches of a superposition can execute different steps at once.

**(M)** One unitary, Step, is controlled by a register $(t,\pm,\text{idle})$ outside $\mathsf{A}$. It applies step $t$ of the head or tail, or its inverse, or nothing, in one unit of depth and $\mathsf{k}$ units of work.

We count our programs' time in uses of Step. Up to a constant of the machine, and a factor $\log\mathsf{k}$ in depth, (M) holds if the list of steps, $\mathsf{A}$ and all dictionaries lie in quantum-addressable memory with $\mathsf{k}$ accesses at once. Then $T_A$ counts all work. If the reduction must be a plain circuit, the gain is lost.

### The filter

Cut the line into segments of length $\mathsf{l}$, an even number, with $T_A=j_0\mathsf{l}$ and $T=\mathsf{vl}$. The clock takes $\bar{\mathsf{v}}=\mathsf{v}+1$ values, which we call *vertices*. Vertex $j$ sits at time $j\mathsf{l}$ and owns the steps nearest to it, those with $`t_{j-1}<t\le t_j`$, where $t_j=j\mathsf{l}+\mathsf{l}/2$.

A state of the walk is a *list* $`\psi=(\psi_0,\ldots,\psi_{\mathsf{v}})`$, with one vector for each vertex. For the analysis we write every entry as it would be at the end of the head, without the tail's ancillas, so that moving the clock merely shifts the list. Put $`\partial_j=\psi_{j+1}-\psi_j`$. The isometry $\mathcal{J}\chi=(\chi,\ldots,\chi)/\sqrt{\bar{\mathsf{v}}}$ spreads a state evenly along the line.

The frames of Section 3 become projectors attached to the vertices $j\le j_0$, which we call *marks*. Their weights are

```math
\varpi_q=\frac{\sqrt{q/D_q}}{\Lambda},\qquad\varpi_{*}=\frac{\sqrt{q_c+\bar{r}}}{\Lambda},\qquad\Lambda=2\sqrt{D_qq}+\sqrt{q_c+\bar{r}}.
```

For each of its steps $t$, vertex $j$ has the marks $`\mathsf{Q}_t\bar{P}^{(t-1)}`$ and $`\mathsf{Q}_t\bar{P}^{(t)}`$, of weight $\varpi_q$. It also has two marks of weight $`\varpi_{*}`$. One is $`\sum\mathsf{F}_t\bar{P}^{(t-1)}`$ over its steps with $t\le j\mathsf{l}$, and the other is the same sum over those with $t>j\mathsf{l}$. At $j_0$, where the head ends, the second is $\mathsf{N}\bar{P}$ instead.

For a *strength* $`\mathsf{g}_{\mathsf{s}}>0`$, define an operator $\mathcal{X}$ on lists by

```math
\langle\psi|\mathcal{X}|\psi\rangle=\frac{1}{4.05}\sum_{j<\mathsf{v}}\lVert\partial_j\rVert^2+\frac{1}{4.05}\lVert(1-\Pi_{\mathsf{s}})\psi_{\mathsf{v}}\rVert^2+\bar{\mathsf{v}}\mathsf{g}_{\mathsf{s}}\sum_{j,\mathrm{Mk}}\varpi\,\lVert\mathrm{Mk}\,\psi_j\rVert^2,
```

where Mk runs over the marks of vertex $j$ and $\varpi$ is its weight. We call the three parts the *hops*, the *end* and the marks. So $\mathcal{X}$ is small on a list that is nearly constant, is accepted at the end, and has little overlap with a fresh challenge at any time. That is what a lucky state looks like. The constant 4.05 keeps $\mathcal{X}$ small enough to be implemented by a walk.

Write $`\mathcal{X}=SS^{*}`$, where $`S^{*}\psi`$ lists the vectors that are squared above, each with the root of its coefficient. For a threshold $\tau>0$, the new filter is

```math
\Phi_{\mathsf{s}}=\tau\,\Pi_{\mathsf{s}}\mathcal{J}^{*}(\mathcal{X}+\tau)^{-1}\mathcal{J}\Pi_{\mathsf{s}}.
```

It is diagonal in all challenge cells but $`\mathsf{C}_z`$. By the variational formula (E1), its mean on an accepted $\chi$ is the least value of $\lVert\mathcal{J}\chi-S\xi\rVert^2+\tau\lVert\xi\rVert^2$ over all $\xi$. We will choose $\xi$ with the help of one identity, which is summation by parts. For any $\chi$ and any list $\psi$,

```math
\frac{\langle\psi|\mathcal{J}\chi\rangle}{\sqrt{\bar{\mathsf{v}}}}=\langle\psi_{\mathsf{v}}|\chi\rangle-\sum_{j<\mathsf{v}}\frac{j+1}{\bar{\mathsf{v}}}\langle\partial_j|\chi\rangle.\qquad(\ddagger)
```

### Luck is rare

We first bound the current: the total weight of points that have been touched and whose grinding bits are zero. A classical query adds about $2^{-b_i}$ to it, and a superposed query at most about $2\cdot 2^{-b_i/2}$, which is the order that Grover's search achieves. Take any weights $`\pi_{\mathsf{s}}\ge 0`$, and let $\pi_i$ be the largest in round $i$.

**Lemma S1.1 (mass).** For every step $t$ of the head, with $i$ the round of $z$,

```math
\Big(\sum_z\pi_i\lVert\mathsf{Z}_zX_t\varphi\rVert^2\Big)^{1/2}\le\sqrt{2\min(q,\mathsf{k}t)\max_i\pi_i2^{-b_i/2}}+\sqrt{q_c\max_i\pi_i2^{-b_i}}.
```

*Proof.* Fix $z$, and write $\mathsf{Z}$ for $`\mathsf{Z}_z`$ and $y=2^{-b_i}$. The operator $Z'=(1-P)\mathsf{Z}(1-P)-\mathsf{Z}$ lives on the plane spanned by $|+\rangle$ and $\mathsf{Z}|+\rangle$. There it has trace $-y$ and determinant $-y(1-y)$, so its spectrum lies in an interval of length at most $2\sqrt{y}$. Put

```math
\mathsf{x}_t=\lVert\mathsf{Z}(1-P^{(t)})\mathsf{N}_t\varphi\rVert^2,\qquad\mathsf{x}'_t=\lVert\mathsf{Z}(1-P^{(t-1)})\mathsf{F}_t\varphi\rVert^2.
```

Then $`\mathsf{x}_0=0`$, and

```math
\mathsf{x}_t-\mathsf{x}_{t-1}+\mathsf{x}'_t=\langle(Z^{\prime(t)}-Z^{\prime(t-1)})\mathsf{N}_t\rangle\le 2\sqrt{y}\,\langle I_t\rangle,
```

because the two operators commute with $I_t$ and $`\mathsf{N}_t`$, and agree on $`\mathsf{N}_t(1-I_t)`$. Here $\langle\cdot\rangle$ is the mean on $\varphi$. Also $`\lVert\mathsf{Z}X_t\varphi\rVert^2=\mathsf{x}_t+\sum_{t'\le t}\lVert\mathsf{Z}\mathsf{F}_{t'}\varphi\rVert^2`$, and $`\lVert\mathsf{Z}\mathsf{F}_t\varphi\rVert\le\sqrt{\mathsf{x}'_t}+\sqrt{y}\,\lVert\mathsf{F}_t\varphi\rVert`$. Over all $z$ and $t'\le t$, the $`\langle I_{t'}\rangle`$ sum to at most $\min(q,\mathsf{k}t)$, and the $`\lVert\mathsf{F}_{t'}\varphi\rVert^2`$ to at most $q_c$. The triangle inequality over the pairs $(z,t')$ finishes the proof. ∎

The next lemma replaces Lemma 3. Its new cost is the current averaged along the line, which we bound by

```math
\Lambda_c(\pi)=\sqrt{2\hat{q}\max_i\pi_i2^{-b_i/2}}+\sqrt{q_c\max_i\pi_i2^{-b_i}}+\sqrt{N\sum_i\pi_i},\qquad\hat{q}=\min\Big(q,\ q-\frac{q^2}{2\mathsf{k}T}+\mathsf{kl}\Big).
```

The number $\hat{q}$ lies between $q/2$ and $q$. So $\Lambda_c$ grows like $\sqrt{q}$, where $\Lambda$ grows like $q$ for sequential queries. Write $`\chi_{\mathsf{s}}=\Pi_{\mathsf{s}}M_Z\varphi`$ for the accepted part of the final state at a site. As in Section 4, we fix $\bar{\varepsilon}>\hat{\varepsilon}$ and take $`\gamma_{\mathsf{s}}=2^{b_{\mathsf{s}}}\bar{\varepsilon}/\tau_{\mathsf{s}}`$, with largest value $\gamma_i$ in round $i$.

**Lemma S1.2 (forks).** Every site has a decomposition $`\mathcal{J}\chi_{\mathsf{s}}=S\bar{\xi}_{\mathsf{s}}+\bar{\varrho}_{\mathsf{s}}`$ such that, for all weights $\pi$,

```math
\sum_{\mathsf{s}}\pi_{\mathsf{s}}\lVert\bar{\xi}_{\mathsf{s}}\rVert^2\le\Lambda^2\max_{\mathsf{s}}\frac{\pi_{\mathsf{s}}}{2^{b_{\mathsf{s}}}\mathsf{g}_{\mathsf{s}}}+4.05\,\bar{\mathsf{v}}^2\Lambda_c(\pi)^2,\qquad\sum_{\mathsf{s}}\pi_{\mathsf{s}}\lVert\bar{\varrho}_{\mathsf{s}}\rVert^2\le 2\bar{p}\,\big(\bar{\mathsf{v}}\mathsf{l}\Lambda_c(\pi)\big)^2.
```

In particular, let $\Lambda_c=\Lambda_c(\gamma)$, take any $\delta_c>0$, and put $`\tau=\delta_c/(4.05\,\bar{\mathsf{v}}^2\Lambda_c^2)`$ and $`\mathsf{g}_{\mathsf{s}}=\tau/\tau_{\mathsf{s}}`$. Then

```math
\sum_{\mathsf{s}}\gamma_{\mathsf{s}}\langle\chi_{\mathsf{s}}|\Phi_{\mathsf{s}}|\chi_{\mathsf{s}}\rangle\le\Lambda^2\bar{\varepsilon}+\delta_c+2\bar{p}\,(\bar{\mathsf{v}}\mathsf{l}\Lambda_c)^2.
```

The first term is the main page's, and $\delta_c$ is the price of the clock. The last, the *name term*, is the price of measuring the history.

*Proof.* Fix $\mathsf{s}$ and write $M=M_Z$. The current at time $t\le T_A$ is $\chi_t=\mathsf{Z}M^{(t)}X_t\varphi$, which starts at $\chi_0=0$. As in Lemma 3, one step changes it by $`\chi_t-\chi_{t-1}=\xi_t^{*}+\xi_t^{-}+\xi_t^{+}+\varrho_t`$, where

```math
\xi_t^{*}=(\mathsf{Z}PM)^{(t-1)}\mathsf{F}_t\varphi,\qquad\xi_t^{-}=(\mathsf{Z}P)^{(t-1)}y_t,\qquad\xi_t^{+}=-(\mathsf{Z}P)^{(t)}y_t,
```

```math
y_t=M^{(t-1)}\mathsf{Q}_t\mathsf{N}_tI_t\varphi,\qquad\varrho_t=\mathsf{Z}(M^{(t)}-M^{(t-1)})\mathsf{Z}_zX_t\varphi.
```

The part of the state in which $z$ is untouched enters at the end of the head, as $`\xi^{\circ}=\mathsf{Z}PM\mathsf{N}\mathsf{X}_z\varphi`$. For $t>T_A$ put $`\chi_t=\chi_{T_A}+\xi^{\circ}`$, so that $`\Pi_{\mathsf{s}}\chi_t=\chi_{\mathsf{s}}`$. Each $\xi$ lies in the image of its mark.

Let $v_j$ be the sum of the $\xi$ and $\varrho$ that belong to vertex $j$. Summing by parts and using (‡), we get for every list $\psi$

```math
\frac{\langle\psi|\mathcal{J}\chi_{\mathsf{s}}\rangle}{\sqrt{\bar{\mathsf{v}}}}=\sum_j\langle\psi_j|v_j\rangle+\sum_{j<\mathsf{v}}\Big\langle\partial_j\Big|\chi_{t_j}-\frac{j+1}{\bar{\mathsf{v}}}\chi_{\mathsf{s}}\Big\rangle-\big\langle(1-\Pi_{\mathsf{s}})\psi_{\mathsf{v}}\big|\chi_{t_{\mathsf{v}}}\big\rangle.
```

Apart from the $\varrho_t$, the right side pairs each of the marks, hops and end with a fixed vector. These vectors, rescaled, make up $\bar{\xi}$. What is left over is $`\bar{\varrho}_j=\sqrt{\bar{\mathsf{v}}}\sum_t\varrho_t`$, summed over the steps of vertex $j$.

*The marks* cost $`\sum\lVert\xi\rVert^2/(\mathsf{g}_{\mathsf{s}}\varpi)`$. The $M_Z$ sum to 1 in each frame, and the $`\mathsf{F}_t`$ are orthogonal. So, over all sites, $`\sum 2^{b_{\mathsf{s}}}\lVert\xi\rVert^2/\varpi\le 2q/\varpi_q+(q_c+\bar{r})/\varpi_{*}=\Lambda^2`$.

*The hops and the end* are $\bar{\mathsf{v}}$ terms, each with the factor $`4.05\,\bar{\mathsf{v}}`$, so we need their root mean square to be at most $\Lambda_c(\pi)$. The mean of $\min(q,\mathsf{k}t_j)$ is at most $\hat{q}$, so Lemma S1.1 bounds the $`\chi_{t_j}`$, apart from $\xi^{\circ}$, by the first two terms of $\Lambda_c(\pi)$. For the third, $`\sum\pi_{\mathsf{s}}\lVert\chi_{\mathsf{s}}\rVert^2\le N\sum\pi_i`$, and the squared coefficient of $`\chi_{\mathsf{s}}`$ has mean at most 1/3. Since $b_i\ge 3$, the $\xi^{\circ}$ weigh at most an eighth of $N\sum\pi_i$, and $`3^{-1/2}+8^{-1/2}<1`$.

*The remainder* has $\lVert\bar{\varrho}\rVert^2\le\bar{\mathsf{v}}\mathsf{l}\sum_t\lVert\varrho_t\rVert^2$. For each $t$, Lemma S1.1 and $q\le 2\hat{q}$ give $`\sum_{\mathsf{s}}\pi_{\mathsf{s}}\lVert\varrho_t\rVert^2\le 2\bar{p}\Lambda_c(\pi)^2`$. The last claim follows from (E1). ∎

**By prefixes.** We can also take the name term from elsewhere. Suppose that $`\sum_{\mathsf{s}}\pi_{\mathsf{s}}\lVert\sum_{t'\le t}\varrho_{t'}\rVert^2\le\varepsilon_{\pi}`$ for all $t$. Then $`\varepsilon_{\pi}`$ may replace the name term, if $`\Lambda_c+1.6\sqrt{\varepsilon_{\pi}}`$ replaces $\Lambda_c$. To see this, subtract these prefix sums from the currents $\chi_t$. The remainder becomes $`\mathcal{J}\Pi_{\mathsf{s}}\sum_t\varrho_t`$, and the root mean square of the hops and the end grows by at most $`(1+3^{-1/2})\sqrt{\varepsilon_{\pi}}`$.

The argument for the remainder in Lemma 3 gives one such bound. Let the head have at most $Q$ challenge queries to our oracle, and $2Q$ name queries in all, that are not surely idle. A prefix sum has one term for each of these name queries, a commutator with $M_Z$ applied to some $`\mathsf{Z}_zX_{t'}\varphi`$. The $`\lVert X_{t'}\varphi\rVert^2`$ sum to at most $Q$ over $z$. So Cauchy–Schwarz and Lemma 1 give $`\varepsilon_{\pi}=64\,\Gamma Q^3p_0\max\pi_i`$.

### Bad challenges and the read

The other two properties carry over with little change, because the hops vanish on a constant list. The first replaces Lemma 4, and says that a state with a bad challenge is lucky.

**Lemma S1.3 (bad challenges).** Let $0\le\mathrm{Bad}\le 1$ be a function of the controls and the challenge cells. Suppose that, with all else fixed, its mean over the values of $`\mathsf{C}_z`$ with zero grinding bits is at most $\varepsilon'$. Then

```math
\lVert S^{*}\mathcal{J}\sqrt{\mathrm{Bad}}\,\Pi_{\mathsf{s}}\rVert^2\le\mathsf{g}_{\mathsf{s}}\varepsilon',\qquad\mathrm{Bad}\,\Pi_{\mathsf{s}}\preceq(1+\mathsf{g}_{\mathsf{s}}\varepsilon'/\tau)\,\Phi_{\mathsf{s}}.
```

*Proof.* Let $`\chi=\Pi_{\mathsf{s}}\chi`$ and $Y=\sqrt{\mathrm{Bad}}$, which commutes with $`\Pi_{\mathsf{s}}`$, the steps and the flags. The hops and the end vanish on $\mathcal{J}Y\chi$. For the marks we have $\lVert\bar{P}Y\rVert^2\le\varepsilon'$. Since $`\sum\mathsf{F}_t+\mathsf{N}=1`$ and $`\sum\mathsf{Q}_t\preceq D_q`$, their weights add up to at most $`2D_q\varpi_q+\varpi_{*}=1`$, which gives the first claim. So for any $\xi$,

```math
\lVert Y\chi\rVert^2=\langle\mathcal{J}Y^2\chi|\mathcal{J}\chi-S\xi\rangle+\langle S^{*}\mathcal{J}Y^2\chi|\xi\rangle\le\lVert Y\chi\rVert\big(\lVert\mathcal{J}\chi-S\xi\rVert+\sqrt{\mathsf{g}_{\mathsf{s}}\varepsilon'}\,\lVert\xi\rVert\big).
```

Cauchy–Schwarz and (E1) give the second. ∎

Recall how the read works in Lemma 8. The first challenge contains a vector $\mathsf{a}$ over a field with $\varkappa+1$ elements, and the prover's next message contains a symbol $\mathsf{y}$. If the proof commits to the secret word $\Omega$, then the projector $`\mathrm{Tru}=[\mathsf{y}=\langle\mathsf{a},\Omega\rangle+\mathsf{y}_0]`$ holds on good transcripts, where $`\mathsf{y}_0`$ does not depend on $\mathsf{a}$. On the accepted states of a label, the image of $`\Pi_{\lambda}`$, the isometry $\iota$ adds a uniform superposition of nonzero field elements $\upsilon$ and applies the phase $\mathrm{ph}(\upsilon\mathsf{y})$. The projector $`Y_{\Omega}`$ says that the Fourier value of $\mathsf{a}$ is $\upsilon\Omega$.

We take these $\iota$ and $`Y_{\Omega}`$ without their frames, and let $\mathsf{s}$ be the label's site in round 1. The tail writes $\mathsf{y}$, and the test of validity reads $Z$ in addressable memory. Let $`\mathcal{X}'=S'S^{\prime*}`$ be $\mathcal{X}$ with $`1-\iota\iota^{*}`$ as its end, and with $`\sum_{\mathrm{valid}\ \Omega}Y_{\Omega}`$ in place of $\bar{P}$ in every mark. Put

```math
\Phi'=\tau\,\iota^{*}\mathcal{J}^{*}(\mathcal{X}'+\tau)^{-1}\mathcal{J}\iota,\qquad E_{\lambda}=\Pi_{\lambda}-\tilde{\Phi}',
```

where $\tilde{\Phi}'$ is what Test actually measures. Under a condition (Wt) on the weights of the marks, stated below, Lemma S1.5 shows that it is an *effect* (an operator between 0 and 1) that lies between $\Phi'$ and $`1.028\,\Phi'`$.

**Lemma S1.4 (read).** Assume (Wt), and let $`\mathsf{g}_{\mathsf{s}}=\tau/\tau_{\mathsf{s}}`$ and $`\delta_v=4.05\,\bar{\mathsf{v}}^2\tau\le 1`$. Then $`E_{\lambda}`$ is an effect on the image of $`\Pi_{\lambda}`$, and $`E_{\lambda}\preceq X_0(X_0+\tau_{\mathsf{s}})^{-1}`$, where $`X_0=\iota^{*}Y\iota`$ is the operator of Lemma 8 on frames for layers: the frames $k\pm$ for $k\le D_q$, of weight $\varpi_q$, and the frame $`*`$, of weight $`\varpi_{*}`$. In particular, $`E_{\lambda}=0`$ if no word is valid. For every valid $\Omega$,

```math
\mathrm{Tru}\,\Pi_{\lambda}\preceq E_{\lambda}+\Pi_{\lambda}\Phi_{\mathsf{s}}\Pi_{\lambda}+\zeta',\qquad\zeta'=0.028+5/\varkappa+3\sqrt{\delta_v}.
```

*Proof.* The hops and the end vanish on the image of $\mathcal{J}\iota$. Also $`\mathsf{Q}_t=\sum_{k\le D_q}\mathsf{Q}_{k,t}`$, where $`\mathsf{Q}_{k,t}`$ says that step $t$ is the $k$-th with an unset flag, so the marks with $`\mathsf{Q}_t`$ regroup into parts of the frames $k\pm$. The marks with the $`\mathsf{F}_t`$ and $\mathsf{N}$ are orthogonal, and add up to the frame $`*`$. Hence $`\iota^{*}\mathcal{J}^{*}\mathcal{X}'\mathcal{J}\iota\preceq\mathsf{g}_{\mathsf{s}}X_0`$. Inversion is operator convex and reverses order, so $`\Phi'\succeq\tau_{\mathsf{s}}(X_0+\tau_{\mathsf{s}})^{-1}`$. This gives the first inequality.

For the second, we turn a decomposition for the filter into one for the read. Fix a unit vector $`\chi=\Pi_{\lambda}\chi`$, and the optimal $\mathcal{J}\chi=S\xi+\psi$ in (E1). Let $`\iota_{\Omega}`$ be the isometry that uses the true symbol in place of the one sent:

```math
\iota_{\Omega}=\varkappa^{-1/2}\sum_{\upsilon\ne 0}\mathrm{ph}\big(\upsilon(\langle\mathsf{a},\Omega\rangle+\mathsf{y}_0)\big)\otimes|\upsilon\rangle.
```

It is a function of the cells and controls, so it commutes with the steps, the flags and $\mathcal{J}$. Summing characters gives $`\iota^{*}\iota_{\Omega}=\Pi_{\lambda}\mathrm{T}'`$, where $\mathrm{T}'=\mathrm{Tru}-(1-\mathrm{Tru})/\varkappa$. So $`\iota_{\Omega}`$ maps the kernel of $`\Pi_{\mathsf{s}}`$ into that of $`\iota^{*}`$. It also maps the image of $\bar{P}$ into that of $`Y_{\Omega}`$, because $`\mathrm{ph}(\upsilon\mathsf{y}_0)`$ commutes with the projector $`P_{\mathsf{a}}`$ on the uniform state of $\mathsf{a}$. Thus it takes hops to hops, the end to the end and marks to marks, and $`\iota_{\Omega}S\xi=S'\tilde{\xi}`$ with $\lVert\tilde{\xi}\rVert\le\lVert\xi\rVert$.

Write $`\iota_{\Omega}\chi=\iota\mathrm{T}'\chi+\chi'`$, where $`\iota^{*}\chi'=0`$. The vector $\chi'$ lies in the image of the end, so (‡) gives $\mathcal{J}\chi'=S'\xi'$ with $\tau\lVert\xi'\rVert^2\le\delta_v$. Therefore

```math
\mathcal{J}\iota\chi=S'(\tilde{\xi}-\xi')+\iota_{\Omega}\psi+\mathcal{J}\iota(1-\mathrm{T}')\chi.
```

The last two terms together have squared norm at most $\lVert\psi\rVert^2+(1+1/\varkappa)^2\lVert(1-\mathrm{Tru})\chi\rVert^2+2\lVert\mathrm{T}'(1-\mathrm{T}')\rVert$. This exceeds $\lVert\psi\rVert^2+\lVert(1-\mathrm{Tru})\chi\rVert^2$ by at most $4/\varkappa+3/\varkappa^2$. As $\varkappa\ge 3$ and $\tau\lVert\xi\rVert^2\le 1$, (E1) gives $`\Phi'\preceq 1-\mathrm{Tru}+\Phi_{\mathsf{s}}+5/\varkappa+3\sqrt{\delta_v}`$ on the image of $`\Pi_{\lambda}`$. Finally $\tilde{\Phi}'\preceq\Phi'+0.028$. ∎

The first inequality of the lemma also lets us keep the finder Peek, from Section S4 of [the supplement on options](quantum-ledger-reductions-options.md).

### Running the walk

It remains to measure the new operators. The marks at one vertex must have small total weight, which limits the length of a segment:

**(Wt)** $`200\,\bar{\mathsf{v}}\mathsf{g}_{\mathsf{s}}(\varpi_{*}+\mathsf{l}\varpi_q)\le 1`$ for every site.

**Lemma S1.5 (time).** Assume (Wt). There are effects $`\tilde{\Phi}_{\mathsf{s}}`$ with $`\Phi_{\mathsf{s}}\preceq\tilde{\Phi}_{\mathsf{s}}\preceq 1.028\,\Phi_{\mathsf{s}}`$, and likewise $\tilde{\Phi}'$, diagonal in all challenge cells but $`\mathsf{C}_z`$. Under (M), one circuit realizes any convex combination of $`E_{\lambda}`$ and the $`\tilde{\Phi}_{\mathsf{s}}`$, the latter made block diagonal in the messages as in Section 4. It measures this combination coherently in time

```math
T_1\le\Big(\frac{2.5}{\mathrm{arsinh}\sqrt{\tau}}+2\Big)(\mathsf{l}+T_0)+8T.
```

With $\tau$ as in Lemma S1.2, if $`200\,T_0\le\mathsf{l}\le T/400`$ and $\tau\le 2^{-10}$, then $`T_1\le 5.1\,\Lambda_cT/\sqrt{\delta_c}+9T`$. One Test takes half as long.

*Proof.* *Storing a list.* The machine keeps entry $j$ of a list at the time of vertex $j$. At a time $t\le T_A$, it holds the state rewound to $t$, a counter of the steps with an unset flag, and a dictionary that counts the classical queries by address. Later steps are diagonal in these flags, so Step can update both, and all our programs carry them from the start. Past $j_0$ it adds the tail, run for $(j-j_0)\mathsf{l}$ steps from clean ancillas. This defines isometries $`\mathcal{S}_j`$ with $`\mathcal{S}_{j+1}=\mathrm{Step}^{\mathsf{l}}\mathcal{S}_j`$.

For each mark or end $Y$ at vertex $j$, we can measure a projector $Y'$ with $`Y'\mathcal{S}_j=\mathcal{S}_jY`$.

- For a mark with $`\mathsf{Q}_t`$, move at most $\mathsf{l}/2$ steps, read the flags and the counter, test the cell and return.
- For a mark with the $`\mathsf{F}_t`$, the time to visit is itself in superposition. Walk over the times $t-1$ of its sum, with a stop register that starts at 0. Swap 0 and $t$ in this register if the flags, addresses and dictionary say $`\mathsf{F}_t`$, and move only while it holds 0. The result is $`\sum_t|t\rangle(\text{move to }t-1)\,\mathsf{F}_t`$, plus a branch that never stops. There $\bar{P}$ and $`Y_{\Omega}`$ commute with $`\mathsf{F}_t`$. Test the cell if the register is not 0, and return.
- For the end, read the tail's bit. For $`\iota\iota^{*}`$, also undo the phase and test the register $\upsilon$.

No mark lies past $j_0$. So no test of $`\mathsf{C}_z`$ meets ancillas that have read this cell, and stored lists are mapped to stored lists.

*The walk.* An isometry $\iota_c$ adds a register that chooses a move. Its squared amplitudes are 2/4.05 each for left and right, 1/4.05 for the end, and $`\bar{\mathsf{v}}\mathsf{g}_{\mathsf{s}}\varpi`$ for each mark, wherever the vertex has these moves. By (Wt) the marks take at most 1/100 in all, and the rest is idle. Let the projector $\mathcal{Y}$ be $Y'$ on the branch of each mark or end, the projector on antisymmetric vectors on each pair $(j,\text{right}),(j+1,\text{left})$, and 0 elsewhere. Then $`\mathcal{X}=\iota_c^{*}\mathcal{Y}\iota_c`$. The reflection $1-2\mathcal{Y}$ takes $\mathsf{l}$ uses of Step, shared by all branches, with time $T_0$ in the middle.

Now run Test as in Appendix A(a) of [the quantum bound for logged proofs](logged-pcd-quantum-bound.md), with the powers of the rotation centered at 0. Copying the bit, $z_i$ and $\mu$, and applying $\mathcal{J}$, take time $3T$. A coherent measurement runs everything forward and back. ∎

The time is still proportional to all of $T$, honest work included. But the old threshold $`\tau_{\mathsf{s}}`$, which set the number of runs in Section 4, now enters only through $`\gamma_{\mathsf{s}}`$ and (Wt).

### Theorems D and Q on the clock

Of the filters, these theorems use only their support, Lemmas S1.2 and S1.3, and their time. Of the read they use only Lemma S1.4, and the tail can measure which columns a proof opens. So, under the hypotheses of these lemmas, both theorems hold with three changes. The first term of Lemma 7 becomes 1.03 times the bound of Lemma S1.2. The number $\zeta'$ is that of Lemma S1.4. And $T_1$ is that of Lemma S1.5, with $t_2=T_1/2$ for the second stage of an entry game. The programs take their Fourier transforms at lengths $i2^j$ with $i$ small, which need few gates.

Corollary Q′, in which two rewindings share one main term, carries over too. Give both the same line, with the longer tail. The second puts $`\mathsf{N}'\Pi_{\mathsf{s},\mu}`$ in place of $`\Pi_{\mathsf{s}}`$, in its filter and in Lemma S1.3, whose proof is unchanged. Its end $`1-\mathsf{N}'\Pi_{\mathsf{s},\mu}`$ lies above $`1-\Pi_{\mathsf{s}}`$, so every $S\xi$ of the first is also one of the second. By (‡), the part $\mathcal{J}(1-\mathsf{N}')\chi$ that it discards is the image of some $\xi'$. For $\bar{\mathsf{v}}\ge 6$ the mean of $((j+1)/\bar{\mathsf{v}})^2$ over all vertices is below 0.43, so $`\tau\lVert\xi'\rVert^2\le 0.43\,\delta_v\lVert\chi\rVert^2`$. The corollary then holds with 0.028 in place of 0.03, and with $\sqrt{\mathbf{E}\Psi}$ increased by $\sqrt{\delta_vN\sum_i\gamma_i/2}$.

### The gain

Take the round with the largest $\gamma_i2^{-b_i/2}$, and let $b$ be its number of grinding bits. Suppose that it also has the least threshold, and that the first term of $\Lambda_c$ dominates. If the classical queries are those of honest grinding, the latter means $q\gg Nr2^{b/2}$. Up to nearly the same constant, the number of runs in one Test is then

```math
\frac{2\sqrt{D_qq\gamma_i}\;2^{-b/2}}{\sqrt{\Lambda^2\bar{\varepsilon}}}\quad\text{in Section 4},\qquad\frac{\sqrt{2\hat{q}\gamma_i}\;2^{-b/4}}{\sqrt{\delta_c}}\quad\text{on the clock}.
```

Each denominator is the root of an error that we accept in the bound. For example, let the attacker's queries fill the run, so that $q=\mathsf{k}T$ and $D_q=T$, and take $b=20$ and $\delta_c=\Lambda^2\bar{\varepsilon}/16$. A suitable segment length exists if $T_0\le 2^{b/4}\sqrt{T}/800$. The clock then divides the depth by $\sqrt{D_q}/64$, and the work too if $\mathsf{k}T$ is the true work.

That factor is $2^{25.5}$ for $2^{63}$ sequential queries. It is $2^{18}$ for queries in $2^{48}$ layers and $2^{14}$ for $2^{40}$, if the layers have equal widths and the honest parties, the validator and the tail have far less depth. Honest work changes the sequential case little. With the loads and fixed choices of Section S3, at $q=2^{62}$, [the slowdown](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) of the whole reduction for pins falls from $2^{99.2}$ to $2^{74.5}$.

[Small numerical models](../../code/quantum-proofs/quantum-ledger-reductions-segments/toys/) check Lemmas S1.1 to S1.5 on random provers. They also show that the details matter: the checks fail if a mark is put after the tail, an ancilla is left dirty, or a flag is rotated after its query.

## S2. Queries in layers

An attacker who is short of time runs many machines side by side, but $k$ machines speed up a quantum search only by $\sqrt{k}$. Our main terms behave in the same way. We need a frame only before and after each layer of parallel queries, so for $q$ queries in $D_q$ layers, $4q^2$ becomes $4qD_q$. In these terms, $2^{78}$ queries in $2^{48}$ layers count as $2^{63}$ in sequence. The work lies in the terms for names, which must now withstand many more queries. Our treatment is close to that of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305), who carry compressed oracles over to parallel queries.

**Model.** Step $t$ has one layer of challenge queries for each oracle, of a width $k_t$ that is fixed in advance, and one layer of name queries, of width $k=2k_t$. A unitary on $\mathsf{A}$ ends the step. Put $Q=\sum k_t$ and $\Sigma=\sum\sqrt{k_t}$, both over all steps, classical ones included. For $D$ steps of equal width, $\Sigma^2=DQ$.

A challenge layer is diagonal in its addresses and in all challenge cells, acts on $\mathsf{A}$ and the cells asked, and has one flag. The projector $I_t$ says that it asks $z$. On $\varphi$, at most $D_q$ flags of each oracle are unset. This is a total over the run, and not the depth for which the attacker can stay coherent. The widths of these layers sum to at most $q$. A name layer is $`O'=\otimes O'_{\mathsf{c}}`$, the product of the single queries at its distinct addresses.

Lemma 1 gains nothing from layers. It bounds the squared movement of a reading in one layer by $16k^2\Gamma p_0$, and as an operator norm the square is real. For $k\le 5$ places with one target each, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/toys/layers_commutator.py) that the worst case over all vectors is $(6k^2+6k)p_0$, to first order in $p_0$, though we do not know that an attacker can reach it. A reading does gain if it makes far fewer lookups than the layer makes queries.

**Lemma S2.1 (short readings).** If the value $Z$ of a $\Gamma$-reading lists all the answers of its at most $\mathsf{L}$ lookups, then for a name layer of width $k$,

```math
\sum_Z\lVert[M_Z,O']v\rVert^2\le 40\,\mathsf{L}k\Gamma p_0\lVert v\rVert^2.
```

*Proof.* Fix a block, that is, the addresses and all cells that are not asked. Take first a single lookup of the value $y$ at the place $\pi$. List in order the $`k_{\pi}`$ addresses at $\pi$, dropping those above the least cell outside the layer that holds $y$. Put $Y_j=[\text{cell }j\text{ holds }y]$ and $`\bar{Y}_j=\prod_{i\le j}(1-Y_i)`$. The outcomes are $`M_j=Y_j\bar{Y}_{j-1}`$, together with the last $\bar{Y}$.

With $O^{\circ}=O'-\sum_MMO'M$, our sum is $\lVert O^{\circ}v\rVert^2+\sum_M\lVert O^{\circ}Mv\rVert^2$. Each $M$ is a product over cells, so Lemma 1(i) gives $`\lVert O^{\circ}M\rVert^2\le 8k_{\pi}p_0`$. Also $`O^{\circ}=X+X^{*}`$, where the terms of $`X=\sum_jM_jO'\bar{Y}_j`$ have orthogonal ranges, so that $`\lVert X\rVert^2\le 8k_{\pi}p_0`$. In all this is $`40k_{\pi}p_0`$.

For $\mathsf{L}$ lookups, the isometry that writes the reading is $`W_{\mathsf{L}}\cdots W_1`$, where $W_i$ is controlled by the earlier answers. Its commutator with $O'$ is $`\sum_iW_{>i}[W_i,O']W_{<i}`$. On $v$ this has squared norm at most $`40\,\mathsf{L}p_0\sum_i\langle v|k_{\pi_i}|v\rangle`$, and $`\sum_ik_{\pi_i}\le\Gamma k`$ on each basis state. ∎

The reading of a block proof visits most places only once. Suppose that $\mathsf{L}$ lookups ask no place twice, while $`\mathsf{L}_2`$ others, at fixed positions in the sequence, ask a place up to $N_1$ times. Then Minkowski's inequality gives the bound $`40\,\mathsf{L}'kp_0`$, with $`\mathsf{L}'=(\sqrt{\mathsf{L}}+\sqrt{\mathsf{L}_2N_1})^2`$.

We can now restate Section 3 for layers. Recall that Cons says that the database gives back every call that the validator logged.

**Lemma S2.2 (recording and forks in layers).** (a) $\langle 1-\mathrm{Cons}\rangle\le(4Q+64\Sigma^2Q)p_0$.

(b) Let $\Lambda=2\sqrt{D_qq}+\sqrt{q_c+\bar{r}}$, give each of the frames $j\pm$, for $j\le D_q$, the weight $\sqrt{q/D_q}/\Lambda$, and give the frame $`*`$ the rest. Suppose that the sites of each point $z$ have $b$ grinding bits in common, at positions that may depend on $z$. Then Lemma 3 holds with this $\Lambda$ and

```math
\varepsilon_Z=\min(64Q^2,\ 80\,\mathsf{L}\Sigma^2)\,\Gamma p_0Q_b,\qquad Q_b=\min\big(1,\ 2^{1-b/2}(1+2^{-b/4-1/2})^2\big)\,Q.
```

The entry $`80\,\mathsf{L}\Sigma^2`$ needs $Z$ to be as in Lemma S2.1. Lemma 4 holds unchanged.

*Proof.* (a) As in Lemma 2, we must bound the weight of databases in which a value repeats. Take a block with $j$ filled cells outside the layer, and no repeat among them. The projector on a repeat is at most $`\sum_iS_i+\sum_{i<i'}[\text{cells }i,i'\text{ are equal}]`$, where $S_i$ says that cell $i$ of the layer holds one of the $j$ values. The layer moves a weight of at most $8jp_0$ into each term of the first sum, and $32p_0$ into each of the second. The total is at most $8k(j+2k)p_0\le 32kQp_0$. Sum the square roots over the layers.

(b) The algebra of Lemma 3 is unchanged, and for each sign its $`\lVert Y_{j\pm}\varphi\rVert^2`$ now sum over $j$ and $z$ to at most $q$. In the remainder $\varrho$, insert the projector $\mathsf{Z}$ for the common bits of $z$, which commutes with every $M^{(j)}$. Apply Minkowski's inequality, either over single queries with Lemma 1 or over layers with Lemma S2.1. It remains to bound $\sum_z\lVert\mathsf{Z}X_t\varphi\rVert^2$ by $Q_b$. It is at most $Q$, as in Lemma 3. For the other entry, write $\mathsf{Z}X=\mathsf{Z}(1-P)+\mathsf{Z}P(1-\mathsf{N})$. Over $z$, the second part weighs at most $2^{-b}Q$, and the first at most $2^{1-b/2}Q$, as in Lemma S1.1. ∎

So the error of reading all proof bodies, in Theorem S, becomes

```math
\kappa=\big(\Lambda'\sqrt{\epsilon}+\sqrt{\varepsilon'_Z}\big)^2+(4Q+64\Sigma^2Q)p_0,\qquad\varepsilon'_Z=\min(64N_1Q^2,\ 80\,\mathsf{L}'\Sigma^2)\,p_0Q_b.
```

Here $Z$ lists the answers and challenges that Pf reads, and a block proof covers at most $N_1=2^{13}$ transactions. The proof's shape fixes its lookups. The records and their digests of data take $`\mathsf{L}_2=2N_1=2^{14}`$ lookups at the two shared places. Pf makes these straight after the states, and pads both groups with idle lookups, so that their positions are fixed. Every other lookup has a place of its own: a state, a node, or a call in a column's hash chain. We admit only shapes with at most $\mathsf{L}=2^{31}$ of these. For a list of $N_1$ payments with two inputs, at $K=1{,}022$, [we count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out) at most $2^{30.9}$. Lists of wider transactions take fewer, because a block holds at most $2^{14}$ inputs and a body grows more slowly than its inputs.

Section 4 uses frames only as weighted homomorphisms and through Lemmas 3 and 4, so it holds with the new $\Lambda$ and $\varepsilon_Z$. A turn there has twice as many layers of calls to $h$ as the run, plus those of a constant number of checks of a proof body. We count depth in these layers, and not in gates.

### Few lookups

The name term is proportional to $\Gamma$. The ledger with a searched key has $\Gamma=1$. With pins, $\Gamma$ is $N$, because Rd reads every earlier block proof. These proofs share the places of their states and trees, and the *records* of all transactions (their statements, stubs and challenges) share one place. Two changes to the format lower $\Gamma$.

The first stops Rd from reading records. Let $sid$ be a block proof's Fiat–Shamir state just before the root of its first level, at a step that the shape fixes. Below it lie $pid$, the shape, the tables, and the records with the data that they name. The reader needs none of these but the shape. All challenges come after the first root, so it interpolates the committed bits from the messages, challenges and columns above $sid$. In Section S2 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), the types and counts fix where each slot's bits lie, every lane of a call's input is committed unless it is a constant of the type or such a constant plus an earlier lane, and these inputs fix every bit of a body. The layouts of the types are part of the fixed code. So we let the history supply the shape.

**(Sid1)** The link of $zid$ for a block proof also holds, as data, the proof's $sid$ and its shape, with types given by their numbers in the family. Validators take both from the transcript that they verify, and *out* lists them. The records of a proof stand in the order of its list in the block, which the hash chain holds, so the counts tell which slot belongs to which transaction. Validators refuse a block with more than 8 block proofs. So for Frz, every block that room admits must split into at most 8 lists with listed shapes, and the game's block prover must use such a split.

Given these, $st$ and the step of the last round, Bd now follows the states down from $st$ to the step of the first root. It compares the earlier state in that call with $sid$, without looking it up, and gives $\bot$ if they differ. It looks up the fields that the shape lists above that step, and runs the reader. Rd reads all links first. It gives $\bot$ if they show more than $2^{25}$ blocks, more than 8 proofs in a block, a shape that is not listed, or shapes whose counts sum to $N$ or more. Then it applies Bd to each block proof.

The second change gives each block proof places of its own.

**(Sid2)** The place of every state, round, node and column above $sid$ includes $sid$. Pf takes $sid$ from the round at which it starts, and makes the same comparison. Rd gives $\bot$ if a $sid$ repeats among the links, and Cons also asks that no two logged calls have the same name.

**Claim (few lookups).** Under (Sid1), Lemma 5, Theorem S and Sections 4 and 5 hold, with $\Gamma=2^{28}$ for Rd. Under (Sid1) and (Sid2) they hold with $\Gamma=1$. The same goes for their forms in Sections S1 and S2.

*Proof.* *Lookups.* The type, the parts of the statement and the links have places of their own, and Rd asks each once, since it computes the place of a link from its position in the chain. By (Pl), one run of Bd asks no place twice, now that it reads no record. So on every database a place is asked at most once for each of the $2^{28}$ block proofs that Rd allows. Under (Sid2), proofs with different $sid$ share no place, and Rd has stopped before its first run of Bd if two are equal.

*Theorem S.* Pf still reads down to step 0, and is an $N_1$-reading. In $\Pi_0$, Pf of a last round is the logged transcript, which has the $sid$ and the shape in *out*. Above $sid$, Bd makes the same lookups as Pf, so the reader returns the same bodies as before. Lemmas 2 and S2.2(a) cover the stronger Cons, because their proofs bound the weight of any two cells with one value.

*Lemma 5.* By Cons, the lookups of the links return the logged calls, and so the $st$, step, $sid$ and shape in *out*. These are within Rd's limits. In $\Pi$ the chain has at most $2^{25}$ blocks and $N$ transactions, of which the one that Rd serves lies above its anchor, and the validator's tests allow a block 8 proofs. Bd is one function of these, $\mathsf{D}$ and the challenge cells. Under (Sid2), suppose that two proofs on the chain had one $sid$. As logged names do not repeat, the calls that gave it would be equal, and so would all calls below them. The two lists would then hold the same record, but in $\Pi$ the transactions have distinct first points.

Sections 4 and 5 use only Lemma 5, and that Rd is a $\Gamma$-reading which depends on $z$ through $(\mathrm{ty},x)$ and reads no challenge cell of a wallet proof. ∎

To use the entry $`80\,\mathsf{L}\Sigma^2`$ of Lemma S2.2(b), let $Z$ also list the answers of all lookups. For two inputs we can take $\mathsf{L}=N2^{23}$, if we admit only shapes with fewer than $2^{23}$ lookups for each record that they count. The links, at most $2^{25}+2^{28}$, take fewer than $N$ more in both settings of Section S3. A proof for a single payment has the most lookups for a record, and [we count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out) at most $2^{22.9}$. At $N=2^{38}$ this entry is the smaller one only if some width $k_t$ exceeds $2^{61}$. Our figures for pins with $zid$ have every $k_t$ below $2^{57}$, so none of them needs the entry or the limit on shapes.

### How large are the name terms?

Suppose that all of the attacker's $T$ calls lie in $D$ steps of equal width. We take $Q=q=T$ and $\Sigma^2=DT$, leaving out the honest parties. On a full chain we allow them up to $2^{61.5}$ calls in $2^{55}$ layers (Section S3), which adds less than half a bit to these counts, and about 1.3 bits at most to any name term. [We compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/toys/layers_table.py) the following base-2 logarithms, rounded to the nearest integer, for $b=18$ in wallet proofs and $b=4$ in block proofs. Each row has $qD_q=2^{126}$, so its main terms need round errors near $2^{-130}$.

| $\log_2D$ | $\log_2T$ | $\varepsilon_Z$ for $\Gamma=1$ | $\varepsilon_Z$ for $\Gamma=2^{28}$ | $`\varepsilon'_Z`$ | Lemma S2.2(a) |
| --- | --- | --- | --- | --- | --- |
| 63 | 63 | −69 | −41 | −48 | −61 |
| 48 | 78 | −24 | 4 | −14 | −46 |
| 40 | 86 | 0 | 28 | −6 | −38 |

These are for names of 32 bytes, and an entry of 0 or more is vacuous. Adding a byte to every name lowers each entry by 8. So 32 bytes are ample for $2^{63}$ sequential queries, but against a very parallel attacker it is $\varepsilon_Z$ that ends our bound. Before its weight in the theorems, it stays below $2^{-10}$ up to about $T=2^{82.6}$ for $\Gamma=1$, $2^{73.3}$ for $\Gamma=2^{28}$, and $2^{70.0}$ for the main page's $\Gamma=N=2^{38}$.

Name queries have no flags, so classical calls count in the depth too. If the attacker's own $T$ calls are spread over $2^{55}$ layers, the last two columns rise by 7 in the second row and by 15 in the third.

## S3. Ideal values for the hash, and the numbers they give

The theorems leave $\mathrm{Clp}$ and $\mathrm{Col}$ as symbols. To see what the bounds are worth, and how wide the digests must be, we put in the values that these would have if $h$ were ideal. This is a heuristic, because the circuits compute $h$ and so it cannot be an oracle. The figures also need the quantum-addressable memory of Section 2, since on plain circuits our programs' times are about squared.

### A random function

For a random function with $1/p$ outputs, [Zhandry](https://eprint.iacr.org/2018/276) shows that $t$ queries find a collision with probability $O(t^3p)$, and [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) (Theorem 5.30) sharpen this for parallel queries. Part (a) of our lemma is their bound, with our constant.

[Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the collapsing gap for one digest by $1251\,t^3p$, and [Gunn and Movassagh](https://eprint.iacr.org/2024/1798) (Section 3.2) use compressed oracles to treat a function of an input and its random image, of which truncation is one case. We add smaller constants, layers and many digests. We also count the game's two stages apart, so that only the first enters as a cube. This helps because an entry game has a short first stage and a long second one, and Lemma 7 multiplies its gap by more than the number of transactions.

The idea starts as in Gunn and Movassagh's proof: the oracle has already measured the preimage. Unless the first stage has found a collision, the compressed database holds exactly one preimage of each digest, so branches with different preimages cannot interfere. Their proof reads the preimage out of the database, and so bounds the distance between the game's two final states by order $\sqrt{t^3p}$. We bound the gap itself. To notice a measurement, the second stage must remove one preimage from the database and add another. Either step alone leaves a state with no preimage or two, which is orthogonal to the main part. So the small amplitude of these steps enters only squared.

All letters in this subsection are local. Let $h$ be a uniform function, let its *truncation* keep $s$ fixed output bits, and put $p=2^{-s}$. Programs start independent of $h$, and query the untruncated $h$ in superposition, in layers whose widths $w_j$ are fixed in advance. For one stage of a program put $t=\sum w_j$, $\sigma=\sum\sqrt{w_j}$ and $w=\max w_j$, so that $\sigma^2$ is at most $t$ times the depth. Put

```math
a^2=3\sigma^2(t+w)p,\qquad\text{or}\qquad a^2=\tfrac{4}{3}w^2(D+2)^3p\quad\text{for }D\text{ equal layers}.
```

We use [Unruh's](https://eprint.iacr.org/2016/508) collapsing game with $k$ *sessions* (Definition 8). The first stage outputs classical digests $d_1,\ldots,d_k$, and registers that surely hold preimages $x_1,\ldots,x_k$. All of these registers are measured, or none. A run that the program drops outputs a dummy preimage, whose hashing counts in the first stage. The indices 1 and 2 on $a$, $t$ and $\sigma$ name the stage.

**Lemma Y (a truncated random function).** Let $wkp\le 2^{-16}$.

(a) A program finds a collision of the truncation with probability at most $a^2/(1-4p)$. Here $a$ counts two more queries, as one more layer, or as two if $w=1$.

(b) The gap is at most $\beta^2+6\beta u+3u^2$ in absolute value, where $\beta^2=a_1^2+2kp$ and $u=3.03(\sigma_2+1)\sqrt{kp}$. For $w=1$, the constant 1.75 may replace 3.03, and the gap is at most $\big(2(t_1+2)^3+68k(t_2+1)^2\big)p$.

*Proof.* *One cell.* Keep $h$ in a compressed database, as in Section 2. A cell holds a value or $\bot$, and $`\mathsf{K}=1-\psi\psi^{*}`$, with $\psi=|\bot\rangle-|+\rangle$, swaps $|\bot\rangle$ with the uniform state. If the answer register has Fourier value $\eta\ne 0$, a query is $O'=\mathsf{K}O\mathsf{K}$, where $O$ multiplies $|y\rangle$ by $(-1)^{\eta\cdot y}$ and $O|\bot\rangle=0$. This is a Hermitian contraction. It is exact on *valid* states, in which every cell is orthogonal to $|+\rangle$. A layer is $\otimes O'$ over its distinct addresses, since equal addresses add their $\eta$, and $\eta=0$ is idle. A *block* fixes the addresses, the $\eta$ and the other cells.

With $e=O|+\rangle$, we have $`E=O'-O=e\psi^{*}+\psi e^{*}`$. Let $S,S'$ project on sets of values of densities $\varrho,\varrho'$, and put $c=S|+\rangle$. Then $`SE=(Oc)\psi^{*}-ce^{*}`$, and $\psi$ is orthogonal to $e$. Three facts follow.

- (i) $\lVert SO'(1-S)\rVert^2\le 3\varrho$.
- (ii) $\lVert S'ES\rVert\le 2\sqrt{\varrho'\varrho}$, and $\lVert S'\mathsf{K}S\rVert^2\le\varrho'\varrho$ if the sets are disjoint.
- (iii) If $v=\mathsf{K}S\mathsf{K}v$, then $\lVert Sv\rVert\ge(1-\varrho)\lVert v\rVert$, because $`S\mathsf{K}S=S-cc^{*}`$.

*Collisions.* Let Co say that two cells have the same truncation. Take a block with $i$ other filled cells and no collision among them. There $`\mathrm{Co}\preceq\sum_jS_j+\sum_{j<j'}[\text{cells }j,j'\text{ collide}]`$, where $S$ has density at most $ip$. So (i) gives $`\lVert\mathrm{Co}\,O'(1-\mathrm{Co})\rVert^2\le 3wip+\frac{w^2}{2}\cdot 12p`$ for a layer of width $w$, and the square roots sum to at most $a$. For (a), let the program query both of its outputs. The winning part $v$ is then picked out by the answer registers, and is fixed by $\mathsf{K}S\mathsf{K}$ on both cells, for $S$ the values with the truncation answered. By (iii), $(1-p)^2\lVert v\rVert\le a$.

*The first stage.* An untouched copy of the digests controls all our projectors, and equal digests count once. Split the first stage's state by the tuple of preimages, $\varphi=\sum_x\varphi_x$. Let $B_i$ say that cell $x_i$ has truncation $d_i$, put $K=\prod B_i$, and let $S$ be the values whose truncation is among the $d_i$. Let $N$ say that a cell outside the tuple lies in $S$, or that $x_i\ne x_j$ with $d_i=d_j$. It commutes with $\mathsf{K}$ and $B_i$ on the tuple's cells. Both $\varphi_x$ and $N\varphi_x$ are fixed by every $\mathsf{K}B_i\mathsf{K}$, so by (iii) $1-K$ takes at most a fraction $2kp$ of their weight. Also $KN\preceq\mathrm{Co}$.

Let $I$ say that each digest has exactly one cell. The good part of the state is $g=K(1-N)\varphi=Ig$, and the rest, $b=\varphi-g$, has $\lVert b\rVert\le\beta$. Very little of $b$ lies in $I$. Indeed $IKN=0$ and $\lVert N\varphi\rVert^2\le a_1^2/(1-2kp)$. Off $N$, the projector $I(1-K)$ puts some cell $x_i$ in $S$ but not in $B_i$, which has weight at most $k^2p^2$ by (ii). So $`\lVert Ib\rVert^2\le 2.01\,kp\beta^2`$.

*One layer.* The *class* of a cell is the digest that it matches, or none. Let $O_0$ be the part of $O'$ that changes no class. In a block where $I\ne 0$, let $F$ be the $m$ digests that have no cell outside the layer, and $S'$ the values that match the other digests. With $`B_{ij}=[\text{cell }j\text{ has class }i]`$,

```math
1-I\preceq\sum_jS'_j+\sum_{i\in F}\Big([\text{no cell has class }i]+\sum_{j<j'}B_{ij}B_{ij'}\Big).
```

After $O'I$, the first sum has weight at most $3w(k-m)p$. For each $i$, the next term has at most $3wp$, by the adjoint of (i) summed over $j$. For the pairs, split a unit vector $v$ by the cell that has class $i$. One pair gets amplitude at most $`\sqrt{3p}\,(\lVert v_j\rVert+\lVert v_{j'}\rVert)+3p`$, so all get weight at most $(\sqrt{6wp}+2.2wp)^2$. Hence $`\lVert(1-I)O'I\rVert^2\le 9.05\,wkp`$.

Within $I$, the part of $O'$ between two placements of $F$ that differ on $i$ digests has norm at most $(3p)^i$. Summing over a row gives $`\lVert I(O'-O_0)I\rVert\le(1+3wp)^m-1\le 3.01\,wkp`$. With $r_j=3.03\sqrt{w_jkp}$, these two norms for layer $j$ sum to at most $r_j$, and the second is at most $r_j^2/2$. For $w=1$ the second is 0, and $\lVert O'-O_0\rVert\le\sqrt{3kp}+4kp$, which gives the smaller constant.

*The second stage.* Let $W$ be this stage, $W_0$ the same with $O_0$ for $O'$, and $Q$ the projector on output 1. Measuring the tuple is the same as averaging over a random sign $Z$ for each tuple, and $Z\varphi$ is valid. Write

```math
WZ\varphi=W_0Zg+e_Z,\qquad e_Z=(W-W_0)Zg+WZb.
```

The vectors $W_0g_x$ have different classes, and $Q$ does not act on the cells, so $\lVert QW_0Zg\rVert^2$ does not depend on $Z$. The true probability $\lVert QWZ\varphi\rVert^2$ exceeds it by $`2\,\mathrm{Re}\langle W_0Zg|QIe_Z\rangle+\lVert Qe_Z\rVert^2`$. So the gap is at most $4\max\lVert Ie_Z\rVert+\max\lVert e_Z\rVert^2$ in absolute value. Telescoping over the layers, $\lVert(W-W_0)I\rVert$ and $\lVert IW(1-I)\rVert$ are at most $\sum r_j$, and $\lVert I(W-W_0)I\rVert\le(\sum r_j)^2/2$. So $\lVert e_Z\rVert\le u+\beta$ and $\lVert Ie_Z\rVert\le u^2/2+u\beta$, which gives (b). ∎

### Three hash bounds

Each of the following is a mean over an ideal $h$, so we put it into the versions of our theorems in which $h$ has a key.

- **Y** is Lemma Y, with the constant 3.03.
- **R** is a cautious value. It takes $\mathrm{Clp}=k(t_1+t_2)^{1.5}\sqrt{p}$, which Unruh's bound implies, by a hybrid argument over the sessions, whenever $(t_1+t_2)^3p\le 2^{-20.6}$. It takes $\mathrm{Col}$ from Lemma Y(a). R is the more pessimistic wherever it is small: for $w=1$ and $t_1\ge 2^{10}$, the gap of Lemma Y is below $2.02R^2$.
- **M** is Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md), for capacity 512 and an ideal permutation of 1,600 bits that can be called both ways. It has the shape of Y, with further terms of order $`(t_1+t_2)^3\,2^{-512}`$, and counts one call of the permutation for each unit of time.

The tables here use Y, with R in parentheses. Section 5 of the page on sponges compares M with Y, and Section S20 uses all three for set W.

### How long is the run?

The reduction rewinds the honest parties too, so their work counts in $T$. A *step* is one call of the permutation inside $h$, or as much other work, measured in operations on 64-bit words, of which a call takes 1,875. One core makes about $2^{25.7}$ steps a second. [We count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) this work for two inputs, on the base and middle sets defined below and on set W. The provers, Check and the KEM are run with operation counters, and the signer, the reader and the oracle queries are counted from their algorithms. All entries are base-2 logarithms, for one transaction. The first four rows and the reader's are for the largest capacity, $K=1{,}022$, to which we extend the counts at 256 and 512 in a line. The means are over a full chain, on which $K$ doubles from 128 as the chain ages.

| | Base | Middle | W |
| --- | --- | --- | --- |
| Steps to sign and prove | 24.7 | 24.7 | 24.7 |
| Steps to relay and validate | 16.5 | 16.8 | 18.3 |
| Steps in a block proof over 8 or more transactions | 22.1 | 23.2 | 21.7 |
| All three | 24.9 | 25.2 | 24.9 |
| All three, mean; the same alone in a block proof | 24.6; 25.7 | 24.9; 26.4 | 24.6; 25.3 |
| Steps of the reader, at 910 to a block proof; alone | 20.3; 24.9 | 20.4; 24.9 | 20.8; 24.4 |
| Queries to $G$ and $G'$, mean | 21.9 | 23.3 | 22.0 |

Forty years at 910 transactions per block make $2^{33.8}$ transactions, but an attacker may fill the chain to its limit. So our main setting, *the caps*, has

```math
N=2^{38},\qquad T=q+N2^{26}+2^{37},\qquad T'=T+2^{70}.
```

These are allowances, set above the counts. The figure $2^{26}$ assumes block proofs over eight or more transactions, as do the allowances for $Q$ below. For $T$, $2^{28}$ would serve any lists. The term $2^{37}$ pays for the reader of one block proof, which takes at most $2^{33.8}$ steps. The time $T'$ adds one reading of the whole history, at most $2^{62.9}$ steps, or $2^{64.5}$ if lists mix types. Counted in two-input gates instead of words, the mean transaction takes up to $2^{27.0}$ steps, and [set W's figure at 1/2](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/bounds.out) moves from $2^{63.3}$ queries to $2^{63.2}$.

The lighter *forty-year setting* has $N=2^{34}$ and $T'=T+2^{57.3}$, counted at 910 transactions to a block proof. In both, honest grinding gives $q_c=N\sum 2^{b_i}$. We take $Q=q+N2^{22.5}$, or $q+N2^{23.5}$ for the middle and wide sets, whose block proofs grind up to 14 more bits at each fold, to lower their error from $2^{-116}$ to $2^{-130}$. By convention we charge 8 *units* of time for each step, to cover reversal, control and dictionaries. This supposes that garbage is kept, in $2^{75}$ to $2^{81}$ addressable qubits at 1,600 for each step, and that long inputs and cells are paid for by the block as they are read.

### Scans and mining

These allowances leave out work that other nodes repeat or that nothing reads. They also leave out wallets' scans and mining, which can be far larger. A wallet tries every transaction against each of its addresses, which takes $2^{9.1}$ steps for one address and $2^{15.1}$ for 64. The game grants each block its proof of work, but an attacker who acts among real miners and reads their blocks has their work in its run. One solution of Equihash (200, 9) takes $2^{18.7}$ steps. Neither kind of work asks $G$ or $G'$, so it enters only through $T$.

Section S20 [adds it](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/bounds.out) to Theorem E(b) for set W. At the caps and on the worst hash bound, the scans of $2^{20}$ wallets move the point of 1/2 from $2^{63.3}$ queries to $2^{62.4}$ if each has one address, and to $2^{57.5}$ if each has 64. For $2^{30}$ wallets the first figure is $2^{53.5}$, and with 64 addresses the bound is vacuous. Forty years of mining make it vacuous above about $10^{9.3}$ solutions per second. Section S18 counts calls of $h$ by tag in place of time. Mining adds nothing to that count, and scans add less.

For scans we know no other remedy, since only a trial shows whom a ciphertext is for. Mining can be taken out of $T$ if the proof of work is ideal. A failed try leaves no trace, so the reduction can skip it, and plant the answer of the try that wins.

Let a third random oracle $`G_{\mathrm{w}}`$, independent of $G$ and $G'$, be asked at points $(u,y)$, where $u$ is a header's 256-bit nonce. The points with one $u$ form a *row*. In a *try*, an honest miner draws a uniform $u$ and makes classical queries in that row. These lead it to at most $\bar{s}$ *tickets*, distinct points of the row under a tag of their own, which it asks last. A miner that finds more drops them. The try wins if the answer at some ticket lies below the target, a set of density $\delta\le 1/\bar{s}$. Tries come in batches, each made by one miner on one header between two steps of the run. The header, the target and the number of tries are classical, and are copied to a log. At the end of a batch, the miner publishes $u$ and the first winning ticket of its first winning try, if there is one, and nothing else depends on the batch.

**Claim (mining).** Let there be at most $M\le 2^{128}$ tries, whose densities $\delta$ surely sum to at most $\Delta$, and let there be $`q_{\mathrm{w}}`$ queries to $`G_{\mathrm{w}}`$ outside the tries. There is a run, in the model of Section 2, in which miners make at most $2\bar{s}\Delta+256$ tries, and a few draws for each of these and for each batch. It adds two lookups in a dictionary to each query to $`G_{\mathrm{w}}`$. It keeps the other budgets of the first run. For any event that reads neither $`G_{\mathrm{w}}`$ nor the miners' own registers, the probabilities in the two runs differ by at most $`2.01\,q_{\mathrm{w}}\sqrt{Mp_0}+(M^2+2)p_0`$.

*Proof.* Add counters that idle a try beyond $M$ or $\Delta$, and a query beyond its budget. They never act in the real run, and they keep the bounds sure in the runs below. Draw all the nonces first. They are distinct except with probability $M^2p_0/2$, and we condition on that. Let $G_1,G_2$ be independent random functions. In the real run we may answer $(u,y)$ from $G_2$ if $u$ is one of the nonces, and from $G_1$ if not.

*Hiding the rows.* In a second run, queries outside the tries get answers from $G_2$ only if $u$ has been published. There the row of a try is untouched until the try, and that of a failed try is never read again. Renaming rows of $G_2$ shows that, at any time, all registers but the miners' are independent of the unpublished nonces. So a query has mean weight at most $M/(2^{256}-M)$ on them. The two runs differ only in the answers there. The hybrid argument of Bennett, Bernstein, Brassard and Vazirani ("Strengths and weaknesses of quantum computing", 1997) then bounds the mean distance of the final states by $`2q_{\mathrm{w}}\sqrt{M/(2^{256}-M)}`$.

*Skipping tries.* In the second run, the answers at a try's $s$ tickets are uniform and independent of all else, so it wins with probability $1-(1-\delta)^s\le\bar{s}\delta$. Call a try a *candidate* with probability $\bar{s}\delta$, and draw the position of the next candidate in a batch from the geometric distribution. Only for a candidate, draw $u$, find the tickets, and let it win with probability $(1-(1-\delta)^s)/(\bar{s}\delta)$. If it wins, draw the answers at its tickets given that one lies below the target, and keep them in a dictionary that overrides $G_2$. This gives the same distribution, up to a second $M^2p_0/2$ for repeated nonces and $p_0$ for rounding in the draws. The number $X$ of candidates has $`\mathbf{E}\,2^X\le e^{\bar{s}\Delta}`$, so it exceeds $2\bar{s}\Delta+256$ with probability at most $p_0$, and then the run stops. The workspace $\mathsf{A}$ simulates $G_1$ and $G_2$, as it does all answers that have no cells, and a query to $`G_{\mathrm{w}}`$ first looks up its nonce among those published and its point among those overridden. ∎

For Equihash, the row holds the hashes from which solutions are built, and a ticket is the hash of a header with one solution. A try yields about two, so $\Delta$ is about half the number of blocks that honest miners can be led to find, on any fork. Take $\bar{s}=32$, and assume that the chain's rule on difficulty keeps $\Delta$ within $2^{25}$ on all the forks that an attacker can show. A rule that retargets reacts to luck, so it can do this only with high probability. If $M$ or $\Delta$ is exceeded with probability $\eta$, the claim holds with $\eta$ added, because the log shows whether the counters in its proof act. If the number of solutions is Poisson distributed, a dropped ticket would have won with probability about $2^{-67}$ in all. The candidates take about $2^{51}$ steps. That is negligible beside $N2^{26}$, and so are the draws for $2^{50}$ batches. At $M=2^{64}$ and $`q_{\mathrm{w}}=2^{63}`$ the claim's own term is $2^{-32}$. The claim needs a fresh nonce for each try, and does not cover miners who count up from one secret start.

### Where the bound reaches 1/2

We compare three parameter sets, for transactions with two inputs.

- The *base* set is the flat ledger's, with $\hat{\varepsilon}=2^{-113.9}$ and $\epsilon=2^{-116}$. Its stub has digests of 416 bits, and its note commitment $cm$ has 456.
- The *middle* set keeps these widths and lowers the errors to $2^{-130.5}$ and $2^{-130}$. Its wallet proof opens 151 columns in place of 128, under 19 masks in each row in place of 16, and draws the first challenge over $\mathrm{GF}(2^{128})$ in place of $\mathrm{GF}(2^{112})$.
- The *wide* set has the lower errors and also wider digests. It rests on changes that Section S9 only sketches, so Theorem A1 as stated does not cover it.

The table is for the bound on inflating the supply, spending twice or altering an approved payment, with all its terms added and its free parameters [tuned by search](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py). It gives, at the caps, the $\log_2q$ at which the bound reaches a given value, rounded down. The last column is instead the logarithm of the bound's least value, for small $q$.

Besides Section 4 and the clock, there is a third way to rewind, the *flat energy* of Section S4. All our figures for it use that section's option of *hits*, which leaves collisions on $cm$ to a fast finder, Peek, and aims the slow Find at all 512 bits of $h$. Section S5 evaluates a third change to the ledger.

| Ledger and rewinding | Base, 1/2 | Middle, 1/2 | Wide, 1/2 | Middle, $2^{-10}$ | Middle, least value |
| --- | --- | --- | --- | --- | --- |
| Pins, Section 4 | 51.0 (48.1) | 51.0 (48.1) | 62.8 (62.0) | 43.4 (38.0) | −25.1 (−18.1) |
| Pins, flat energy | 55.2 (48.8) | 63.0 (48.8) | 63.0 (62.8) | 58.5 (38.3) | −27.4 (−18.3) |
| Pins, clock | 55.2 (55.2) | 63.0 (63.0) | 63.0 (63.0) | 58.5 (58.3) | −26.1 (−16.8) |
| Searched key, Section 4 | 55.2 (48.8) | 62.9 (48.8) | | 58.2 (38.3) | −17.6 (−16.7) |
| Searched key, clock | 55.2 (55.2) | 63.1 (63.0) | | 58.5 (58.4) | −17.6 (−16.4) |

In the columns for 1/2, the round errors set a limit near 55.2 on the base set and 63.0 on the others. Entries well below these are held back by the hash terms, which grow with the reduction's running time. With the clock, both of the main page's ledgers reach the limit of their round errors without wider digests, even under R. For pins this is robust: the entries at 1/2 move by less than half a bit if the honest work or the units per step grow 500-fold.

A lighter load helps the slower rewinding. In the forty-year setting, the first row becomes 54.2 (53.7) on the base set and 55.1 (53.9) on the middle one. In the other direction, the attacker's classical work counts in $T$ too. With pins on the clock, the middle set stays within 1/2 for $2^{75}$ ($2^{74}$) classical steps beside $2^{60}$ quantum queries.

### How wide must the digests be?

To see the terms one at a time, we fix the free parameters, for the ledger with pins.

- *On the clock:* $\bar{\varepsilon}=1.25\hat{\varepsilon}$, $`\mathsf{e}_1=0.8`$, $`\mathsf{e}_2=0.85`$, $\zeta=0.06$, $C=8$, $\mathsf{b}=1/4$, $\delta=2^{-40}$, $\delta_c=\Lambda^2\bar{\varepsilon}/16$ and $\mathsf{l}=2^{28}$. The main term is $7.1q^2\hat{\varepsilon}$ on the base set and $6.9q^2\hat{\varepsilon}$ on the middle one.
- *On the flat energy,* in the letters of Section S4: $\mathsf{x}=24/(2^{20}\hat{\varepsilon})$, $\mathsf{l}=1$, $\mathsf{e}=0.55$, $`\mathsf{e}_2=\mathsf{e}_1+0.1`$, $\bar{J}=18$, $\zeta=0.2$, $C=1$, $\mathsf{b}=1/4$ and $\delta=2^{-64}$. The main term is about $12.6q^2\hat{\varepsilon}$.

Block proofs add $4q^2\epsilon$. [We evaluate](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) these *fixed choices* at the caps, with $q=2^{54}$ for the base set and $q=2^{62}$ for the middle one, and show the latter. Each row is one of our programs. If its term in the bound exceeds $2^{-8}$, then it achieves the gap or probability shown, with stages that take the times shown. The next column gives the least width at which the ideal values keep the term below $2^{-8}$. Corollary Q′ adds a second Fill and Find, which have terms of their own.

| Program | Rewinding | $\log_2$ of times | $\log_2$ of gap or probability | Bits needed | Bits used |
| --- | --- | --- | --- | --- | --- |
| Entry game on the stub's digests | clock | 74, 101 | −50.2 | 273 (403) | 416 |
| | flat | 74, 126 | −50.5 | 308 (480) | 416 |
| Fill's game on Merkle nodes | clock | 142, 137 | −20.0 | 446 (466) | 512 |
| | flat | 155, 152 | −21.7 | 488 (510) | 512 |
| Collision finder on $cm$ | clock (Find) | 142 | −12.4 | 439 | 456 |
| | flat (Peek) | 76 | −162 | 390 | 456 |
| Collision finder on nullifiers and ids | either | 73 | −8 | 228 | 254 |

The oracles' names need 238 of their 256 bits on the clock, and 244 on the flat energy. So only one width falls short: under R, the flat energy needs stub digests of 480 bits against 416. That is why it stops at 48.8 in the first table.

Could the same proof reach $q=2^{128}$? We call this the *strict* setting, and give it round errors of $2^{-262}$ and $2^{-260}$. Even on the clock, our reduction then takes $T_2=2^{238}$ units. To pay for that running time, the nodes need 734 bits under hash bound Y, and a sponge needs a capacity of about 734 under hash bound M. Our $h$ has 512, so this reduction gives no bound there.

### The price of the search

With a searched key, Theorem A2 adds three collision finders that run the search. However small the attacker, each takes $2^{129.7}$ calls, or $2^{132.7}$ units. They must guess where on the chain to look, so the bound multiplies their success by large weights. At the caps and the base widths, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/key_finders.py) these terms under Y.

| The finder looks for | Bits | Weight | Term |
| --- | --- | --- | --- |
| two openings of a note commitment (case X2 of Lemma 17) | 456 | $2^{40}$ | $2^{-17.6}$ |
| two colliding calls anywhere in the witnesses (case X1) | 512 | $2^{75}$ | $2^{-38.6}$ |
| two keys for one encrypted witness | 512 | $2^{42}$ | $2^{-71.6}$ |

The first term sets the least value of the bound under Y. It grows as the cube of the search time, so the bound is vacuous if the search costs 64 times more than we charge. Three more bytes of $cm$ lower this term to $2^{-41.6}$.

The rewinding of Theorem D runs the search too, forward and back in each turn of Amp before Fill. On the clock, for the middle set at $q=2^{62}$, there are about $2^{17}$ such turns, and the first stage of Fill's game takes $2^{149}$ units, against $2^{142}$ with pins. The nodes need 469 (488) of their 512 bits.

### Parallel attackers

A sequential attacker brings the bound to 1/2 at $q^2=2^{126}$ on the wide set. By Section S2, we can hope for $qD_q=2^{126}$ when the queries come in layers. Here we assume that the wide layers come at times fixed in advance, that $D_q$ bounds all of the attacker's layers, and that our programs multiply the work and the depth of a run by the same factor. For the flat energy we take the honest parties' depth to be $2^{55}$ layers. The clock's entries assume more, that their work is arranged in $2^{39}$ layers. By (M), they charge every layer of the line, honest or not, the width of the widest, which is what holds the clock back at $D_q=2^{32}$. [We count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out) $2^{54.8}$ layers if transactions are made one by one on a serial signer, and at most $2^{37.7}$ if those of a block are made side by side. Here the clock takes $\mathsf{l}=2^{16}$ in place of $2^{28}$, so Lemma S1.5 needs $T_0\le 327$ layers, and the test of validity takes 42.

[The table](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) gives $\log_2qD_q$ at 1/2 under Y, for pins on the wide set, at the caps, with names of 33 bytes. Each entry is for the clock and then the flat energy. The middle column uses Claim (few lookups) of Section S2. The last rests on the sketch in Section S6, whose $T$ includes the whole reader.

| $\log_2D_q$ | History as on the main page | With $sid$, so $\Gamma=1$ | With no $zid$ |
| --- | --- | --- | --- |
| 32 | 102.5, 107.5 | 115.2, 120.0 | 124.1, 125.1 |
| 40 | 114.8, 115.5 | 125.8, 125.7 | 126.0, 125.7 |
| 48 | 123.1, 123.0 | 126.1, 126.0 | 126.1, 126.0 |

With the main page's history, it is the name term that holds the figures down, since $\Gamma=2^{38}$. The ledger with a searched key has $\Gamma=1$ already. On the middle set and the clock, with names of 32 bytes, it reaches 124.5 at $D_q=2^{40}$ and 126.1 at $2^{48}$. Its key searches do not become shallower with the attacker, and stay about $2^{128.6}$ deep.

## S6. Other ways to fix the history

The digest $zid$ lets the reduction measure a transaction's history with no assumption on $h$. With pins it has a price, because it must cover the earlier block proofs, from which the pins are read. A wallet proof then shows which blocks lie below its *anchor*, the state of the chain that it cites, and becomes invalid if any of them changes. Could we measure the history through the hashes that the ledger already has?

We can, if we pay with one more collapsing game. With pins, a leaf of the note tree is a commitment $cm$ to some of its maker's *ports*, the public inputs that travel off chain in a proof body. Once the leaves have been measured, these ports lie in preimages of classical digests. So a program that notices when we measure them too has won the collapsing game, with one session for each leaf.

### A game with many sessions

Keep the pins, but as in Section 6 let $zid$ cover only the leaves and the nullifiers of each *epoch*, a period of about a month. Let Rd also read the string $G(pid)$, which gives the pins' matrix, and let $N'$ bound the leaves of a chain in $\Pi$. Each of its at most $N$ transactions adds one leaf for each output, and the note tree has room for $2^{39}$. We change three definitions.

- The predicate Sel, which selects the transactions that we may rewind, is $`\Pi\mathsf{X}_{z_1}`$ with one more test. The run's output must agree with $Z$ on the statement, the tables, and the leaves and nullifiers below the anchor. By Cons, this test holds on $\Pi M_Z$.
- A label also holds the whole input of each leaf's hash under cm. The projectors $`\Pi_{\lambda}`$ and $`\Pi_{\mathsf{s},\mu}`$ test that these are the inputs that Tie hashes, on the bodies that Bd reads from the block proofs in *out*.
- In a *sound* label, each input must hash to its leaf. This replaces the condition that the transactions in $Z$ pass *Tie*, the test that ports match their transaction.

**Claim (many sessions).** With these changes, Sections 4 and 5 hold under their own hypotheses, with one more term in Lemma 7. It is $N_0\sum_i\gamma_i$ times the gap of one program in the $N'$-session game on $`h_{\omega}`$, the truncation that gives $cm$. The program's stages take the times of an entry game.

*Proof.* We add one step at the start of the proof of Lemma 7, which measures the inputs before any message. Draw a round $i$ in proportion to $\gamma_i$. As in an entry game, keep the branch where the candidate is selected, and measure $z_i$ and Rd. Then copy the inputs to $N'$ fresh registers. These are preimages of the leaves in $Z$. For Sel implies $\Pi$, in which Bd gives every transaction of *out* a body that passes Tie, and Tie computes each leaf of *out* from its input. The added test makes the leaves below the anchor those of $Z$. Registers that are not needed, and all of them on the branch that was dropped, hold a fixed preimage. The second stage erases the copies and runs Test. The entry games themselves now measure the inputs in their first stage. ∎

Lean has this bound as `sessions_entry`. A hybrid argument reduces the game to one session. Draw a session at random, measure those below it, and hand over that one alone. This program has $1/N'$ of the gap. Lean has this as `sessions_games`, which takes as a hypothesis that the inputs are preimages on Sel.

No digest names the block proofs any more, but every turn now runs the reader on the whole chain. The new game is also on a short digest. Take the base set at the caps, with the clock's fixed choices and $q=2^{54}$. [We compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) that the game has a weight of $2^{42}$, $2^{39}$ sessions, and stages of $2^{74}$ and $2^{102.2}$ units. Keeping its term below $2^{-8}$ then takes 299 bits under Y but 485 under R, and $cm$ has 456.

### No history digest (a sketch)

We can go further and drop $zid$. Start from the Merkle roots that the statement already has, those of the note tree and of the *epoch trees* of nullifiers, and measure downward one level at a time, as [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) (Claim 6.5) do to show that Merkle trees are collapsing. Rd reads only the type, the statement and $G(pid)$. The label holds the trees of the run's output, pruned at nodes that show the digest of an empty or padding subtree. This leaves at most $2N'$ sessions on each of the 39 levels. Unless the run shows a collision, only such subtrees are pruned, so the label keeps all the leaves and nullifiers of these trees. Beside the term of the claim, Lemma 7 then gains $39N_0\sum_i\gamma_i$ times the gap of one program on $h$, which draws its level at random.

This variant keeps the flat ledger's statement and the keys for its prover's randomness, and has none of the drawbacks of $zid$. It pays with two games and with the reader in $T$. Under Y that costs little: for the middle set on the clock, at the caps, [the bound reaches 1/2](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) at $2^{62.9}$ queries, against $2^{63.0}$ with $zid$. Under R, again on the clock and at the caps, the bound stays above 1/2 for the base and middle sets, though the wide set still reaches $2^{63.0}$.

## S7. The changed ledgers in circuits and bytes

Theorems A1 and A2 assume circuits that express the changed relations. What must be added to the flat ledger's circuits? Very little. A pin is a linear function of a hash output, and the encrypted witness is an XOR with one, so each takes a few more hash calls and linear equations. For two inputs, either change adds about 0.7 kB to a proof body of 710 kB.

We use the letters of Sections 5 and 6 and of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), and start from the constraints in [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md). A transaction has $n$ inputs and $n$ outputs, and each input makes $K$ *absence proofs*, called reads on those pages, that it was not spent in a past epoch. The witness lies in rows of bits, divided into *lanes* of 64. In and Out are the input and output of a hash call, and a bit is *tied* if a linear equation fixes it.

That supplement's Lemma R says that its constraints express the relation. Its Lemma S2.1 says that the block proof's constraints express Tie and *Check*, the verification of a proof body. We extend both. [The prototype for set W](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/) has both changes, in its wallet proof, in its block proof's constraints and on a test chain (Section S21). [A second one](../../code/quantum-proofs/quantum-ledger-reductions-segments/six-round/) puts them under the six-round proof of the base and middle sets.

### Constraints for pins

Recall that the pin of a 32-byte seed is $\mathrm{hd}\oplus\mathsf{M}(\mathrm{ky}\Vert\mathrm{sp})$, where hd, ky and sp are parts of the seed's hash and $\mathsf{M}$ is a public matrix over $\mathrm{GF}(2^{64})$. A note has three ports. They are an owner string $ow$ of 208 bytes, the 72-byte pin $tv$ of a seed $rv$, and the masked value $vx=v+\mathrm{ky}(rv)\bmod 2^{51}$, with $\mathrm{ky}(rv)$ read little-endian. So $cm$ now takes three calls. The port $B$ encrypts the *plan*, the payment that the signing device approves. We add these constraints.

- *Pins.* Read each lane in the subfield $\mathrm{GF}(2^{64})$ of the proof's field $\mathbb{K}$, on the basis $`\zeta_0,\ldots,\zeta_{63}`$, and let $`\zeta_{64+z}=\zeta_{64}\zeta_z`$. The ledger's identifier $pid$ covers this choice. A pin is then 576 bit equations, with public coefficients, on copies of bits of Out.
- *Values.* Each $vx$ takes one integer adder, on two lanes that are zero above their 51 bits. Its sum is tied on bits 0 to 50 only, which reduces it modulo $2^{51}$. That makes $2n$ more adders.
- *Ranges.* The amounts $v,v',w,cap$ and the last anchor $`l_{\mathrm{max}}`$ no longer stand in any In, but their high bits are still fixed to zero. Every bit of $B$ and of each $tv_j$ is tied.
- *No free bits.* In a pin's call, the constraints fix the 64th byte, the second 64-byte argument and all zero lanes. One free bit would double the number of seeds, and cost two of the 63 bits of Lemma 12.

A mechanical check of the circuits must confirm the last two items. In the prototype, [unit propagation over the tables](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/payment/test_census.cpp) fixes every bit that a constraint reads from the declared free bits, and [each call on a seed](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/payment/test_idle.cpp) has 256 free input bits. The added ties are XORs of values that the supplement's equations can refer to, so its Lemma R carries over.

The block proof's constraints grow in three of their groups. The *formats* fix $n$, the new zero lanes, and bits 51 to 63 of each $vx_j$ as zero. The *copies* put $id$ and $a\Vert j\Vert pid$, which are public, into the calls under pn and cm, and $vx_j$ into the last lane. The *cuts* take each output's $`cm'_j`$ from Out. In the proof of the supplement's Lemma S2.1, a bit of In may now also be forced by a public value, and the rest is unchanged.

### Laying out the word

The read needs the proof to contain an inner product of a challenge with the secret word $\Omega$. The wallet proof already sends a combination $g$ of its committed polynomials $f_i$, under the first challenge. So it is enough to put the word at fixed coefficients of the $f_i$, as Lemma 6 shows.

Each $f_i$ lies over $\mathrm{GF}(2^{16})$, and packs rows of bits as its *components* $(u,p)$, with $`u<16`$ and $`p<\mu`$. The challenge lies in an extension of degree $s$, with basis $\kappa_p$. We need $\mu,s\ge 4$. The first $t'$ entries of every row are masks, and we use the next one, $`I^{*}=t'<62`$. A mechanical check must confirm that no other equation reads it.

With pins the word is $3n+1$ seeds, or $4(3n+1)\le 196$ lanes. If the word is the searched key, it is four lanes. For each lane take an $f_i$ whose components with $`p<4`$ are all committed rows. Each block of 8,192 rows has 64 such polynomials. Put bit $16p+u$ of the lane at entry $`I^{*}`$ of component $(u,p)$. Linear *cross equations*, which cover two lanes each, tie these entries to copies of the bits that the hash calls read. A dummy input copies its unused seeds.

The symbol $\mathsf{y}$ is the sum over $`p<4`$ of $\kappa_p$ times the coefficient of $g$ at $`(p,I^{*})`$. The test of validity, Val, reads four coordinates of each $\Omega_i$. With pins it takes fewer than $n(2K+11)$ calls and $n(K+1)$ searches in an index of $Z$.

The new equations avoid the masks. So the messages are unchanged, and so is the flat ledger's Theorem L, with its zero knowledge. This layout is for the six-round proof at half the code's distance, and Section S14 has one for seven rounds. As in the flat ledger, a prover must never use the same randomness under two sets of challenges. Here that would reveal lanes of the word.

### Constraints for the key

The short witness $sw$ has $184+240n$ bytes. The first 184 hold $vk,uw,k,\theta$ and a lane for each of $`w,cap,l_{\mathrm{max}}`$. For each index, the next 240 hold the input's $bl,nk,rcm,s$, its maker's $a$, a lane for $(v,\beta,\text{real})$, the output's $ow$, and a lane for the output's $v'$ and the input's $j$. These two lanes use $51+12+1$ and $51+8$ bits. Spare bits are 0, so the encoding is injective.

The new ties are again XORs, and one gate for each input sets $\beta=e$ on a dummy. So the supplement's Lemmas R and S2.1 carry over. In the call on the key $ke$, the constraints must fix every input bit except the 256 of $ke$, and a mechanical check must confirm this, as [one does](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/payment/test_idle.cpp) for the prototype. Each further free bit would lengthen the search by a factor $\sqrt{2}$.

Lemma 17 needs to know which hash calls the classical proof compares. The table lists them, by the steps (i) to (iv) and the events of Section 4 of the flat ledger's theorems. Its events are inflation (Sup), a double spend or a repeat (Dbl), an altered payment (Dev), theft (Thf), a lost output (Lost) and a frozen note (Frz). We write c for a call that is seen in the clear, w for one in a witness, and M for the call of a leaf's first maker. The cases are a collision on 64 bytes (X1), one on $cm$ (X2), and one on 254 bits between clear calls (Sc).

| Step | Calls compared | Case |
| --- | --- | --- |
| (i) | Merkle nodes, and leaves of epoch trees: w with c | X1 |
| (i), (iii) | $cm$ of an input or output, with M | X2 |
| | $ow,pk,ak,nk$: any two of w and c | X1 |
| (ii) | the transaction id, and the short hash of $B$: c with c | Sc |
| | $B,D$: w with w, or with the device's log | X1 |
| (iii) | none, since nullifiers and $id$ are compared as values | |
| (iv) | short hashes of ports and of $y_f(o)$: c with c | Sc |
| | calls under nf or dm: w with c | X1 |
| | $cm$ of the opening $o$, with M | X2 |
| Sup, Dev | $cm$ of an unspent $o$, or of one with $c(o)=c_i\ne 0$, with M | X2, then X1 |
| Thf | $kd,vk$: w with c | X1 |
| Lost | none, since a scan's trials are compared as values | |
| Frz | calls under nf, dm and nm: c with c | X1, Sc |

### Costs

With pins, an input takes 53 calls in place of 50, and the plan takes $1.5n+129$ in place of $2n+131$. The key's costs follow from the length of $sw$ and a 64-byte hash, at 136 bytes per call. [We compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/toys/pins_price.py) both. For comparison, checking the signature takes about 12,000 calls.

| Inputs, $n$ | 2 | 4 | 8 | 16 |
| --- | --- | --- | --- | --- |
| Flat ledger: calls in the relation, without signature and absence proofs | 235 | 339 | 547 | 963 |
| Pins: the same | 238 | 347 | 565 | 1,001 |
| Pins: extra calls in Check and Tie | 15 | 28 | 52 | 100 |
| Pins: extra bytes of ports | 736 | 1,440 | 2,848 | 5,664 |
| Key: extra calls in the relation, and at most as many in Check | 6 | 9 | 16 | 31 |
| Key: extra bytes of ports | 728 | 1,208 | 2,168 | 4,088 |

For two inputs, the new calls fit in the existing rows. So at $K=256$ either change [takes](../../code/quantum-proofs/quantum-ledger-reductions-segments/six-round/run.out) the body from 710 to 711 kB on the base set, and from 814 to 815 kB on the middle set. (The prototype fills its ports to whole words of 16 bytes, so the key's 728 become 736.) With more inputs they can take one more block of rows, which adds 16 kB on the base set. Transactions, stubs and memos keep their sizes. A block header gains 32 bytes, and with pins an address for ML-KEM-768 grows from 1,248 to 1,320 bytes. With the key, validators and wallets hash each leaf and nullifier once more, into $zid$. To approve a payment, the prototype's device makes [56 calls of the permutation](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/out/pins-tags.out) with pins and [37](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/out/key-tags.out) with the key, beside about $10^5$ for one signature.

Each further call of Check or Tie adds 25 lanes to a payment's slot in the block proof. At $K=256$ these fit in the base set's format for 910 payments. So [the block proof](../../code/shared/keccak-block-proof/means.out) has 311 kB in all three ledgers, and a payment leaves 908 bytes on chain.

### Pads

Both ledgers encrypt with one-time pads, and the *host*, the computer that builds a payment, keeps no state. So we must check that an honest host never puts one pad on two plaintexts. We leave aside the event that two random values coincide.

With pins, the seed $\theta$ of $B$ and each payee's $rcm_j$ come, under separate labels, from the host's key $ck_0$. That key hashes the whole openings of the inputs, rather than their positions on chain, so equal seeds mean equal plaintexts. Each $rv$ is a part of the hash of its note's $rcm$. The change's $rcm_0$ depends on the hash $\eta$ of the first entry of the *memo*, which tells a payee about their note. This is new for each plan as long as the host makes that entry from $ck_0$, so memos cannot be optional or come from someone else.

One pad is used twice on purpose. If a plan is proved under two fees, its change has two values, and the two $vx_0$ differ by the public difference of the fees. That is why this pad is added rather than XORed. A seed must never be pinned under two matrices, which would reveal ky and sp. With the key, equal $ke$ means equal $ck_1$, which hashes even the unused fields, and so the same statement, salt and $sw$.

Pins do expose more than the flat ledger, where $B$ and $ow$ are digests. Now $B$, $ow$ and $vx$ are ciphertexts, which relays see and which partly reach the chain. Whoever learns $\theta$ can read the spent leaves, $w$ and $cap$. Likewise $rcm$ gives the payee's address, $rv$ the value, and the account's key $ok$ the change address. Payers also see the blinded account digest $ak$. Pins are unsalted, so one search tests all those with one tag. For an ideal hash and $2^{36}$ notes, Grover's algorithm finds a seed for one of our pins in about $2^{110}$ calls. On the other ledger, a guessable $ke$ reveals all that a prover sees.

Do the pins need to bind? [A model of our ledger](../../code/quantum-proofs/quantum-ledger-reductions/models/pins-ledger/some_word.py) shrinks seeds to 7 bits and accepts a proof if any word is valid. In 800 random runs, it never inflates the supply or repeats a commitment. If we truncate the pin of the value, the nullifier key or the owner so that it no longer binds, the model inflates in all 25 runs.

### Reorganizations, upgrades and new validators

With pins, a reorganization below its anchor invalidates a wallet proof (Section S6), but the wallet can prove again without a new approval.

The flat ledger's Lemma 1 says that pruning changes no verdict, and under its own hypotheses it holds on both ledgers. A pruned validator must also keep $zid$ with each anchor that it keeps, and the ends of the hash chains behind it with its undo data. Each new link hashes data that it still holds: the block in hand or, with the key, the new leaves and, when the anchors' index passes $f$, the set $F_f$. So its state is still a function of the list of blocks.

Upgrades that are fixed in advance and meet Lemma B(a) of the flat ledger's supplement are part of the fixed code, with maxima over all types, as long as validators do not prune across them. Section S8 below lists what an upgrade must keep. (With the key, an upgrade that moved an anchor's epoch would need validators to keep both of the hash chains behind $zid$.)

A *joiner* is a new validator that is served fresh block proofs of old blocks (Section S4 of the flat ledger's supplement). With pins, $zid$ names the original block proofs, so we expect only the classical result to cover a joiner, unless $zid$ covers only leaves and nullifiers, or is dropped, as in Section S6. We have not treated joiners on those variants. With the key we can prove the quantum result too.

**Claim (joiners, with the key).** Under its own hypotheses, Theorem A2 holds for a joiner, apart from freezing. Here the proofs served must obey (Pl) and list at most $N_1$ records each, and the joiner tests their types. The time $T$ must cover making these proofs, and $T'$ the readers of $N$ full lists.

*Proof.* End the run with the joiner. For each transaction, the output gives the $st$, the step and the index in the first verified proof that lists its record, and it drops proofs that serve no transaction. Theorem S and the local test of Section 4 never use that lists partition a block. The joiner asks for both hash chains of $zid$ itself, so Cons gives Lemma 5. The rest reads bodies only through Bd. ∎

[We count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out) $2^{71}$ to $2^{72}$ steps for those readers, against the $2^{70}$ of the caps, so the figures of Section S3 do not apply to a joiner as they stand.

## S8. The assumptions in one place

What do Theorems A1, A2 and E rest on? We follow Section S8 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), which sorts its assumptions into three boxes. Its entries stand unless we replace them here. We do not need its restriction to classical attackers, its work factors, its term $\mathsf{del}$, or Theorem 2 of [the classical ledger theorem](../systems/ledger-theorem-no-oracle.md), which serve only classical statements and stages.

**(a) Published notions.**

- *The hash.* The collapsing game is [Unruh's](https://eprint.iacr.org/2015/361) (Definition 22), with keys and sessions as in [Unruh's later paper](https://eprint.iacr.org/2016/508) (Definitions 7 and 8). We use it on $h$ and on $h_d$, the truncation in a stub. We use collisions on these, on $`h_{\omega}`$ and on 254 bits. Following [Rogaway](https://eprint.iacr.org/2006/281), we assume no value for either. The bounds carry the success of our explicit programs as terms.
- *Signatures.* The term $\mathsf{euf}$ is for a quantum forger with classical signing queries, as in Definition 15 of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346), for perfectly correct schemes. It is multiplied by the number $U$ of accounts. Their seeds are hidden by Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).
- *The KEM.* Its mean failure rate $\mathsf{cor}$ is as in Definition 2.8 of [Xagawa](https://eprint.iacr.org/2021/1323). Each address costs $`\Lambda_1^2\,\mathsf{cor}`$, where $`\Lambda_1=2q'+\sqrt{q'_c+1}\le 2T+1`$ if $q'$ superposed and $`q'_c`$ classical queries ask for the encryption's randomness. FIPS 203 gives ML-KEM-768 the rate $2^{-164.8}$, a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). At $q'=2^{63}$ we have $\Lambda_1\approx 2^{64}$, which makes about $2^{-36.8}$ per address.

Two options add to this box. Section S15 of [the supplement on set W](quantum-ledger-reductions-set.md) allows signature schemes that may refuse to sign. It takes $\mathsf{euf}$ from Definitions 7 and 8 of [Devevey et al.](https://eprint.iacr.org/2023/245), and the refusal rate $`\mathsf{cor}_S`$ from Section 2.2 of [Kosuge and Xagawa](https://eprint.iacr.org/2025/904). Its bound on freezing also has $\mathsf{tuf}$, a program's success in making the signer refuse (Theorem K4(c)). For privacy, Section S17 of [the supplement on memos](quantum-ledger-reductions-memos.md) needs $\mathsf{pm}$, the largest probability of any one encryption key ([Duman et al.](https://eprint.iacr.org/2021/1351), Section 3). [The page on privacy](quantum-ledger-privacy.md) lists its other assumptions.

**(b) The model.** The oracles $G$ and $G'$ are quantum random oracles with a tag for each use, which we simulate as [Zhandry](https://eprint.iacr.org/2018/276) does (Lemmas 2 and 4). Both $pid$ and $h$ are fixed before them. Section 2 sets the rest: fixed code with no advice, parties that can be run backward, classical calls to devices, flags on classical queries, exact gates and quantum-addressable dictionaries. The clock also needs (M), (Wt), $b_i\ge 3$ and nested sets of grinding bits. Layers need parallel access to memory and a fixed schedule. Claim (mining) adds a third oracle, miners as it describes them, and its bounds $M$ and $\Delta$.

**(c) The system.** The following must hold from block 0 on, for every type ever admitted.

- Block proofs obey (Pl), which fixes the places of calls and puts the shape at step 0, and have the round-by-round soundness (RB).
- The digest $zid$ is in statements, headers, the host's key $ck_1$ and its caches. Validators ask and log each block proof's last digest $st$, and blocks are read only as bytes or names.
- The chain stays within the limits $N$, $N_1$ and $N_F$, and within $2^{25}$ blocks. Figures that use $sid$ need (Sid1) and (Sid2), and those for layers need shapes within the limits on lookups of Section S2.
- Challenges are drawn as in Section 5. With pins, the ranges of that section are enforced and hosts test Tie. With the key, the relation has the encrypted witness of Section 6.
- The circuits have the constraints of Section S7 and pass its mechanical checks. With pins this holds for every $\mathsf{M}$, and the tables hold the one matrix that $pid$ gives.
- Upgrades are fixed in advance and meet Lemma B(a) of the flat ledger's supplement. They keep the ports, Tie, $\mathsf{M}$ or the encrypted witness, and the hash chain of $zid$. Validators do not prune across an upgrade.
- For freezing, honest block proving fails only by running out of nonces. A round allows $2^8$ times the tries that it needs on average in a block proof, and $2^{11}$ times in a wallet proof. The next block's header can meet any consensus rule on timestamps.

**Imported results.** We use the following, with their hypotheses.

- From [the quantum bound for logged proofs](logged-pcd-quantum-bound.md), Lemmas 1, 2 and 6 and Appendix A(a), with Section 1 of [its supplement](logged-pcd-quantum-lemmas.md).
- From [the flat ledger's theorems](../systems/flat-ledger-theorems.md), Lemmas 1 and 2, Theorem L with its challenge $\alpha$ taken raw from the oracle, and steps (i) to (iv) of the proof of Theorem A. From their supplement, Lemmas B(a), R and S2.1, and the parts *Steps*, *Folds* and *Descent* of Theorem S2.2.
- For set W, Theorem 1G and Lemma 4 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), and the published count (j) in Lemma S16.1. Its circuits must also have the constraints, and pass the checks, of Sections S14 to S16.

**Challenges in the history.** We never assume that the history is independent of the challenges. If $Z$ holds the challenges of other transactions, these are just strings in a classical label, and the rewinding for one label has filters only at that label's own points. If $Z$ holds a transaction's own challenge, say copied into a memo, Lemma 3 still applies, since it never looks at the content of $Z$. Later blocks and the transaction's own block proof certainly depend on its challenges, but they are not in its label, and are rewound with the rest.

## S9. Wider sets and their classical bounds

The flat ledger's classical bound on inflation, double spending and altered payments has 112 bits, meaning that it reaches 1/2 at work $T=2^{112}$. What would 120 or 128 bits cost? In bytes, not much. We compute that 128 bits add about 15% to a payment's proof body, and as much to its on-chain bytes in a full block, without the memo. They also take a slower block prover and several changes of format, some of which we only sketch.

This section is about [the flat ledger](../systems/flat-ledger-theorems.md) itself, with neither pins nor a key, and uses its letters and its Theorems A (safety), B (privacy) and C (extraction). Attackers are classical and oracles are ideal. The 112-bit set is the base set of Section S3, and the 128-bit set is its wide set.

The digests are so wide because the classical extractor replays the run, which squares the work. In Theorem C, a round with $b$ grinding bits and a digest of $\mathsf{n}$ bits contributes about $T^22^{-b-\mathsf{n}/2}$. At $T=2^{112}$ and $b=18$ this calls for 52 bytes, and each further bit of security takes four more bits of digest.

### Three classical hash bounds

Claim 1 of TurboSHAKE's designers, [Bertoni et al.](https://eprint.iacr.org/2023/342), is that an attack with $\mathsf{N}$ calls, in a single-stage game, succeeds with at most its probability against a random oracle plus $1-\exp(-\mathsf{N}^2/2^{513})$. Theorem C asks instead for a *work factor* $W$, such that a collision finder succeeds with probability at most its expected time over $W$. For a truncation to $\mathsf{n}$ bits, we apply the claim in three ways.

- **L** uses only that collisions have probability at most 1/2 at work $2^{\mathsf{n}/2}$, which gives $W=2^{(\mathsf{n}-1)/2}$. This is the flat ledger's own choice.
- **P** uses only the designers' stated strength, that work over success is at least $2^{\mathsf{n}/2}$, which gives $W=2^{\mathsf{n}/2-1}$.
- **C** uses the claim at every amount of work, through Lemmas 4(i) and 5 of [the classical ledger theorem](../systems/ledger-theorem-no-oracle.md), and directly for collisions of nullifiers. It allows shorter digests, and goes beyond Theorem C as stated.

The claim implies L's hypothesis up to 509 bits. At work $2^{\mathsf{n}/2}$ a random oracle gives about $1-e^{-1/2}$, and the claim adds $1-\exp(-2^{\mathsf{n}-513})$. The sum is 0.45 at 509 bits and 0.51 at 510. So for 511 bits we use work $2^{255.25}$ instead, where the sum is 0.46.

### Three sets

[We compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/classical_dial.py) the following for two inputs and $K=256$, with all terms of the bound added and $Q=T$. Bits and logarithms of work are rounded down. The sizes of block proofs come from a model, which is within 2% of [the 112-bit set's proofs](../../code/shared/keccak-block-proof/means.out), and which we scale to match them.

| Set | 112 | 120 | 128 |
| --- | --- | --- | --- |
| Columns opened, $t$ | 128 | 140 | 151 |
| Columns committed, $\ell$ | 65,536 | 64,960 | 65,232 |
| Degree $s$ of the first challenge's field | 7 | 8 | 8 |
| Grinding bits in round 1 | 19 | 19 | 21 |
| $-\log_2$ of the errors of rounds 1 and 6, before grinding | 96.0, 93.9 | 112.0, 102.4 | 112.0, 110.5 |
| $-\log_2\epsilon$, for the block proof | 116 | 124 | 130 |
| Bytes in a stub's digest (under C) | 52 (46) | 56 (49) | 61 (52) |
| Bits of $cm$ | 456 | 480 | 511 |
| **Bits under L** | **112.1** | **120.1** | **128.1** |
| Bits under P; under C | 111.9; 112.2 | 119.8; 120.5 | 128.1; 128.0 |
| $\log_2T$ at which the bound is $2^{-20}$, under L | 93.5 | 101.8 | 109.2 |
| Proof body, kB | 710 | 777 | 814 |
| Block proof for 910 payments; for 75, kB | 311; 253 | 338; 273 | 371; 303 |
| On-chain bytes per payment, at 910 per block (under C) | 908 (872) | 967 (925) | 1,048 (994) |
| The same at 75 per block, under L | 3,935 | 4,241 | 4,681 |

In every set, rounds 2 to 5 grind 18 bits and round 6 grinds 20. Decoding is at half the distance, $2A=\ell+k$, by Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) The required memo adds 1,168 on-chain bytes. The 128-bit set allows the block prover 2.5 times the coding time per committed lane of the other two. At their time per lane, its last two entries would be 1,157 and 5,992.

The time $T$ includes the reader, for which the flat ledger allows $2^{73}$ steps on the fullest possible chain. With every step counted as a query, this allowance keeps the two wider bounds from falling below about $2^{-49}$ and $2^{-56}$. The table does not cover the signature scheme or the KEM. At $T=2^{128}$ the privacy bound of Theorem B is vacuous, and so is Theorem A's bound on theft with SLH-DSA-128f, whose seeds have 16 bytes.

[Set W](quantum-ledger-reductions-set.md) uses stronger coding results, and has 120.2 bits under L with a body of 366 kB and 870 on-chain bytes. If the oracles are [chains of one-block hash calls](chained-blake2b-oracles.md) on a weakly ideal cipher, [we compute](../../code/quantum-proofs/chained-blake2b-oracles/bits.out) 119.2 bits for W and 111.1 for the 112-bit set.

### What else must grow

As $T$ nears $2^{128}$, every 32-byte hash that must not collide reaches its birthday bound. The table shows how the 128-bit set widens each, and the bits that it would have under L if that one were left alone.

| Value | Bits if left at 32 bytes | In the 128-bit set |
| --- | --- | --- |
| Nullifiers $nf$, plan identifiers $a$ and transaction ids $m$ | 125.2 | 34 bytes, with 270 free bits |
| Digests under $G$, of types and statements and in its own chaining | 126.6 | 64 bytes (sketched) |
| Nodes, states and records under $G'$ | 126.6 | 33 bytes, with nonces of 5 |
| The txid inside $id$, which names a payment's first transparent input | 126.1 | the raw outpoint and its height (sketched) |

The last row takes L's work factor for the hash that makes txids, which is not $h$. A collision there would allow a repeated commitment, though no inflation. The height would be signed, and tested by the *transparent pool* of public coins, which must then spend only mined outputs and allow no txid twice in a block. Links, keys and salts keep their widths.

From 120 bits on, the opened columns are drawn as in Section 5 of the main page, from strata of 464 and 432 columns. In the 128-bit set, room allows $2^{14}-2$ inputs per block in place of $2^{14}$, so that the epoch trees hold their wider nullifiers. All these choices are made at genesis.

For the 128-bit set, three points need an argument. The commitment fills a whole Merkle leaf (D1), wider nullifiers need new constraints (Lemma S9.1), and one term of Theorem A would be vacuous at $2^{128}$ (D2).

Section S3 also uses the 128-bit set with pins. In outline, its formats change no step of Section 5. The collision terms are then on 511 and 270 bits in place of $8\omega$ and 254, and with D1 any hash chain over the leaves must also hold their epochs.

### A commitment that fills its leaf

A leaf of the note tree has 64 bytes, and holds $cm$ and the epoch $\beta$ in which the note was made. A commitment of 511 bits leaves no room for $\beta$. But the tree has one subtree of height 29 for each epoch, so we can write $\beta$ once, at the top of that subtree.

**D1.** Let the leaf, $cm$ and its padded form $c$ all be the whole output of $h$ with its last bit set, which validators test. Let the call for a note tree's node of height 29 hold its epoch $\beta$ beside the height. Then Theorem A holds under its own hypotheses, with $`W^{*}`$ a work factor for collisions on the first 511 bits of $h$.

*Proof.* Theorem 2 of [the classical ledger theorem](../systems/ledger-theorem-no-oracle.md) allows any truncation, and so do the steps that carry it to Theorem C. The limit $\omega\le 62$ there only leaves room for the padding of $c$ and of a leaf, which we no longer need. Two calls with equal outputs, or with equal commitments, agree on their first 511 bits. In step (i) of the proof of Theorem A, equal nodes have equal inputs, so a witness's $\beta$ is its leaf's epoch. The set bit excludes empty leaves and $c=0$. A dummy's path need not reach the root, so it can take the anchor's epoch, $\beta=e$. ∎

Empty subtrees of height 29 now differ by epoch, and validators hold all 1,024 roots at that height. Lemma B(a) of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md) carries over, but no upgrade can now deepen the epochs' subtrees.

### Wider nullifiers

To show that a nullifier is absent from an epoch tree, a prover opens a leaf and picks two neighbors between which the nullifier would sort. A leaf held four nullifiers of 32 bytes, and has room for three of 34. The existing constraints can pick only 32 bytes of each, so we pick the other two bytes with one extra gate.

**The wide format.** The function $\mathrm{name}(y)$, which makes nullifiers and plan identifiers, is now $`[h^{\mathsf{nm}}(y)]_{34}`$ read as a little-endian integer, with bit 271 cleared and bit 0 set. Its low 32 bytes are its *head* and its top two bytes are its *tail*. The id $m$ has 34 bytes and the trusted identifier $pid$ has 29, so $a\Vert j\Vert pid$ still fills 64 bytes, and the signature's digest call keeps its length.

An epoch tree lists 0, the sorted nullifiers, and then $2^{272}-1$ repeatedly, as $n_0,n_1,\ldots$. Leaf $`i<2^{28}`$ is one call on $`n_{2i},n_{2i+1},n_{2i+2}`$. The heads are in lanes 0–3, 4–7 and 8–11, the tails are in the low 48 bits of lane 12, and all other data bits are 0.

The commitment $cm=c$ is the output of its call with bit 511 set to 1. Leaves have height 0. The call for a node holds its height as an integer, except that the note tree's node of height 29 over epoch $\beta$ holds $29+2^6\beta$. The *wide relation* is the flat ledger's in these formats. In its clause 1, the path runs from $c$ to the root $rt_l$, and the node of height 29 holds $\beta$.

**The wide constraints** are those of Section S1 of the flat ledger's supplement, with these widths and three changes. They use three of its gadgets, which are built from products of lanes, $\mathsf{xy}=\mathsf{z}$. *Gate* multiplies $\mathsf{y}$ by one bit $\mathsf{g}$, *Less* compares two integers, and *Age* gives the bit $lv_f=[f\ge\beta]$. Between bit strings, $+$ is XOR.

1. *Input.* The child of the lowest node is $c$, with bits 0–510 from Out and bit 511 the constant 1. Bits 6–17 of the integer at height 29 are the bits of $\beta$ that Age reads, and its other bits are constants.
2. *Plan.* Bits 0–510 of each output's $`cm'_j`$ are tied to Out, and the validator tests bit 511.
3. *Absence proof.* Let the leaf's call hold heads $`\mathsf{h}_0,\mathsf{h}_1,\mathsf{h}_2`$ and tails $`\mathsf{t}_0,\mathsf{t}_1,\mathsf{t}_2`$. Let $\mathsf{s}$ be one of the two selector bits in its first row, and leave the other unread. From the 64-byte windows at lanes 0 and 4, pick the heads $`(\mathsf{h}_0,\mathsf{h}_1)+\mathsf{s}\cdot\big((\mathsf{h}_0,\mathsf{h}_1)+(\mathsf{h}_1,\mathsf{h}_2)\big)`$. One Gate has $`\mathsf{y}=(\mathsf{t}_0+\mathsf{t}_1)\Vert(\mathsf{t}_1+\mathsf{t}_2)\Vert 0`$ and $\mathsf{g}=\mathsf{s}$, a linear equation that reads no mask. The picked tails are $`(\mathsf{t}_0,\mathsf{t}_1)`$ plus the low 32 bits of its $\mathsf{z}$. Joined in order, heads and tails give integers $`\mathsf{lo},\mathsf{hi}<2^{272}`$. Two Less gadgets, each on five lanes with operands zero-filled to 320 bits, compare $\mathsf{lo}$ with the nullifier and the nullifier with $\mathsf{hi}$.

An absence proof now takes 12 products of lanes in place of 9, still in two rows, and no further call or kind of nonlinear row function. The equation $\mathsf{g}=\mathsf{s}$ is essential. Without it a prover could take $\mathsf{s}=1$ and $\mathsf{g}=0$. If $`\mathsf{t}_0<\mathsf{t}_1`$ and $`\mathsf{h}_1<\mathsf{h}_2`$, the leaf's own middle nullifier would then pass both comparisons, and its note could be spent again. [A model of these constraints](../../code/quantum-proofs/quantum-ledger-reductions-segments/toys/wide_absence.py), at full width, proves absence for every nullifier tried that is not in its tree and for none that is, and shows this attack when the equation is left out.

**Lemma S9.1 (wide constraints).** (a) Let the statement pass the validator's tests. Bits that meet all the wide constraints give a witness of the wide relation. Conversely, a witness with fields in range gives such bits, in one shape for all witnesses.

(b) Let a block hold at most $2^{14}-2$ inputs, and let $F_f$ be the set of nullifiers recorded for epoch $f$. Then every epoch tree fits depth 28, and a nullifier lies strictly between two neighbors in a leaf of the tree of $F_f$ if and only if it is not in $F_f$.

*Proof.* (a) The proof of the supplement's Lemma R reads the hash calls, the sums, Age, the signature and clauses 4 and 5 from equations whose form is unchanged. It uses no width of $a$, $m$ or $pid$. Three clauses remain.

For clause 3, change 2 and the validator's test make $`cm'_j`$ the output with bit 511 set. For clause 1, change 1 makes the 39 nodes a path from $c$. Its node of height 29 holds $`29+2^6\beta<2^{18}`$, for the same $`\beta<2^{12}`$ that gives $lv_f$, and for a real input its top is $rt_l$.

For clause 2, $\mathsf{s}$ is a bit and $`\mathsf{z}=\mathsf{s}\,\mathsf{y}`$. So the heads and the tails both come from positions $\mathsf{s}$ and $\mathsf{s}+1$, and $\mathsf{lo},\mathsf{hi}$ are neighbors in the leaf. In Less on $\mathsf{u},\mathsf{u}'$ of any length, the XOR of the bits of $\mathsf{z}$ below a position is the borrow of $\mathsf{u}-\mathsf{u}'$ there, by induction. The XOR of all of $\mathsf{z}$ is the last borrow, so the gadget says that $`\mathsf{u}<\mathsf{u}'`$. For a real input, the absence proof for epoch $f$ computes $nf_f$, and its top is the root $R_f$ whenever $`\beta\le f<e`$.

Conversely, let $\mathsf{s}$ be the position of the lower neighbor, put $\mathsf{g}=\mathsf{s}$, set the other selector to 0, and compute every $\mathsf{z}$. A dummy takes $`\beta=e<2^{12}`$ and any honest run of its nodes, since its top is not tested. Absence proofs for $f$ outside $[\beta,e)$ climb the empty tree from the leaf $(0,2^{272}-1,2^{272}-1)$, with $\mathsf{s}=0$. Every nullifier is odd and below $2^{271}$, so it lies in that gap.

(b) Each input records one nullifier, in the epoch of its block, so $`\#F_f\le 2^{15}(2^{14}-2)<2^{29}`$. The leaves hold $`n_0,\ldots,n_{2^{29}}`$, and hence all the nullifiers and at least one $2^{272}-1$. The pairs of neighbors in leaves are the $`(n_k,n_{k+1})`$ with $`k<2^{29}`$. The list never decreases, so no entry lies strictly inside such a pair, and every other integer strictly between 0 and $2^{272}-1$ lies inside one. ∎

Part (b) is what Theorem A needs of epoch trees, in step (i) and for freezing. As with Lemma R, what rests on the code of each type is that its tables have exactly these equations, each alone at its address.

### Seeds can stay at 32 bytes

Theorem A's second bound, which adds theft, lost outputs and freezing, ends in the term $2T^22^{-256}$. It pays for a queried account seed, a repeated seed $s$ of a dummy input, and running out of nonces. None of these is a birthday problem among all $T$ queries.

**D2.** In that term, $(2U+2^{44})T$ may replace $2T^2$, where $U$ is the number of accounts.

*Proof.* A query hits an account's seed, or two such seeds agree, with probability at most $2UT2^{-256}$. For a query that draws an $s$, only collisions with those under the same $(hk,\theta,m)$ matter. Each refused $s$ uses up a nullifier already taken, and the limit on inputs keeps these to about $2^{30}$ in the two epochs concerned. With at most 16 inputs, that leaves fewer than $2^{35}$ queries to collide with. Running out of nonces in either proof, or of tries for a challenge, costs at most $2^{-256}$ per query in each case. The constant $2^{44}$ amply covers all of these. ∎
