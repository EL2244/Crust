# Proof-carrying data against quantum queries to a low-degree oracle

## 1. Introduction

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets anyone merge two proofs into one, and merge the results again to any depth. This is *proof-carrying data*. To build it from hashes, a proof must verify other proofs, so its circuit must check their hash calls. There are no succinct arguments for general computations that call a plain random oracle, as [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show. In practice the circuit computes a real hash, and [extraction is assumed](../../07-recursion.md).

[Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) found an oracle with which recursion can stay inside the model: a random low-degree polynomial $f$. On the Boolean cube it is an ordinary random function, and serves as the hash. Because it is a polynomial, a prover can pass a curve through all the calls of a circuit and reduce them to one claim $f(Z)=v$, which it leaves for the next verifier. Our [page on classical attackers in this model](../recursion/low-degree-oracle-pcd.md), here called *the classical page*, proves extraction and zero knowledge at any depth. Here we prove both against an attacker who queries $f$ in superposition. The two pages number their results in one sequence, and this one has 10 to 17 and 20 to 26. [Chen et al.](https://eprint.iacr.org/2023/587) raise the question of quantum queries for a related model, the arithmetized random oracle, which we do not treat.

### The idea

The usual tool against quantum queries is the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276). Keep the oracle in a uniform superposition of all functions, with one register for each input. In the Fourier basis every register starts at zero, and a query changes just one. So after $t$ queries the state is a superposition of *databases* with at most $t$ entries, and an extractor can read a database much as it would read a classical list of queries.

The values of a polynomial are not independent, and this spoils the picture. If $f$ has degree 4 in each variable, then any five points on the line through two neighboring cube points reveal $f$ at both, even if neither was asked. So queries off the cube must be able to create entries. But in the obvious coordinates, a single query off the cube can change the register of every cube point at once.

Lemma 10 finds better coordinates, which depend on the oracle's state. In them a few cube points are *tied* to what has been asked off the cube, and all the others can be compressed as for a plain random oracle. A query off the cube uncompresses at most one of the others, or two if it is the total degree of $f$ that is bounded. So the database stays small, and the usual tools apply.

### What it gives

The results are for proof systems that meet the hypotheses of Section 2. The classical page constructs one over large fields, and builds a prototype. Results 10 to 16 are proved in Lean, with the differences listed in Section 6.

- **Extraction (Theorems 13 and 14).** Except with small probability, proofs accepted for the honest circuit unfold into a directed acyclic graph (DAG) of witnesses. The attacker may ask for simulated proofs, even of false statements, and a branch of the DAG may then end at one of those statements. The error depends on the numbers of queries and simulations, and not on the depth. The application must do its own hashing in a domain apart from the proof system's.
- **Zero knowledge (Theorem 16).** Proofs made with fresh, uniform randomness that is never revealed can be simulated without their witnesses.
- **Games (Corollary 17).** The two combine to remove proofs from a security game that uses only their verdicts.

Take the parameters of [the prototype](../../code/recursion/low-degree-oracle-pcd), with a soundness error of $\varepsilon=2^{-128}$ per round and 256-bit digests ([profile P1](../../conventions.md#security-bounds), our usual security target). With no honest proofs, we [compute](../../code/quantum-proofs/quantum-query-pcd/bounds.py) that the extraction bound reaches 1/2 at $t=2^{62.5}$ queries on the cube. Its leading term is $4t^2\varepsilon$, which is what Grover's search achieves against a round whose error is exactly $\varepsilon$. By Theorem 14 the figure is still $2^{62.5}$ beside $2^{46}$ honest proofs, and it is $2^{61.4}$ there if the queries may leave the cube. With $\varepsilon=2^{-256}$ and 384-bit digests, the figure on the cube is $2^{125.4}$. Section 6 has the other figures, and shows how far the prototype meets the hypotheses.

### Where it stops

The oracle is ideal, and [Chen et al.](https://eprint.iacr.org/2023/587) point out that no software instantiation of it is known. The prototype reads a real hash as $f$, which is a heuristic that no result supports. Circuits that compute the hash lie outside the model. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) use such circuits to attack certain Fiat–Shamir proofs, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to statements generated by a program that computes the hash. We can emulate $f$ from a plain random oracle (Corollary 11), but the emulator keeps state, so nothing follows for that model.

The bounds count queries. By Lemmas 25 and 26, the emulator, extractor and simulator run in polynomial time if the proof system's own algorithms do. This needs degree at least 4 in each variable, or a somewhat higher total degree than the bounds need. A reduction to a real primitive would have to pay for that time, which for the algorithms that we give passes $2^{128}$ operations beside $2^{40}$ proofs ([appendix](#running-time)). Only the oracle is queried in superposition: requests to honest parties are classical.

## 2. Model and compiler

### The oracle

Let $V$ be the space of polynomials in $m$ variables over a finite field $\mathbb{K}$, either of degree at most $d$ in each variable (the *individual model*) or of total degree at most $D$ (the *total model*). The oracle $f$ is a uniform $a$-tuple from $V$, so its values lie in $Y=\mathbb{K}^a$. The individual model with $a=1$ is Definition 4.16 of Chen, Chiesa and Spooner, and the total model falls under their more general Definition 4.2. We write $`C=\{0,1\}^m`$ for the cube, $`H=f|_C`$ for the hash, and $`\mathrm{eq}_w`$ for the multilinear polynomial that is 1 at $w\in C$ and 0 on the rest of $C$.

Which cube points can the values on a set $J$ tell us about? Let $q$ range over the multilinear polynomials, or in the total model over those of some small degree $\delta'$. Suppose that $w\notin J$, and that some $q$ vanishes on $J\setminus C$ but not at $w$. Adding a multiple of $`q\,\mathrm{eq}_w`$ to $f$, which our degrees will leave room for, changes $H(w)$ and nothing else on $J$ or $C$. So $`f|_J`$ says nothing about $H(w)$. We say that $J$ *locates* the remaining cube points. They form the set $R'(J)$, which consists of $J\cap C$ and the common zeros in $C$ of all $q$ that vanish on $J\setminus C$. By Lemma 1 of the classical page $|R'(J)|\le|J|$, provided in the total model that $`|J|<2^{\delta'+1}-1`$.

The prototype uses the total model with $\mathbb{K}=\mathrm{GF}(2^{128})$. There $f$ packs polynomials over $`\mathbb{F}_2`$, its *bit planes*, along a basis. The values of all planes at an off-cube point cost 128 queries in the model, though real code would give them at once. Counting them as one query lowers the figure for off-cube queries by 3.5 bits at profile P1.

### The compiler

We take an interactive oracle proof with $\ell$ rounds and compile it as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) do, with Merkle trees and Fiat–Shamir under $H$. This gives a prover $\mathcal{P}$, a verifier $\mathcal{V}$ and an indexer $\mathcal{I}$, which computes the circuit's Merkle root, the *index*. Besides its usual checks, $\mathcal{V}$ tests one claim $f(Z)=v$. The oracle proof must be complete for every $f$, so that $\mathcal{V}$ always accepts an honest proof. A value $y$ of the hash splits into a $\sigma$-bit *digest* and a challenge part $\mathrm{coin}(y)$. We let $\eta\approx 2^{-\sigma}$ bound the probability of any digest, given the challenge part.

Hash inputs are typed, so that an extractor can parse them. A cube point consists of a type, some *slots* that hold digests of distinct lower types, and data. A slot *names* the point whose digest it holds, and what is reached by following slots lies *under* a point. The type of a point in a Merkle tree includes its position, so each type occurs at most once under any point. The compiler never calls App, the types reserved for the application's own hashing.

A challenge may take several calls, so round $r$ is a *cell* $\xi_r$: a group of points that hold the previous state $`\mathrm{st}_{r-1}`$, the round's roots and a nonce. Their challenge parts form the challenge $\rho_r$, which is empty if the round only chains a message. The new state $`\mathrm{st}_r`$ is the digest of the cell's first point, its *head*. Every other cube point is a cell by itself. The index and the statement $x$ lie under $\xi_1$, whose nonce has $\sigma$ fresh bits. The transcript $\tau_r$ is everything before $\rho_r$.

A circuit never computes $f$. For each of its calls it has an *oracle constraint* $(z,\Upsilon)$, or *row*, which asserts that $f(z)$ lies in a set $\Upsilon$ of density at most $\eta$. *Gate constraints* stand for its hash calls, and so are at cube points. *Accumulator constraints*, such as $f(Z)=v$, may be anywhere. A *trace* $\theta$ is a witness together with its oracle constraints. It is *good* if they are all true and the circuit accepts, using only the bits of each value that they fix.

### The hypotheses

The proof makes claims about $f$, so whether a challenge lets the prover cheat depends on $f$. The first hypothesis limits that dependence to a few points. The second keeps the attacker from aiming those points at the very cell that gives the challenge.

- **(H1) Round-by-round extraction.** Each transcript $\tau_r$ has a set $J=J(\tau_r)$ of at most $u$ points, its *probes*, and a set $`\mathrm{Bad}(\tau_r;f|_J)`$ of challenges, of density at most $\varepsilon$ for every $f$. Here the density of a set is its probability under uniform values of the cell. A deterministic algorithm $`\mathrm{Ext}(\tau_{\ell})`$, which uses no oracle, returns a good trace whenever the index is that of a circuit, $\mathcal{V}$ accepts and no challenge is bad.
- **(H2) Probes are fixed one call earlier.** A fixed slot of $\xi_r$ names a cell that $\mathcal{V}$ calls. That cell's address, its challenge (if it is a round cell) and what lies under it fix a set $J'\supseteq J(\tau_r)$ of at most $u'$ points.
- **(H3) Recursion.** The statement consists of the index and the node's *message*. The circuit checks the application's predicate $\Phi$, and checks that $\mathcal{V}$ accepts each child under the same index. The calls of $\mathcal{V}$ are oracle constraints, which fix digests and, at round cells, $\rho_r$.
- **(H4) Simulation.** For a good trace $\theta$, the points that the prover asks, and $Z$, depend only on $\theta$, the challenges $\rho$ and a part $\omega_1$ of its randomness. Given these and any $f$, the *view* (the messages and opened symbols) is on average close to an accepting sample $`\mathcal{S}_0(x,\rho,Z,f(Z))`$. Given $\rho$, the point $Z$ is close to uniform. The two distances sum to $\zeta$.

(H4) also asks that unopened leaves be hard to guess. Let Hid be the set of the prover's tree points, outside the index and the statement, that have no symbol of the view in or under them. The view holds all symbols of the other tree points, and each slotless point of Hid has min-entropy $s$ given $\theta,\rho,\omega_1,f$ and the view. Put $`\eta^{*}=\max(\eta,2^{-s})`$.

The simulator $\mathcal{S}$ runs $\mathcal{I}$ once for each circuit. It draws $\rho$, $Z$, the view, the digests beside the opened paths and the nonce, and it calls the oracle for $Z$, $`\mathrm{st}_0`$ and the visible parts of the trees. Then it programs the round cells. A prover may *grind*, retrying a round until the challenge passes a public test, and $\mathcal{S}$ programs the failed attempts, or *tries*, as well.

The construction over large fields on the classical page has two *formats*: oracle proofs on disjoint types over one index tree, each verifying the other, and only one of them is released and simulated. No proof below is affected by this, because a type outside the index identifies its format. In the DAG of Theorem 13, a node of the released format is simulated or has one child with the same message, and contracting each such pair leaves a DAG for $\Phi$.

### Counting

A *query* is a unitary controlled on $`f|_J`$, where the set $J$ (one point, or many in parallel) may be in superposition. A *call* is classical: its points and answers are copied to a *history*. A *step* is either, and the history fixes which kind comes next. The *weight* $k$ of a step is the most cells that it uncompresses, and so bounds the entries that it adds to the database. By Lemma 10 it will be 1 for each cube point and 1 or 2 for each other point. We write $[\cdot]$ for the projector on an event.

| Count | Meaning |
| --- | --- |
| $n$, $T_q$ | bounds on the sums of $k$ and of $\sqrt{k}$ over the steps of any history |
| $t$ | the number of queries |
| $n_t$, $n'$ | the queries' part of $n$, and the off-cube part of that |
| $T$, $T'$ | the number of points called or programmed, and of those off the cube |
| $N$, $`N_{\mathcal{V}}`$ | the number of simulated proofs, and of verified claims |

The weights may depend on the history, but we add up errors as if there were only one history. To see why we may, suppose that a step's error is proportional to $k$, and call the running sum of $k$ the *cost* (likewise for $\sqrt{k}$). Spread each step's error evenly over the interval of cost that the step spends. The pieces at any one value of the cost belong to histories none of which extends another, so they are orthogonal. Integrating over the cost gives the bound for a single history.

## 3. The compressed oracle

### Coordinates that a query barely moves

Put $f$ in uniform superposition. In the Fourier basis its register holds a *label*, a linear functional $`\phi\in(V\otimes Y)^{*}`$, which gives each $q\in V$ a value $`\phi(q)\in Y^{*}`$. The label starts at 0. A step on $J$ adds to it some $e$ in $\langle J\rangle$, the space of functionals of $`f|_J`$. For instance, a query at $z$ adds a multiple $`y\,e_z`$ of the evaluation at $z$.

The obvious coordinate for a cube point $w$ is $`\phi(\mathrm{eq}_w)`$. A query at $w$ changes it, and queries at other cube points do not. But after one query at a point $z$ off the cube it is $`y\,\mathrm{eq}_w(z)`$, which is typically nonzero for every $w$. So use $`\phi(q\,\mathrm{eq}_w)`$ instead, where $q(w)=1$ and $q(z)=0$. On the cube $`q\,\mathrm{eq}_w`$ is still the indicator of $w$, so this coordinate sees cube queries as before, and it is blind to the query at $z$.

The oracle's state holds only the label, and no list of the points asked, so $q$ has to be found from the label. We find it from $`c=\phi|_{V_0}`$, where $V_0$ is the space of polynomials in $V$ that vanish on $C$. This is the part of the label that no cube query changes. The new coordinates are called *offsets*. A set $B(c)$ of *tied* points includes every $w$ for which there is no suitable $q$.

A label *uses* at most $j$ off-cube points if it is a combination of evaluations at $j$ such points and at cube points. In the total model $q$ has some small degree $\delta$, which can cope with only a limited number $n_0$ of them. We write $\iota$ for the weight of one off-cube point.

**Lemma 10 (quantum locator).** In the individual model let $d\ge 4$, $\iota=1$ and $n_0=\infty$. In the total model let $D\ge m+2\delta+\delta'$ and $\iota=2$, with $`n_0<2^{\delta-1}`$ and $`u'<2^{\delta'+1}-1`$. Put $k(J)=|J\cap C|+\iota|J\setminus C|$. There are sets $B(c)\subseteq C$, and offsets $`\psi_w(\phi)\in Y^{*}`$ for $w\notin B(c)$, which are empty and zero at $\phi=0$ and have the following properties.

- (L0) Adding $e\in\langle C\rangle$ to the label adds the $w$-coefficient of $e$ to $\psi_w$.
- (L1) Let $\phi$ and $J$ together use at most $n_0$ off-cube points. There is one set $B^{+}$ that, for every label in the coset $\phi+\langle J\rangle$, consists of that label's tied points and at most $k(J)$ more. Outside $B^{+}$ the offsets are constant on the coset.
- (L2) If $e\in\langle J\rangle$ and $w\notin R'(J)$, then $\psi_w(\phi+e)=\psi_w(\phi)$ whenever both are defined.

(L1) will keep the database small, and (L2) will keep a challenge uniform given the probes. In the total model, $D\ge m+2\log_2 n_0+\log_2 u'+5$ is enough.

*Proof.* In the individual model let $V_1$ be the multilinear polynomials and $V_2$ those of individual degree at most $d-1$. In the total model give them degrees at most $\delta$ and $D-\delta$. The polynomials that act as if they vanished at all the off-cube points asked are

```math
I(c)=\{q\in V_1:\phi(qp)=0\text{ for all }p\in V_2\cap V_0\}.
```

Let $`U(c)\subseteq V_1^{*}`$ be the annihilator of $I(c)$. If $e_w\notin U(c)$, there is a $q\in I(c)$ with $q(w)=1$, and we put $`\psi_w=\phi(q\,\mathrm{eq}_w)`$. This satisfies (L0). Any member of $V_2$ that agrees with $`\mathrm{eq}_w`$ on $C$ may replace $`\mathrm{eq}_w`$ here, since the difference lies in $V_2\cap V_0$. So two choices $q,q'$ both give $`\phi(qq'\mathrm{eq}_w)`$, and the offset is well defined.

The same replacement gives (L2). Take $q\in I(c)$, $q'\in I(c+e)$ and a $q_J$ that vanishes on $J\setminus C$, all equal to 1 at $w$. The two offsets are the values of $\phi$ and $\phi+e$ on $`qq'q_J\mathrm{eq}_w`$. This product vanishes on $J$, so they are equal. Its four factors are the reason for the degrees in the lemma.

For (L1), a member of $I(c)$ that vanishes on $J\setminus C$ also lies in $I(c+e)$. So the space of such members is the same throughout the coset, and so is its annihilator,

```math
U^{+}=U(c)+\mathrm{span}(e_z:z\in J\setminus C).
```

If $e_w\notin U^{+}$ and $w\notin J$, then one such $q$ serves for the whole coset, and $\psi_w$ is constant on it.

It remains to choose the tied points. The set $`\{w:e_w\in U\}`$ can grow too fast: the span of the differences among ten of the $e_w$ contains none of them, and one more dimension can bring in all ten. We want a set $B(U)$ that contains it, is monotone in $U$, and grows by at most $\iota$ points with each dimension. Then $B(c)=B(U(c))$ and $B^{+}=B(U^{+})\cup(J\cap C)$ satisfy (L1).

Fix an order on $C$. In the individual model the $e_w$ are a basis of $`V_1^{*}`$, and we take for $B(U)$ the leading positions of the vectors in $U$.

In the total model we know only that any $`4n_0<2^{\delta+1}`$ of the $e_w$ are independent. (Given a relation among them, $\delta$ factors $z_i$ or $1-z_i$, each at least halving its support, would isolate one point.) For $E\subseteq C$ put

```math
\Xi(U,E)=2\dim\big(U\cap\mathrm{span}(e_w:w\in E)\big)-|E|,
```

and let $`\Xi^{*}(U,E)`$ be the maximum of $\Xi$ over the subsets of $E$ of size at most $2n_0$. Add the cube points one at a time from the top of the order, and keep those that raise this maximum:

```math
B(U)=\{w:\Xi^{*}(U,\ge w)>\Xi^{*}(U,>w)\}.
```

If $\dim U>n_0$, put $B(U)=C$ instead. This does not happen in (L1), where $U$ lies in the span of the off-cube evaluations used. With $\dim U\le n_0$, any $E$ with $\Xi(U,E)\ge 0$ has at most $2n_0$ points. Each point raises the maximum by 0 or 1, and by 1 if $e_w\in U$. Hence $`|B(U)|=\Xi^{*}(U,C)`$, which grows by at most 2 with each dimension.

For monotonicity let $U_1\subseteq U_2$ and $w\in B(U_1)$, and let $E_1$ and $E_2$ attain $`\Xi^{*}(U_1,\ge w)`$ and $`\Xi^{*}(U_2,>w)`$. The evaluations at $E_1\cup E_2$ are independent, so taking the sum and the intersection of the two subspaces in the definition of $\Xi$ gives

```math
\Xi(U_2,E_1\cup E_2)+\Xi(U_1,E_1\cap E_2)\ge\Xi(U_1,E_1)+\Xi(U_2,E_2).
```

The intersection lies above $w$, so $`\Xi(U_1,E_1\cap E_2)<\Xi(U_1,E_1)`$. Hence $\Xi(U_2,E_1\cup E_2)>\Xi(U_2,E_2)\ge 0$, and $w\in B(U_2)$. ∎

Any individual degree $d\ge 1$ works if the variables are repeated. Put $H(w)=f(w,w,w,w)$, so that the cube is the Boolean diagonal, and take $\iota=2$ off it. Use two spaces $I(c)$, one of multilinear $q$ in the first copy and one of multilinear $q'$ in the second, each with $V_2$ multilinear in the other three copies, and unite their sets $B$. For $q$ and $q'$ from the two spaces, both 1 at $w$, the replacement above gives $`\phi(q\,\mathrm{eq}_w)=\phi(qq'\mathrm{eq}_w)=\phi(q'\mathrm{eq}_w)`$, so either space defines the offset. In (L2) take $q$ from the first space of $c$, and $q'$ from the second space of $c+e$. The four factors $`q,q',q_J,\mathrm{eq}_w`$ then have a copy each, with $R'$ reading the third. Theorem 14 takes a fifth copy. We leave the running time of this variant open.

### From offsets to a database

**The plain picture.** Give each tied point the offset $`\psi_w=\phi(\mathrm{eq}_w)`$. By (L0), the map $\phi\mapsto(c,\psi)$ is then a bijection. So the oracle consists of a register for $c$ and, for each cell $X$, a register for its values $`H|_X`$, whose Fourier basis is the cell's offsets. We add a state $\bot$ to each cell's register, and call a state *real* if it does not use $\bot$.

Adding $e$ to the label shifts $c$, and shifts the offsets by $\psi(\phi+e)-\psi(\phi)$, which depends only on $c$ and $e$. On the cells' values that shift is a phase, which we extend by reading $\bot$ as 0. Every function $G$ of $f$ is a linear combination of such additions, and so becomes an operator $\hat{G}$ that is diagonal in the cells' values. This includes steps, which are functions of $f$ whose values are operators on the other registers. The operator of a scalar function commutes with all the others.

**The compressed picture.** Let $\Sigma_X$ swap $\bot$ with the uniform superposition $|+\rangle$ of the values of $X$, which is the state with zero offsets. Conjugate by $\Sigma_X$ on every cell that avoids $B(c)$, controlled on $c$. The contents of the cells' registers now form the *database* $\mathcal{D}$, which is all $\bot$ at first. The cells that are not $\bot$ are *filled*; they are its *entries*, and form the set $`\mathrm{dom}\,\mathcal{D}`$. Operators without a hat belong to this picture. In it a state is real if the conjugated cells are orthogonal to $|+\rangle$ and the others to $\bot$.

Let $G$ read only $`f|_J`$, and fix a coset of $\langle J\rangle$. By (L1), the phases of $\hat{G}$ read only the cells that meet $B^{+}$. Any other cell is conjugated throughout the coset, so its swaps before and after $\hat{G}$ cancel. What remains are the swaps on $K(c)$, the set of cells that meet $B^{+}$ but not $B(c)$:

```math
G=\Lambda\hat{G}\Lambda,\qquad\Lambda=\prod_{X\in K(c)}\Sigma_X,\qquad|K(c)|\le k(J).
```

Here $\Lambda$ is controlled on the register for $c$, so it uses $K(c)$ before a shift and $K(c+e)$ after it. Thus a step on $J$ has weight $k=k(J)$. It uncompresses at most $k$ cells, applies a phase, and compresses at most $k$ cells, which need not be the same ones.

In a real state the *tied cells*, those that meet $B(c)$, are filled, and the first $\Lambda$ fills $K(c)$. The second acts on cells that meet $B^{+}$, which are all filled by then. So a step adds at most $k$ entries, and $`|\mathrm{dom}\,\mathcal{D}\cup K|\le n`$ at all times. We assume throughout that $n\le n_0$ and that labels use at most $n_0$ off-cube points.

**Corollary 11 (emulator).** For every $H$, an emulator that keeps $c$ simulates a uniform extension $f$ of $H$ exactly. It makes one query to $H$ for each cube point asked, and $2\iota$ for each off-cube point.

*Proof.* Take each cube point as a cell by itself, and store $H$ on $B(c)$. At a step, fetch $H$ on $K(c)$, apply the phase, and unfetch it on $K(c+e)$. A query on the cube goes straight to $H$. ∎

### What a swap costs

Scalar functions of $f$ commute with steps. Functions of the database commute with $\hat{G}$, so only the swaps in $\Lambda$ can change them. The first three parts of the next lemma bound that change when few of a cell's values matter. The fourth says that an empty cell gives a fresh challenge, even given $f$ on probes that do not locate it.

**Lemma 12 (one cell).** Fix a cell with swap $\Sigma$. Let $\Upsilon$ be a set of its values of density $\eta'$, and also the projector on that set. Let the isometry $\mathcal{M}=\bigoplus P_j$ measure a function of the cell that is constant outside $\Upsilon$, with $\bot$ counted as outside.

- (i) $\Vert[\Sigma,\Upsilon]\Vert\le\sqrt{2\eta'}$.
- (ii) $\Vert[\Sigma,\mathcal{M}]\Vert\le 2.1\sqrt{\eta'}$ if $\eta'\le 10^{-3}$.
- (iii) $\sum_j|\langle+|P_j\chi\rangle|^2\le 2\eta'\Vert\Upsilon\chi\Vert^2$ if $\chi\perp|+\rangle$.
- (iv) Fix a transcript $\tau$ with probes $J$, and a cell $\xi$ that avoids $R'(J)$. Put $`W=[\mathrm{coin}(f|_{\xi})\in\mathrm{Bad}(\tau;f|_J)]`$ and $`F=[\xi\text{ avoids }B(c),\ \mathcal{D}(\xi)=\bot]`$. Then $\Vert WF\Vert^2\le\varepsilon$.

*Proof.* (i) We have $`1-\Sigma=\chi_0\chi_0^{*}`$ for $\chi_0=|+\rangle-|\bot\rangle$, which has squared norm $\eta'$ inside $\Upsilon$ and at most 2 outside.

(ii) $\mathcal{M}$ is a constant plus a part on $\Upsilon$ of norm at most $\sqrt{2}$. So the commutator has norm at most $2\sqrt{\eta'}$ into $\Upsilon$ and out of it, on orthogonal spaces, and $2\sqrt{2}\eta'$ within it.

(iii) Apply Cauchy–Schwarz to each outcome. For the constant outcome, first use $\langle+|(1-\Upsilon)\chi\rangle=-\langle+|\Upsilon\chi\rangle$.

(iv) In the plain picture $WF$ is diagonal in the other cells, so it is enough to consider real states. On these $F$ selects the labels for which $\xi$ is untied and $`\psi_{\xi}=0`$. Since $W$ preserves the cosets of $\langle J\cup\xi\rangle$, we may work in one of them. By (L2) and (L0), the selected labels in it lie in a single coset $\phi+\langle J\rangle$. As a function of $f$, a superposition of these is the character of $\phi$ times a function of $`f|_J`$. So it biases only $`f|_J`$. Given $`f|_J`$ the values $`f|_{\xi}`$ are uniform, since $J$ does not locate $\xi$, and they are bad with probability at most $\varepsilon$. ∎

## 4. Extraction

### The extractor

The extractor $\mathcal{E}$ runs the compressed oracle for the attacker $\mathcal{A}$ and then measures a function of the database, as in the online extraction of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280). It never conjugates the cells of App, which have weight 0 and are left out of $\mathcal{D}$. To *program* a cell for $\mathcal{S}$, it swaps the cell's plain register with one that holds the drawn value. Each programmed cell, tries included, adds 1 to $n$.

The attacker's claims, each a statement with a proof, are classical. We let it end by recomputing the index, the verification of each claim and the hashes of the simulated statements. These calls have total weight $k_0$, and we treat them as the oracle constraints of a *top* node, whose children are the claims accepted under the honest index.

The database is read by following slots. For each slot, the reader *seeks* its digest among the entries of the slot's type. If there is a match, the least such cell *fills* the slot, and the reader goes on to that cell's slots. Where there is none, it reads 0. Write $\tau_X(\mathcal{D})$ for what is read in this way under a cell $X$. Starting from the top, $\mathcal{E}$ does the following at each node.

1. It tests the gate constraints outside App against $\mathcal{D}$, in order. It halts at a *miss*, meaning $\bot$ or a wrong value, without recording which.
2. For each child it finds $`\xi_{\ell}`$ among the calls that verify the child. It reads $`\tau_{\xi_{\ell}}`$, and compares this with those calls and with the calls of $\mathcal{I}$.
3. If the child's $\xi_1$ was programmed, it marks the child *simulated*.
4. Otherwise it tests that no $\xi_r$ was programmed or meets $R'(J(\tau_r))$. It then *visits* the child: it runs Ext and recurses on the trace, treating each node only once.

It also halts if a comparison or a test fails, if the circuit rejects what Ext returns, at a cycle, or once it has read more than $n$ distinct cells, where a cell that passes a test counts as read. The *record* $\varpi(\mathcal{D})$ of this run is all that is measured, by the isometry $`\mathcal{M}=\bigoplus P_{\varpi}`$.

**Theorem 13 (weak simulation-extraction).** Assume the degrees of Lemma 10, (H1) to (H3), and $n_0\ge n+\max(u,k_0)$. Assume that the *gates* of $\Phi$, its oracle calls, lie in App for every witness. Let $\mathcal{A}$ query $f$ in superposition and call $\mathcal{S}$ classically $N$ times, on any statements. Put $\eta_1=(n+2)\eta$, $\eta_2=(3n+u')\eta$ and $\bar{u}=\iota u+1$, and assume that $\eta_1\le 10^{-3}$. Then the claims accepted under the honest index unfold into a DAG of at most $n$ nodes, each of which satisfies $\Phi$ under $`H|_{\mathrm{App}}`$ or has a $\xi_1$ that was programmed in a run of $\mathcal{S}$ on the same statement, except with probability $(N\sqrt{n\eta}+\sqrt{\kappa_q})^2$, where

```math
\kappa_q=4\Big(T_q\sqrt{\varepsilon}+2.1\sqrt{n^3\eta}+2.1\bar{u}\sqrt{n\eta_1}+N\sqrt{n\bar{u}\eta}\Big)^2+8n^2\eta_2+(18k_0^2+2n+2)\eta_1.
```

The output of $\mathcal{A}$ and $`H|_{\mathrm{App}}`$ commute with $\mathcal{M}$, so extraction leaves their distribution unchanged. At $N=0$ it is their distribution under the true oracle.

The theorem is called *weak* because it binds statements and not the bytes of proofs: it does not rule out a new proof of a statement that was simulated. For a large number $t$ of single queries and no simulations, $\kappa_q$ is of order $t^2\varepsilon+t^3\eta$. These are the familiar terms for quantum search and quantum collision finding.

The classical proof dates each point by when it was first located, but a point asked in superposition has no such date. Instead we track the amplitude on entries whose challenge is bad for the transcript under them. "This challenge is bad for $\tau$" is a function of $f$, and commutes with every step. "This cell is filled, with $\tau$ under it" is a function of the database, and only swaps can change it.

*Proof.* Measure $\varpi$, and then measure $f$ by undoing the conjugation and reading all registers. We bound three sources of failure: a bad challenge, an accident in the database, and the disturbance caused by $\mathcal{M}$. In (4) we show that there are no others. Until (5), let $N=0$. Write $\chi$ for the state, which is real between steps.

(1) *Bad challenges.* For a round cell $\xi$ and a transcript $\tau$, put $`P_{\tau}=[\tau_{\xi}=\tau]`$, which does not read the register of $\xi$ itself, and $`\bar{P}=[\mathcal{D}(\xi)\ne\bot]P_{\tau}`$. Let $W$ be as in Lemma 12(iv) for $J=J(\tau)$, or 0 if $\xi$ meets $R'(J)$ or the cell of some earlier round is missing from $\tau$. (In round 1 none can be.) We track the vector

```math
\Psi(\chi)=\bigoplus_{\xi,\tau}W\bar{P}\chi,
```

which starts at 0. Let $O=\Lambda\hat{O}\Lambda$ be a step. It commutes with $W$, since both are functions of $f$. It also commutes with $\Lambda\bar{P}\Lambda$, since $\hat{O}$ commutes with $\bar{P}$. So with $\Theta=\bar{P}-\Lambda\bar{P}\Lambda$,

```math
W\bar{P}O\chi=OW\bar{P}\chi+W\Theta O\chi-OW\Theta\chi.
```

The step therefore adds to $\Psi$ two terms of the form $\bigoplus W\Theta\chi$ with $\chi$ real. We compute $\Theta\chi$ separately for each $c$ and each set of points asked, which together fix $K$. If $\xi\notin K$, then $`\Theta=(P_{\tau}-\Lambda P_{\tau}\Lambda)[\mathcal{D}(\xi)\ne\bot]`$. If $\xi\in K$, then $`\bar{P}=P_{\tau}-FP_{\tau}`$, while $\Lambda[\mathcal{D}(\xi)\ne\bot]\Lambda=1-|+\rangle\langle+|$ fixes $\chi$. So in that case

```math
\Theta\chi=(P_{\tau}-\Lambda P_{\tau}\Lambda)\chi-FP_{\tau}\chi.
```

The part with $F$ stands for a fresh challenge that turns out bad. By Lemma 12(iv), $`\sum_{\xi\in K,\tau}\Vert WFP_{\tau}\chi\Vert^2\le k\varepsilon`$. The other part stands for a change of the transcript under a challenge. A cell can alter $`\tau_{\xi}`$ only by holding the one digest sought for its type, so Lemma 12(ii) gives $`\Vert\bigoplus_{\tau}(P_{\tau}-\Lambda P_{\tau}\Lambda)\Vert\le 2.1k\sqrt{\eta}`$ on all states. This operator acts on the vectors $`[\xi\in\mathrm{dom}\,\mathcal{D}\cup K]\chi`$, whose squared norms sum to at most $n$. With two terms for each step, we end with

```math
\Vert\Psi\Vert\le 2T_q\sqrt{\varepsilon}+4.2\sqrt{n^3\eta}.
```

(2) *Clean databases.* Call $\mathcal{D}$ *unclean* if any of the following holds.

- Two cells of one type have the same digest.
- A cell fixes a set $J'$ as in (H2), and $R'(J')$ contains a point that names this same cell in the slot of (H2).
- Cells of the last round form a cycle. Here $X\to X'$ if the first gate constraint of $\mathrm{Ext}(\tau_X)$ at the head of $X'$ is true in $\mathcal{D}$.

Filling a cell changes whether $\mathcal{D}$ is clean only if the new value makes a collision, fills a slot or creates an edge into the cell (at most $n$ digests each), or is one of $u'$ digests in the second case. Together these have density at most $\eta_2$. The projector on unclean databases commutes with $\hat{O}$, and there are at most $2n$ swaps. By Lemma 12(i) they give it amplitude at most $2n\sqrt{2\eta_2}$, and so probability at most $8n^2\eta_2$.

(3) *The measurement is gentle.* Fix all cells but one, and run $\mathcal{E}$ with that cell empty. It seeks at most one digest of the cell's type for each of at most $n+1$ cells read. It tests the cell at most once, since it then halts. So $\varpi$, as a function of this cell, is constant outside a set of density $\eta_1$. For a projector $G=\Lambda\hat{G}\Lambda$, which has $2|K|$ swaps, Lemma 12(ii) now gives

```math
\Vert[G,\mathcal{M}]\Vert\le 4.2|K|\sqrt{\eta_1}.
```

The state after $\mathcal{M}$ need not be real: undoing the swap leaves a cell $X$ at $\bot$ exactly when $\mathcal{M}$ left it at $|+\rangle$. By Lemma 12(iii) this has probability at most $`2\eta_1\Pr[X\in\mathrm{dom}\,\mathcal{D}]`$, and so at most $2n\eta_1$ over all cells. Otherwise we read a true polynomial $f$.

(4) *The cases.* Take the first node visited at which Ext fails or an oracle constraint is false in $f$.

- *It is the top.* The projector $G$ on "the top constraints are true" fixes $\chi$. So this case has probability $\Vert(1-G)\mathcal{M}\chi\Vert^2\le(4.2k_0)^2\eta_1$.
- *It is another node.* Its parent's constraints are true, so $\mathcal{V}^f$ accepts by (H3). The index read agrees with the calls of $\mathcal{I}$, so some $W$ holds by (H1). The record contains a passed test of that $\xi$ and the $\tau$ under it, so $`P_{\varpi}\le\bar{P}`$. The probability is therefore at most $`\sum_{\xi,\tau}\Vert W\mathcal{M}\bar{P}\chi\Vert^2`$. Write $W\mathcal{M}=\mathcal{M}W+[W,\mathcal{M}]$. Since $W$ has weight at most $\bar{u}$ and $\sum\Vert\bar{P}\chi\Vert^2\le n$, the sum is at most $(\Vert\Psi\Vert+4.2\bar{u}\sqrt{n\eta_1})^2$.
- *There is no such node, but the extractor halts early.* It may halt at a miss on a constraint that is true in $f$. The record names that constraint, so this has probability at most $\Vert\Sigma\Upsilon\Sigma(1-\Upsilon)\Vert^2\le 2\eta$. The constraints that passed are true in $\mathcal{D}$, so a failed comparison, a $\xi_r$ that meets $R'(J)$ and a cycle give the three kinds of unclean database. And it cannot read too many cells, since $\chi$ has at most $n$ entries.

The bounds for bad challenges, unclean databases, the top, $\bot$ and a miss sum to at most $\kappa_q$. Distinct nodes have distinct cells $`\xi_{\ell}`$, so there are at most $n$ nodes.

(5) *Simulated proofs.* Let $\mathcal{X}$ be the set of round cells that one run of $\mathcal{S}$ programs. Each holds a fresh nonce or digest, so any given cell lies in $\mathcal{X}$ with probability at most $\eta$. First project on "$`\mathcal{X}`$ avoids $`\mathrm{dom}\,\mathcal{D}`$". This moves the state by at most $\sqrt{n\eta}$, which gives the term $N\sqrt{n\eta}$ outside $\kappa_q$.

From then on, leave $\mathcal{X}$ out of the conjugation, of $\Lambda$ and $\Psi$, and of the cycles. Lemma 12(iv) still holds, since it was proved in the plain picture. Programming the values $y$ is now the operator

```math
\mathrm{Pl}=|y\rangle\langle\bot|_{\mathcal{X}}\,[\mathcal{X}\text{ avoids }B(c)].
```

It commutes with $W$ on the cosets where $\mathcal{X}$ avoids $B^{+}$. On the others, a term of the commutator needs $\mathcal{X}$ to meet $K(c)$, either before or after $W$, and each has probability at most $\bar{u}\eta$. As $\sum\Vert\bar{P}\chi\Vert^2\le n$, a simulation adds $2\sqrt{n\bar{u}\eta}$ to $\Vert\Psi\Vert$. It remains to pass $\bar{P}$ and cleanness. Fill the cells of $\mathcal{X}$ in the order of the rounds, and recall that a drawn digest has probability at most $\eta$ given the challenges. A new cell alters $`\tau_{\xi}`$ only by holding the one digest of its type that is sought under $\xi$. So $\bigoplus(\bar{P}\,\mathrm{Pl}-\mathrm{Pl}\,\bar{P})\chi$ has root-mean-square norm at most $2\sqrt{n|\mathcal{X}|\eta}$. Likewise the new cells add at most $\sqrt{|\mathcal{X}|\eta_2}$ to the amplitude on unclean databases. Steps (1) and (2) allow $4.2|\mathcal{X}|\sqrt{n\eta}$ and $2|\mathcal{X}|\sqrt{2\eta_2}$ for this weight, which is more.

Finally, in a clean database a programmed $\xi_r$ names the programmed $`\xi_{r-1}`$, and a programmed $\xi_1$ names the statement that was simulated. So a child whose $\xi_1$ was not programmed has no programmed round, and every $W$ applies to it as before. ∎

### Collisions in App

Applications have hash accidents of their own, and the same proof can exclude them. The classical page needs this for supply integrity, the property that no value is created, and for its Lemma 19, in which a node's message stands for a list of facts about payments.

There a message names a list $l$ of at most $\bar{l}$ items of $\mathrm{GF}(2^{\sigma})$ by a hash chain from 0. It also holds the product $`\prod_{\mathsf{s}\in l'}(\mathsf{c}+\mathsf{s})`$ over a multiset $l'$ of at most $\bar{l}$ items, which the node selects from its two input lists and its own items. The field element $\mathsf{c}$ is the hash of the name and of a digest of the input names, the node's own items, the selection and, last, a salt. An opened list is *wrong* if its product matches but $l\ne l'$ as multisets. Assume that these calls, and the chains of opened lists, are gate or top constraints. Assume also that no other points of App have slots, and that these have at most two.

Now conjugate and count App too, test its gates against $\mathcal{D}$, and compare digests across its types. Call two more things unclean: a zero digest, and a $\mathsf{c}$ at which $l$ and $l'$, as read under it, have at most $\bar{l}$ items each and equal products, though they differ. A new value can change these by filling a second slot, by being 0 or by being a root of the difference, so $\eta_2$ grows by $(n+\bar{l}+1)\eta$. When extraction succeeds, all gate constraints now hold in a clean database. So at $N=0$, an event on the attacker's output has probability at most $\kappa_q$ if, for every $H$, it forces each DAG whose nodes all satisfy $\Phi$ to have a wrong list, or a collision or zero among the constraints' digests.

### Classical calls cost less

Theorem 13 charges a classical call as if it were a step of Grover's search. Made one at a time, $T$ calls contribute a term of order $T^2\varepsilon$, where classically they would cost $T\varepsilon$. This matters because honest provers make a great many calls. At profile P1 and the counts of Section 6, with the provers as part of the attacker, their calls alone take the bound of Theorem 13 to 1 at about $2^{39}$ proofs, or $2^{47}$ if calls made in parallel count as one step. Since calls are copied to the history, the errors from their bad challenges ought to be orthogonal and add in squares. With a somewhat higher degree we can prove this. The terms in $\eta$ stay as they are, and Theorem 20 sketches how to lower those.

**Theorem 14 (classical calls).** Let $T_q$ sum over queries only, and let $d\ge 5$ or $D\ge m+2\delta+\delta'+\lceil\log_2(T+1)\rceil$. Then Theorem 13 holds with $T_q$ replaced by

```math
T_q+\tfrac{1}{2}\sqrt{tn'}+\tfrac{1}{2}\sqrt{T}+\sqrt{n}.
```

*Proof.* Only step (1) of the last proof changes. We use a *second locator*, which is blind to the set $Q$ of points called so far. Define $R(Q)$ like $R'$, with degree $\lceil\log_2(T+1)\rceil$ in place of $\delta'$. Repeat the proof of Lemma 10 with only those members of $V_2$ that vanish on $Q\setminus C$. This gives sets $B_Q(c)$ and $K_Q$, and offsets $`\psi_w^Q=\phi(qq_Q\mathrm{eq}_w)`$ for $w\notin R(Q)$, where the new factor $q_Q$ vanishes on $Q\setminus C$ and is 1 at $w$. The counterpart of an empty cell is

```math
F^Q=[\xi\text{ avoids }R(Q)\text{ and }B_Q(c),\ \psi_{\xi}^Q=0],
```

which is diagonal in $\phi$, like $F$. We use four facts.

- (a) Adding a member of $\langle Q\rangle$ changes neither $B_Q$ nor $F^Q$, and Lemma 12(iv) holds for $F^Q$.
- (b) If $Q\subseteq Q'$, then $`B_{Q'}\subseteq B_Q`$. If also $\xi$ avoids $R(Q')$, then $F^{Q'}-F^Q=F^{Q'}[\xi\text{ meets }B_Q]$.
- (c) The difference $`\psi_{\xi}^Q-\psi_{\xi}`$ depends only on $c$. So $F^Q$ acts on $\xi$ alone, controlled on $c$, and commutes with $`P_{\tau}`$.
- (d) At most $n$ of the cells that count in the weights have $F^Q=0$. Indeed $|R(Q)\setminus Q|\le|Q\setminus C|$, so those that meet $R(Q)$ or are programmed number at most the total weight of calls and programmings. Only queries add to the others, at most $k$ each, since by (a) and (b) calls do not.

We must bound $`\bigoplus WP_{\tau}\chi_{\xi}`$ at the end, for $`\chi_{\xi}=(1-F)\chi`$. We reach these vectors by starting from $`\chi_{\xi}=0`$, applying each step to $`\chi_{\xi}`$, and making corrections that lie in the range of some $F^Q$ or of $F$. By (a) and (c), a correction costs $\sqrt{\varepsilon}$ times its norm. Moving $`P_{\tau}`$ past a step costs $4.2k\sqrt{n\eta}$ as before, because that bound holds on all states and, as we show below, the squared norms of the $`\chi_{\xi}`$ sum to at most $n$. There are four kinds of correction.

*A query.* We go from $`\chi_{\xi}=(1-F^Q)\chi`$ to the same form after the query. Put $F_K=F^Q[\xi\in K_Q]$. Then $1-F^Q+F_K$ is constant on cosets, so $(1-F^Q)O=O(1-F^Q+F_K)-F_KO$. The two corrections cost $2\sqrt{k\varepsilon}$, or $2T_q\sqrt{\varepsilon}$ over all queries.

*A run of calls.* Let a run $`O_{*}`$ of consecutive calls take $Q$ to $Q'$, and put $\Omega_i=[\xi\text{ leaves }B_Q\text{ at call }i]$. By (b), $1-F^Q=1-F^{Q'}+F^{Q'}\sum_i\Omega_i$, and by (a), $F^{Q'}$ commutes with $`O_{*}`$. So the correction is to drop $`F^{Q'}O_{*}\sum_i\Omega_i\chi`$. Each $\Omega_i$ commutes with the earlier calls, and a cell that has left stays out, so the vectors $`O_{*}\Omega_i\chi`$ are orthogonal. Over all $\xi$, their squared norms sum to the mean number of cells that left. Cells enter $B_Q$ only at queries, at most $n'$ in all. So the $t$ runs that follow queries cost at most $\sqrt{tn'\varepsilon}$ together.

*A call that locates the cell.* Just before a call that makes $\xi$ meet $R(Q)$, end the run for $\xi$ and add $F^Q\chi$. This happens at most once in a history, so these corrections are orthogonal, and a history has at most $T$ such cells. They cost $\sqrt{T\varepsilon}$.

*The end.* We return to the first locator by $1-F=(1-F^Q)+F^Q(1-F)-F(1-F^Q)$. These two corrections cost $2\sqrt{n\varepsilon}$, by (d).

*The norms.* Within a run $`\chi_{\xi}`$ is not a projection of $\chi$, and on a single history the squared norms can sum to more than $n$ times its probability. But Section 2 needs only their sum over histories none of which extends another. The cells that meet $R(Q)$ have $`\chi_{\xi}=\chi`$, and by (d) their number is at most the weight of the calls so far. For the other cells the sum rises only when a query adds $F_K\chi$, by at most $k$ times the probability of its history: steps do not raise it, and the other corrections remove an orthogonal part. The total is therefore at most the mean weight of all steps so far, and so at most $n$.

*Programming.* This does not end a run. It leaves $c$ unchanged and acts only on $\mathcal{X}$, so it commutes with each $\Omega_i$, and with $F^Q$ for the cells $\xi\notin\mathcal{X}$ that we still track. Keep the branch on which the projection of step (5) fails, and let it end there, so that no cell leaves $B_Q$ on it later. With that branch, programming is an isometry on real states, and all the vectors above are real. So the $`O_{*}\Omega_i\chi`$ are still orthogonal. For $`i<j`$, undo the steps from call $j$ on: what is left of the second vector has $\xi$ meeting the tied set just before call $j$, on the branch that goes on, and there the first has $\xi$ avoiding it. Discarding the ended branch can only lower the norms.

The four costs sum to $2\sqrt{\varepsilon}$ times the quantity in the theorem. ∎

## 5. Zero knowledge

The simulator programs cells that hold a fresh nonce or digest. Classically this goes unnoticed because the attacker is unlikely to have located them, and the compressed oracle allows much the same argument. The plain register of an empty cell is in the state $|+\rangle$, so swapping it with a fresh $|+\rangle$ changes nothing. And since the database has at most $n$ entries, a cell that is hard to guess is very likely empty.

There is one complication. An honest prover calls $f$ off the cube, and those answers can depend on the cells that we program. So we also need to move programming past other steps. We call the register that holds a drawn value a *spare register*.

**Lemma 15 (reprogramming).** Let $\chi$ be a real state and $\mathcal{X}$ a random set of cells, outside App unless App is conjugated and counted. Suppose that each cell lies in $\mathcal{X}$ with probability at most $\eta'$, given everything on which the oracle's state and the steps below depend. Those steps may read copies of the drawn values, but do not act on the spare registers. Let $\mathrm{Sw}$ program $\mathcal{X}$, and let $\mathrm{Sw}'$ program only the cells of $\mathcal{X}$ that avoid $B(c)$. Then the following hold on $\chi$, with errors measured by their root-mean-square norm over $\mathcal{X}$.

- (a) If the spare registers are in uniform superposition, $\mathrm{Sw}$ fixes $\chi$ up to $2\sqrt{n\eta'}$.
- (b) $\mathrm{Sw}$ commutes with a run of calls up to $2\sqrt{n\eta'}$.
- (c) $\mathrm{Sw}$ equals $\mathrm{Sw}'$ up to $2\sqrt{n\eta'}$, and $\mathrm{Sw}'$ commutes with a step of weight $k$ up to $4\sqrt{k\eta'}$.

*Proof.* (a) $\mathrm{Sw}$ exchanges two uniform states unless $\mathcal{X}$ meets $`\mathrm{dom}\,\mathcal{D}`$, which has probability at most $n\eta'$.

(b) Fix a history of the run, and take $B^{+}$ for all of its points together. The event that $\mathcal{X}$ meets $B^{+}$ commutes with $\mathrm{Sw}$ and with the run, and outside it these two commute. So the two orders give unit vectors that agree outside the event, and hence give it the same probability. With the calls first, that probability is at most $n\eta'$, since $B^{+}$ meets at most $n$ of the cells that count in the weights.

(c) $\mathrm{Sw}'=\mathrm{Sw}$ unless $\mathcal{X}$ meets $B(c)$. Programming only the cells that avoid $B^{+}$ commutes with the step exactly, and equals $\mathrm{Sw}'$ unless $\mathcal{X}$ meets $K(c)$. That costs $2\sqrt{k\eta'}$ before the step, and as much after it. ∎

**Theorem 16 (zero knowledge).** Assume the degrees of Lemma 10 and (H4). Let $\mathcal{A}$ query $f$ in superposition and make $N$ classical requests $(x,\theta)$. A request tests by calls that $\theta$ is good, and if so returns a proof, made by $\mathcal{P}$ in the honest world and by $\mathcal{S}$ in the simulated one. Let $\lambda$ be $\ell$ plus the height of the tallest tree that meets Hid. Let $n$ sum over all steps of the honest world, and $T_q$ over all but the provers' calls on round cells and Hid. Then $\mathcal{A}$ distinguishes the two worlds with advantage at most

```math
N\Big(\zeta+(4\lambda+4)\sqrt{n\eta^{*}}+n\eta^{*}\Big)+4T_q\sqrt{N\eta^{*}}.
```

The theorem is for provers with true randomness. Lemma 24 extends it to randomness hashed from a fresh secret seed, as in the prototype. Neither covers a seed that is known, replayed or later revealed.

*Proof.* We turn the honest world into the simulated one in five steps. A *unit* is a cost of $`\sqrt{n\eta^{*}}`$ per proof.

(1) *Program the round cells.* A prover alternates runs $O_r$ of calls, on its trees and off the cube, with calls on $\xi_r$ and its tries. The runs depend on earlier challenges, but on no nonce or state $\mathrm{st}$. Draw the values of all round cells in advance. Round by round, we reach the order in which $O_1,O_2,\ldots$ come first, followed by swaps $`\mathrm{Sw}_1,\mathrm{Sw}_2,\ldots`$ that program the rounds.

First insert $`\mathrm{Sw}_r`$ before the calls of round $r$, which then just read the drawn values. It commutes with the earlier swaps, so we can apply Lemma 15(a) to the state before them, which is independent of the drawn $`\mathrm{st}_{r-1}`$ (for $r=1$, of the nonce). The lemma's event is taken over all grinding counters at once, though only the tries that are used are swapped. Then move $`O_{r+1}`$ ahead of all the swaps by Lemma 15(b). Each use of the lemma costs 2 units, or $4\ell$ in all.

(2) *Program Hid.* The challenges and messages no longer depend on the trees' digests, and they fix Hid. Program it in the same way, level by level from the leaves up. A leaf has min-entropy $s$, and every other point holds a drawn digest. This costs 2 units per level.

(3) *Leave Hid alone.* Compare with the world that never calls or programs Hid, and uses only its drawn digests beside the opened paths. Let $\mathrm{Sw}'$ cover Hid for all proofs so far, a set that holds any given cell with probability at most $`N\eta^{*}`$. The state of (2) stays close to the state of this world with $\mathrm{Sw}'$ applied to it. By Lemma 15(c), keeping it so costs 2 units at a proof and $`4\sqrt{kN\eta^{*}}`$ at each step, unless a hidden cell repeats, which has probability at most $`n\eta^{*}`$ per proof. In the end $\mathrm{Sw}'$ acts only on registers that $\mathcal{A}$ does not see.

(4) *Simulate the view.* Given the calls, the view is a classical sample, and by (H4) we may draw it from $`\mathcal{S}_0`$.

(5) *Delete the prover's calls.* The answers at the prover's points, other than $Z$, are now unused. These calls commute with queries, and together they pass each later programming by Lemma 15(b), for 2 units. Move them to the end and delete them. Then make $Z$ uniform by (H4), which with (4) costs $\zeta$ per proof. ∎

## 6. Numbers, open problems and related work

### The prototype and the hypotheses

We [evaluate the bounds](../../code/quantum-proofs/quantum-query-pcd/bounds.py) for [the prototype](../../code/recursion/low-degree-oracle-pcd), in the form that merges two proofs. Theorems 27 and 28 of [the classical page](../recursion/low-degree-oracle-pcd.md) prove (H1), (H2) and (H4) for its protocol, given true randomness and an index with five properties, (I1) to (I5). Here we use that page's terms for the index and the witness $\mathsf{W}$.

The protocol differs from Section 2 in three ways, none of which changes a proof. There is one circuit, known to all, so idx is plain data, no path is opened under it and no indexer is called. The verifier also evaluates a public polynomial $\Psi$, and we count the truth of a parent's claims on $\Psi$ as part of what it means for the circuit to accept. And the point $\mathsf{T}^{\circ}$ at which $\Psi$ is evaluated is treated like $Z$ in (H4): it is fixed by $\theta,\rho,\omega_1$, the pair is uniform given $\rho$, and $`\mathcal{S}_0`$ takes both.

**The index.** The code writes the verifier as a list of 21,179 operations on 27,192 words. [A program](../../code/quantum-proofs/quantum-query-pcd/prototype/recursion.cpp) reads the index, checks (I1) to (I5), and places the verifier's words at positions of $\mathsf{W}$, once for each side. It then checks the following, by comparing coefficients and positions exactly.

- Each equation of the list is an equation of the index, in the class of a child on that side or in class 0. The index also equates the side's copies of 1 and idx with the public words.
- Each of the 1,325 calls is a gate with the same input words, output words and type. The 26 calls that draw challenges fix all eight output words.
- The child's $(Z,v)$ and its two values of $\Psi$ lie at the side's accumulator and at two of the claims on $\Psi$.
- The other equations of the child's class copy its message to where $\Phi$ reads it, and nothing else outside the side reads the child's words.
- A gate's type lies outside App only if it is one of these calls and the child's flag is set.

This gives (H3) for that list. Let $\mathsf{W}$ be good, with a child flagged on some side, so that the equations of that class hold. Read a proof off the words that the verifier takes from its input, and run the verifier on it. By induction along the list, each word that it computes equals the word of $\mathsf{W}$ at its position, and each test passes. Most words are set equal to a sum of products of earlier words, or are the answer to a call, and for these the first two checks are enough. Four kinds of word are computed by other means, and only tested by equations.

- The bits of a word are forced to be 0 or 1 and to sum to it along a basis, so they are unique.
- The base-5 digits of an address are forced to be in unary. The program tries every value of the bits against every string of digits, and the remaining test passes only when the two numbers are equal.
- A digest is placed among its siblings by such a digit, and two equations put it at the place that the digit names.
- Grinding by $g$ bits asks for a chain of roots, $y=a_1^2+c_1a_1$, $a_1=a_2^2+c_2a_2$ and so on, which nothing else reads. The roots are not unique. But the maps are additive, so the $y$ that have a chain form a subspace. By linear algebra it is the set of words with $g$ zero bits, and the verifier's own choice of roots passes on all of it.

We take for $\Phi$ the relation that the remaining equations and gates impose. By the last check, its gates lie in App for every witness. The program does not check that this relation is the intended rule for payments, or that it treats a side without a child as an empty input. The classical page assumes both, in part (c) of its Assumption (the implementation).

**The code.** We [test](../../code/quantum-proofs/quantum-query-pcd/prototype/verifiers.cpp) that the list of operations is the protocol's verifier by comparing it with a second verifier, which builds every claim from its definition. They agree on honest proofs, and also on random strings where one word is solved for to make the last equation hold. If any one word of an honest proof, or of a digest named by a slot, is changed at random, the list rejects the result, except where only the last challenge moves: an honest message passes every value of it, so one new counter in eight gives another accepted proof of the same statement. [A log of the prover's calls](../../code/quantum-proofs/quantum-query-pcd/prototype/types.cpp) exhibits the layout of Section 2: each type outside App has one point, not counting tries, is named at most once, and has the same slots across two different runs. The figures below therefore hold for the protocol with this index, given these programs, if the list is the protocol's verifier on all inputs. For the code, they further assume that its prover runs the protocol on all inputs.

**Parameters.** The prototype has $m=1{,}312$, $a=8$, $u=u'=2^{22.8}$, $\zeta=0$ and $s=1{,}024$. A mergeable proof has $\ell=139$ rounds and trees of height at most 10, so $\lambda=149$. [On average](../../code/recursion/low-degree-oracle-pcd/costs/queries.py) a mergeable proof makes $2^{23.5}$ calls ($2^{22.45}$ of them off the cube), a simulation makes $2^{21.1}$, and a verification $2^{10.4}$. These means become bounds if honest parties stop once the tries of a round, summed over all proofs, pass the cap in Section 2 of the classical page. Simulated tries do so with probability below $2^{-256}$ per round, and so honest ones with at most the bound of Theorem 16 more. The code does not stop at the cap, so for it this probability adds to every figure that counts a prover's calls. The refined figures may take it from Theorem 21 instead.

The degree is $D=2{,}048$. Theorem 14 needs 1,594 (at $\delta=87$, $\delta'=23$ and $`T<2^{85}`$), and the larger numbers of queries in the figures for zero knowledge and for P2 need 1,615 ($\delta=113$, $`T<2^{54}`$) and 1,678 ($\delta=129$, $`T<2^{85}`$). The last figure keeps $m=1{,}312$, which has room for only three 384-bit slots. A tree point with five of them, as in a mergeable proof, needs $m=1{,}952$. Theorem 14 then needs degree 2,318, more than the prototype has, and the point no longer fits one block of its hash. Fewer slots would raise the counts instead, on which the bits at P2 hardly depend.

### Many queries

Take first an attacker who sees no honest proofs. The table gives $\log_2$ of the number of queries to the ideal oracle at which the extraction bound reaches $2^{-20}$, 1/2 or 1. Profile P1 is the prototype's $\varepsilon=2^{-128}$ and $\sigma=256$. For P2 we put $\varepsilon=2^{-256}$ and $\sigma=384$, and keep the other counts.

| Profile | One query asks for | Theorem 13 at $2^{-20}$ | at 1/2 | at 1 | Theorem 14 at 1/2 | at 1 |
| --- | --- | --- | --- | --- | --- | --- |
| P1 | a cube point | 53.0 | 62.5 | 63.0 | 62.5 | 63.0 |
| P1 | an off-cube point | 52.5 | 62.0 | 62.5 | 61.4 | 61.9 |
| P1 | all planes at an off-cube point | 49.0 | 58.5 | 59.0 | 57.9 | 58.4 |
| P2 | a cube point | 116.9 | 125.4 | 125.8 | 125.4 | 125.8 |
| P2 | an off-cube point | 116.4 | 124.6 | 124.9 | 124.4 | 124.8 |
| P2 | all planes at an off-cube point | 111.3 | 117.8 | 118.2 | 117.8 | 118.2 |

At P1 the term for bad challenges leads, so in Theorem 13 a query of weight $k$ counts as $\sqrt{k}$ queries on the cube. All 128 planes have weight 256, which costs four bits. Off the cube Theorem 14 loses another 0.6 bits through its term in $\sqrt{tn'}$, the price of its cheaper calls. At P2 the terms for collisions matter too, and they grow faster with the weight. The last row takes a 128-bit field. At P2 the prototype's curves need a 256-bit field (Section 4 of [the classical page](../recursion/low-degree-oracle-pcd.md)), which lowers that row by about one more bit.

### Many honest proofs

Honest calls count in $n$, so a busy chain raises the bounds even for an idle attacker. The next table gives $\log_2$ of each bound at P1, rounded, after a single cube query. Each proof is verified once, and calls that a prover makes in parallel count as one step. The provers use true randomness, or by Lemma 24 a fresh uniform 512-bit seed for each proof. Results 17 and 20 to 24 are in the appendix.

| Bound | Result | $2^{30}$ proofs | $2^{46}$ proofs |
| --- | --- | --- | --- |
| Extraction, with the provers counted as part of the attacker | Theorem 14 | −71 | −40 |
| The same, refined | Theorem 20 (sketch) | −74 | −58 |
| Extraction, with all proofs simulated | Theorem 14 | −74 | −49 |
| Zero knowledge | Theorem 16 | −62 | −38 |
| The same, refined | Theorem 21 (sketch) | −104 | −96 |
| Removing the proofs from a game | Corollary 17, with Theorem 14 | −49 | −25 |
| The same, refined | Corollary 22 (sketch) | −73 | −57 |

The third row is a bound for the simulated world. To carry an event that the attacker can see over to honest provers, add the fourth row, which is larger.

The counts are those of a mergeable proof. A final proof takes $2^{24.9}$ calls to make, $2^{23.2}$ to simulate and $2^{11.0}$ to verify, and has $\lambda=130$. If every proof has these counts, the last column reads −37, −57, −43, −37, −96, −22 and −55. In the table's own setting, if every call is a step of its own, Theorem 16 gives about −57 and −33. If the query leaves the cube, only Theorem 21 moves, to −85 and −69. If it asks for all planes, Theorem 21 gives −82 and −66, and Corollary 22 gives −70 and −54.

The honest load does little to the number of queries that extraction can withstand. Beside as many as $2^{56}$ proofs, the first three rows keep the figures of Theorem 14 in the last table, though the first bound then starts at about $2^{-10}$. So do the last two rows. Zero knowledge lasts much longer, since its bound has no term in $\varepsilon$. Theorems 16 and 21 reach 1 at $2^{111}$ cube queries beside $2^{30}$ proofs, and at $2^{103}$ beside $2^{46}$.

For a whole game, suppose that winning $`\mathsf{G}_0`$ needs one of a hidden set of points in App. That is, there is a second world whose function differs only on that set, and whose challenger gives the same answers. There no one wins without a classical query in the set, and the set holds any given point with probability at most $2^{-127}$, given that world's function and the run so far. Then $q$ quantum and $c$ classical queries win with probability at most $(2q+\sqrt{c})^22^{-127}$, by Lemma 3 of the page on [our stateless hash-based signer](../signing/stateless-hash-signer.md). Theorem B there bounds forgery in this way, at about this probability, though in a game of its own: fitting it into $`\mathsf{G}_0`$ is a separate step.

In Corollary 17, each simulation and each verification has one point off the cube, which adds 4 to $q$. The classical queries are the tests of at most $n$ nodes, with the 2,800 gates each of [the prototype's circuit](../recursion/low-degree-oracle-pcd.md#two-stages-of-curves). Beside $2^{40}$ proofs, the bound starts at about $2^{-34}$ and reaches 1 at $2^{62.2}$ cube queries. The attacker's own points off the cube also add 4 each. So the bound reaches 1 at $2^{60.4}$ queries off the cube, and at $2^{53.5}$ queries for all planes, whose 128 points add 512. The sketches of Corollary 22 and Lemma 23 lower the start to about $2^{-63}$, and raise these two figures to $2^{61.1}$ and $2^{57.6}$.

### Open problems

- (a) Theorem 13 keeps the gates of $\Phi$ in App. Does soundness under the true oracle survive if $\Phi$ also hashes in the proof system's own domain?
- (b) Do the algorithms of results 20 to 23 also run in polynomial time?
- (c) The theorems exclude advice that depends on $f$. Does adding a salt extend them to such advice?
- (d) Suppose that the attacker knows the prover's randomness. Does a deterministic prover with a secret $\sigma$-bit key still hide its witness, except that a repeated input repeats the proof? Remark 9 of the classical page sketches the classical case.

We also leave open randomness that is revealed later, games that use the extracted witnesses while they run, and a model in which the cube holds an ideal permutation with its inverse.

### Related work

The tools that we adapt were made for a plain random oracle. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) use the compressed oracle to prove hash-based succinct arguments secure against quantum queries, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) extend this to reductions, with adaptive extraction that needs no rewinding. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) develop the compressed oracle for parallel queries, and [Foxman et al.](https://eprint.iacr.org/2026/1510) build one for any closed group of unitaries. The commutator bounds of Lemma 12 are of the kind that [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) prove. In [later work](https://eprint.iacr.org/2022/270) they extract online from Fiat–Shamir proofs with one challenge and Merkle commitments, with an error whose two leading terms have the shapes of those of Theorem 13. Corollary 11 is the quantum form of the classical emulator of [Chen et al.](https://eprint.iacr.org/2023/587) (Lemma 5.5).

Lemma 15 is our counterpart of the adaptive reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361), whose bound [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) tighten. The appendix records classical calls beside a compressed oracle, as [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) do for collision finding, in a framework that [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend.

[Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076) and [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) prove proof-carrying data secure against quantum attackers at constant depth, starting from arguments that use no oracle.

### Lean and code

The [Lean files](../../lean/quantum-proofs/quantum-query-pcd) prove Lemma 10 in both models without repeated variables, and at the prototype's parameters (`locator_individual`, `locator_total`, `locator_prototype`). They prove Lemma 12 (`one_cell`, `fresh_cell`), Corollary 11 (`emulator_individual`, `emulator_total`), Theorems 13 and 14 (`extraction_individual`, `extraction_total`, `calls_individual`, `calls_total`), Lemma 15 (`reprogram_fresh`, `reprogram_calls`, `reprogram_step`) and Theorem 16 (`zero_knowledge_declined`). One instance extracts and another hides, both at the prototype's oracle, though the first is not succinct and the second is not sound. The other results are argued on paper: Theorems 20 and 21, Corollary 22 and Lemma 23 as sketches, and the rest in full. The [programs](../../code/quantum-proofs/quantum-query-pcd) compute the figures above, check the prototype's index, and test single steps of the proofs over small fields.

The Lean forms differ from the page's. Each step's kind and weight are fixed beforehand; running time is not modeled. Because the extractor may read any number of cells, $\eta_1=(n+\bar{u})\eta$; in isolation, this leaves the figures above unchanged. The bound of $n$ is on the nodes that are not simulated. In Theorem 16 the counts include App, $T_q$ includes the round cells and Hid, a prover's points off the cube are charged twice, and the bounds on $Z$ and on salts are assumed for every $f$. The finer differences are listed in the folder's README.

In the Lean form of Theorem 16 the attacker tests a trace in one step. If the test fails, a fixed prover that reads neither the statement nor the trace answers instead; the simulator also programs cells for that answer. The form without such an answer (`zero_knowledge`) requires that the step before a request lead to a good trace from every state of the memory. Once every good trace has a gate holding the digest of another, as in the prototype's circuit, no attacker that makes a request within the theorem's counts satisfies that condition (`chain_untested`).

Fixed weights matter for grinding. Because the simulator draws its tries apart from everything else, we may fix their numbers in advance and average the bound. Honest provers' tries can be pooled between two queries, if the provers apply the cap to every run of consecutive proofs. With these two steps, both argued on paper, the Lean form of Theorem 14 yields the first and third rows of the table for $2^{30}$ and $2^{46}$ honest proofs. In the Lean form of Theorem 16, each proof is charged a cap on its own tries and the simulator programs every try up to the cap. At 75 times the mean of each round, the fourth row becomes −60 and −36, and the third row beside that simulator becomes −69 and −31, so that at $2^{46}$ proofs it is the larger of the two. In Theorem 14 honest provers bear the same cap if a query may fall between any two proofs. The numbers of cube queries that the bounds withstand are unchanged beside $2^{46}$ proofs (`calls_P1` has $2^{62}$ for extraction). Beside $2^{56}$ proofs, the bounds for extraction start at about 1/2 at that cap.

## Appendix. Games, recorded calls, seeded randomness and running time

### Removing the proofs from a game

An application would like to argue about its own security with the proofs out of the way. So we compare a game $\mathsf{G}$ that has proofs with a *bare game* $`\mathsf{G}_0`$ that has none. The *gap* is the difference between the probabilities of winning them.

In $\mathsf{G}$ a challenger calls $H$ on App and makes honest nodes, which satisfy $\Phi$ over honest or accepted children, with fresh randomness that it then erases. It may *release* a node's proof to the attacker, once and at any time, and it verifies $`N_{\mathcal{V}}`$ claims from the attacker, accepting them only under the honest index. It makes no other use of a proof's bytes.

The bare game has only a random function on App. A release shows just the node's message, and the attacker names new bytes to stand for the proof. A claim that repeats an earlier one gets the same verdict, and a released one is accepted. Any other claim needs a DAG. Each of its nodes must satisfy $\Phi$ when tested on App, unless it is childless and was released earlier.

**Corollary 17 (bare game).** Assume the hypotheses of Theorems 13 and 16, and let $N$ count all nodes that may be released. In $`\mathsf{G}_0`$ let the challenger use only the validity of a DAG, reject a claim that lacks one, and end the game at a false one. Let $n$ and $T_q$ bound their sums in both worlds of Theorem 16, with the recomputation of Theorem 13 at the end, and assume that $`\eta'=\eta_1+N_{\mathcal{V}}\eta\le 10^{-3}`$. Then for every $\mathcal{A}$ there is an attacker $\mathcal{B}$ on $`\mathsf{G}_0`$, which makes $2\iota$ more quantum queries on App for each off-cube point, such that the gap is at most the bound of Theorem 16 plus

```math
4T_q\sqrt{N\eta}+N\big(10\sqrt{n\eta}+4n\eta\big)+\kappa'+\big(3N\sqrt{n\eta}+\kappa'+\sqrt{\kappa_q}\big)^2,\qquad\kappa'=4.2n\sqrt{\eta'}.
```

Here $\kappa_q$ is that of Theorem 13 or, given its degree, of Theorem 14. In the last two terms, and for $\mathcal{B}$, the counts omit the provers' calls and the tests of traces.

There are two obstacles. The attacker $\mathcal{B}$ hears of a node only at its release, so the simulation must wait until then. And it must hand in a DAG with each claim, while Theorem 13 measures once, at the end.

*Proof.* A *unit* is now a cost of $\sqrt{n\eta}$ per node. All the runs that we compare end in unit vectors, so the norm of their difference bounds the gap between them.

(1) *Simulate.* Under the true oracle a repeated claim gets its old verdict, a released proof is accepted by completeness, and so the trace of an honest node is good. So we may let the challenger answer such claims without calls, and test each trace by calls. By Theorem 16, simulate each of the $N$ nodes when it is made, and ignore the outcome of the test. A failed test has probability 0 in $\mathsf{G}$, so counting it as a win for one inequality and as a loss for the other shows that it costs nothing more.

(2) *Delete the unused calls.* Nothing now reads the tests, or the provers of nodes that are never released. Their calls commute with all steps, and do not depend on the nonces and digests that later simulations draw. So those made so far pass each programming together, by Lemma 15(b), for 2 units. At the end we delete them.

(3) *Delay the programming.* Call a node *pending* from when it is made until it is released. Nothing reads its proof in that time. Compare with the run that programs a node's cells only at its release, and let $\mathrm{Sw}'$ cover the cells of all pending nodes, a set that holds any given cell with probability at most $N\eta$. For this comparison alone, let both runs abort when a new node's cells meet those of an earlier one. Adding the abort to the first run and removing it from the second each cost $n\eta$ per node. The first run then stays close to the second with $\mathrm{Sw}'$ applied to it. By Lemma 15(c) this costs 2 units when a node is made, $4\sqrt{kN\eta}$ at each step, and 2 units at the release. Programming other cells commutes with $\mathrm{Sw}'$. In the end $\mathrm{Sw}'$ acts only on the oracle's registers.

(4) *Delay the simulator's calls.* The calls of pending nodes are unused until their release, and pass the programming of each other node as in (2), for 2 units. Now $\mathcal{S}$ runs at the release, and by (H3) needs only the index and the message. Let $\chi$ be the state of this run, in the compressed picture of Theorem 13.

(5) *Measure at each claim.* When $\mathcal{V}$ accepts the $i$-th new claim, $\mathcal{B}$ runs $\mathcal{E}$ on it, and measures the record $\varpi_i$. The top node of this run holds the calls made for this claim, the index and the statements simulated so far, and only the cells programmed so far count as programmed. The record names the cells read. The limit of $n$ distinct cells is shared: it includes those named in the earlier records. Let $\chi^{\circ}$ be the state of this run, in which we do not yet use the records. Let $`\mathcal{M}_i`$ measure $\varpi_1,\ldots,\varpi_i$ one after another on the same database, each with the programmed cells of its own time. We compare $\chi^{\circ}$ with $`\mathcal{M}_i\chi`$, where $i$ counts the claims accepted so far. A new measurement is the same isometry on both.

Fix all cells but one, and make the $i$ runs with that cell empty. Together they seek at most one digest of its type for each of at most $n+1$ cells read, and each run tests it at most once. So what $`\mathcal{M}_i`$ measures is constant outside a set of density $\eta'$, and by Lemma 12(ii) it commutes with a step of weight $k$ up to $4.2k\sqrt{\eta'}$, on all states.

At a programming let $\Pi$ be the projector on "$`\mathcal{X}`$ avoids $`\mathrm{dom}\,\mathcal{D}`$", which commutes with $`\mathcal{M}_i`$. Since $\chi$ is real, $\mathrm{Sw}$ acts on $\Pi\chi$ and on $`\mathcal{M}_i\Pi\chi`$ as $\mathrm{Pl}$, and $(1-\Pi)\chi$ costs 1 unit on each side of the commutator. Filling the cells in the order of the rounds changes a record with probability at most $|\mathcal{X}|\eta'$, so $\mathrm{Pl}$ costs at most $\sqrt{2|\mathcal{X}|\eta'}$, which is less than a step of that weight. Hence the two vectors end within $\kappa'$ and 2 units. A measurement of the oracle's registers at the end does not change what $\mathcal{A}$ and the challenger see.

(6) *The DAGs are valid.* Let $\mathcal{B}$ hand in the DAG of $\varpi_i$. The challenger's tests are calls on App, which is never conjugated or programmed, so they commute with everything above. Thus $`\mathsf{G}_0(\mathcal{B})`$ agrees with the run of $\chi^{\circ}$ until one of three events.

- *Old bytes.* The bytes of a release are those of an earlier claim or release. They hold a fresh nonce, and each new claim or release called or programmed a cell, so this has probability at most $n\eta$ per node.
- *Late programming.* A cell is programmed after being named among the first $n$ cells of the records. The records are classical, and $`\mathcal{X}`$ is drawn after them, so this too has probability at most $n\eta$ per node.
- *A bad record.* There is no late programming, but some $\varpi_i$ gives no valid DAG. Let $E$ be the projector on this event, which reads the records, the history and App.

To bound $\Vert E\chi^{\circ}\Vert$, let $\chi'$ be the state of the run of (4) with $\Pi$ applied before each programming, as in step (5) of the proof of Theorem 13. Comparing as in (5) above, we now pay 1 unit at a programming, for $`\mathrm{Sw}\,\mathcal{M}_i(1-\Pi)\chi'`$. So $\chi^{\circ}$ ends within $\kappa'$ and 1 unit of $\mathcal{M}\chi'$, where $\mathcal{M}$ makes all the measurements at the end. There all runs read the final database, and a run asks whether a cell was programmed only after reading it. So without late programming, each run goes as it would with the final set of programmed cells. On a database with at most $n$ entries, $E$ therefore implies that the extractor of Theorem 13, which takes the same claims in order and halts at the first failure, fails too. Both events are diagonal in $\mathcal{D}$ and App. Hence $\Vert E\mathcal{M}\chi'\Vert\le\Vert E'\chi'\Vert$, for the projector $E'$ on that failure.

Theorem 13 wants the top constraints recomputed. Let $G$ be the projector on "$f$ still has the recorded values at the points called for the index, the accepted claims and the simulated statements". It commutes with steps, and a call makes its own factor of $G$ true. It has weight at most $k_0\le n$, and its points do not depend on the nonces and digests drawn later. So it commutes with $\mathrm{Pl}$ up to 2 units, as $W$ does in step (5) of that proof, and $(1-G)\chi'$ has norm at most 2 units. Recomputing leaves $G\chi'$ as it is, so this vector is the branch of Theorem 13's run in which all recomputed values match, and $\Vert E'G\chi'\Vert^2\le\kappa_q$. This gives the last term.

Finally, $\mathcal{B}$ has no table of App. It reads App as in Corollary 11, whose proof uses only $c$ and so holds on all states. Steps (2) to (5) cost 10 units. ∎

The same method should hide the tree of merges. In Lemma 19 of the classical page, a node's message depends on its inputs through $\mathsf{c}$, which lies two calls above a salt of at least $\sigma$ fresh bits. As a sketch, delete the tests and provers, count App, and treat these two calls as levels of Hid in steps (2) and (3) of the proof of Theorem 16. The cost is $N(6\sqrt{n\eta}+n\eta)+4T_q\sqrt{N\eta}$.

### Recorded calls

Theorem 14 still charges $T$ classical calls a term of order $T^3\eta$, where the birthday bound is $T^2\eta$. At $2^{46}$ proofs this term leads. The remedy is to take whatever the calls have located out of the compressed oracle, and treat it as classical. The oracle must then read its own log of calls. In the sketches below we give each move with its cost, and only indicate which errors are orthogonal.

Take the setting of Theorem 14, with each called point counting 1, so that $n=n_t+T$. Put $\bar{n}=n_t+1$ and $`n_{\times}=\sqrt{\iota aT'n'}`$. A cell is *recorded* once it meets $R(Q)$. Before each call, we call in full the cells that it will record, at most $T$ in all. The *recorded picture* uses the second locator: its offsets are $\psi^Q$, or $`\phi(\mathrm{eq}_w)`$ on recorded cells, and it conjugates the unrecorded cells that avoid $B_Q(c)$. In it a call has three parts.

- (i) For each newly recorded cell $X$, apply $\Sigma_X$ if $X$ was conjugated, and copy $X$ to the history.
- (ii) Apply phases, and $\Sigma_X$ on the cells that leave $B_Q$. There are at most $\iota a|J\setminus C|$ of them, since $\dim U$ falls by at most one for each point and output.
- (iii) Apply a diagonal operator.

Let $\mathcal{D}'$ be the set of unrecorded cells that are filled or meet $B_Q$. It grows only at queries, so $|\mathcal{D}'|\le n_t$, whether or not the state is real. So the calls no longer count toward the part of the database that is in superposition.

To program a set $\mathcal{X}$ in this picture, abort if it meets $R(Q)$. Otherwise apply $\mathrm{Sw}^Q$, which swaps its offsets $\psi^Q$, taken as $`\phi(q_Q\mathrm{eq}_w)`$ on $B_Q$ for a $q_Q$ fixed by $Q$ and $w$ alone, and record it. This swap commutes with calls on $Q$, and $\mathrm{Sw}^Q=\mathrm{Sw}^{Q'}$ where $\mathcal{X}$ avoids $B_Q$ and $R(Q')$.

**Theorem 20 (extraction with recorded calls).** Let $\mathcal{E}$ read this database. Let reading and collisions skip the tries that $\mathcal{V}$ refuses, and count the other tries in $\ell$. At $N=0$ the error in Theorem 13 is at most

```math
\begin{aligned}\kappa_r={}&\Big(\big(2T_q+\sqrt{tn'}+\sqrt{T}\big)\sqrt{\varepsilon+u'\eta}+4.2(n_t+n_{\times})\sqrt{n\eta}+4\sqrt{\bar{n}Tn\eta}+4.2\bar{u}\sqrt{n\eta_1}\Big)^2\\&+12n\eta\Big(4n_t+2n_{\times}+3\sqrt{\bar{n}T}\Big)^2+2\bar{n}\eta_1.\end{aligned}
```

For $N>0$, add $N(2\sqrt{n\bar{u}\eta}+\sqrt{2\ell n\eta})$ inside the first square, $N\sqrt{\ell}$ inside the second, then $\sqrt{Nn_t\eta}+Nn\eta$ to $\sqrt{\kappa_r}$, and last $Nn\eta$ to $\kappa_r$. For collisions in App, replace $12n$ by $16n+4\bar{l}+8$.

With many calls and a few cube queries, the term of order $T^3\eta$ has become one of order $\bar{n}T^2\eta$.

*Proof sketch.* Errors made at different steps are carried to the end by contractions. We split them into *groups* of orthogonal vectors. If there are $g$ groups and all the squared norms sum to $\gamma^2$, the errors cost $\gamma\sqrt{g}$.

*Bad challenges.* Let $\xi$ range over all cells, and add the $u'$ digests of (H2) to $W$. Track $`\bigoplus WP_{\tau}\chi_{\xi}`$ as in Theorem 14. Now $F^Q$ is the picture's own $F$, so the last correction is free, and the queries and other corrections cost what they did. It remains to move $`P_{\tau}`$ past calls. It is a product over cells $X$ of projectors $\beta$, on one value if $X$ is in $\tau$, and otherwise on all but the sought digest. After part (i) of a call, $\beta$ reads the history and commutes with $W$. So the error is the last term of $\beta\Sigma=\beta\Sigma\beta+\beta\Sigma(1-\beta)$.

- For $X$ in $\tau$, the squares sum to $2n\eta$ per recorded cell. The other cells of $\tau$ are present, and the number $j\le n_t$ of unrecorded ones falls at each such call. So for fixed $(\xi,\tau,j)$ no history extends another. This gives $\bar{n}$ groups, and the cost $\sqrt{2\bar{n}Tn\eta}$.
- For other $X$, the square is $2\eta$ times the weight on $X\in\mathcal{D}'$. The sum over $\xi$ of the mean of $|\mathcal{D}'|$ on $`\chi_{\xi}`$ falls by that weight. It rises by at most $nn_t+n_t^2$ at queries and $Tn_t$ through new $\xi$. With $T$ groups the cost is $\sqrt{6Tnn_t\eta}$, and $`\sqrt{2}+\sqrt{6}<4`$.
- The same count with $B_Q$ bounds part (ii) by $`2.1n_{\times}\sqrt{3n\eta}`$.

*Collisions and cycles.* We pass to a nearby run in which these cannot arise. Let $\Upsilon$ be the values of a cell that we want to avoid, a union of one set of density $\eta'$ for each entry. To *pinch* the cell's swap is to replace it by $\Upsilon+(1-\Upsilon)\Sigma(1-\Upsilon)$, under which no value enters or leaves $\Upsilon$. The error is $\Upsilon(\Sigma-1)+(1-\Upsilon)\Sigma\Upsilon$, taken on the old run and carried by pinched steps. Each of its two terms has norm at most $\sqrt{2n\eta'}$. In this unit, queries cost $4n_t$ and part (ii) costs $`2n_{\times}`$.

Part (i) costs $\sqrt{\bar{n}T}$ three times. The second term needs $X\in\mathcal{D}'$, which has total weight $n_t$, and in the first term the sets that come from $\mathcal{D}'$ have density $\bar{n}\eta'$. Each of these takes $T$ groups. That leaves a value in a set that comes from the history, which is a visible *hit*. A pinched call can hit only with a cell of $\mathcal{D}'$, so the number of later hits gives $\bar{n}$ groups.

First pinch equal digests and filled slots, with $\eta'=2\eta$ (for App, also the second slot, 0 and the roots). Then $\tau_X$ is frozen while $X$ is present, so we can copy it to the history when $X$ is recorded. Next pinch the edges, with $\eta'=\eta$, using that no slot names round $\ell$. No collision or cycle now arises, and $2(\sqrt{2}+1)^2\le 12$ gives the constant.

Finally, the top constraints lie in $Q$, and only the cells of $\mathcal{D}'$ can read $\bot$. For $N>0$ we argue as in step (5) of the proof of Theorem 13. Programmed cells are recorded. One of the $\ell$ drawn digests is sought with probability $\ell\eta$, or pinched with probability $3\ell n\eta$, and the projections add as in the next proof. The last term is the probability of an abort, since each of the at most $n$ points of $R(Q)$ lies in a given $\mathcal{X}$ with probability at most $\eta$. ∎

Recording helps zero knowledge too. Trying to program a recorded cell is a classical event, which costs its probability and not the square root of that. And the remaining errors of $N$ proofs nearly add in squares. Together these turn $`N\sqrt{n\eta^{*}}`$ into $`\sqrt{Nn_t\eta^{*}}`$. The calls also drop out of $T_q$, as they did in Theorem 14.

**Theorem 21 (zero knowledge with recorded calls).** Let $T_q$ sum over queries only. With this programming, and without the extra calls to recorded cells, the advantage in Theorem 16 is at most

```math
N\zeta+\Big(4T_q+(4\lambda+4)\sqrt{n_t}+2\sqrt{T'n'}\Big)\sqrt{N\eta^{*}}+(4\lambda^2+8)Nn\eta^{*}.
```

*Proof sketch.* Dropping classical branches lowers all probabilities. So moves of total norm $\gamma$, and dropped branches of final probability $\gamma'$, give an advantage of at most $2\gamma+\gamma'$.

Let $\mathsf{P}$ be the isometry that makes one proof. Get $`\mathsf{P}_0`$ from it by inserting a projector $F_j$ before each *layer* $j$, meaning a round or a tree level. Suppose that $`\Vert(1-F_j)\mathsf{P}_{0,<j}\Vert\le\gamma_j`$, and put $\gamma_0=\sum\gamma_j$. Then also $`\Vert(1-F_j)\mathsf{P}_{<j}\Vert\le\gamma_0`$, so

```math
1-\mathsf{P}^{*}\mathsf{P}_0=\sum_j\mathsf{P}_{<j}^{*}(1-F_j)\mathsf{P}_{0,<j}
```

has norm at most $\gamma_0^2$. A proof takes the difference $\chi-\chi'$ of the two runs to $`\mathsf{P}(\chi-\chi')+(\mathsf{P}-\mathsf{P}_0)\chi'`$, whose cross term is $`\langle\chi-\chi',(1-\mathsf{P}^{*}\mathsf{P}_0)\chi'\rangle`$. So its norm $\gamma$ grows to at most $\sqrt{\gamma^2+\gamma_0^2+2\gamma_0^2\gamma}$, and after $N$ proofs it is below $\sqrt{N}\gamma_0+N\gamma_0^2$.

Take $F_j=[\text{layer }j\text{ avoids }\mathcal{D}']$, with $`\gamma_j=\sqrt{n_t\eta^{*}}`$. Once a layer has met $R$ of the other points, put $F_j=1$ and drop that branch. Now follow the five steps of Theorem 16.

1. In both runs put $F_r$ just after $O_r$. On its range, a call on $\xi_r$ is a swap that passes all later calls of the proof, since $B_Q$ only shrinks at calls. So the honest run and the run with calls before swaps share one $`\mathsf{P}_0`$, and we pay for $\ell$ layers twice.
2. Pass once to programming Hid by $`\mathrm{Sw}\,F`$.
3. This passes a query at $`2\sqrt{kN\eta^{*}}`$. It passes the calls, at which cells leave $B_Q$, at $`\sqrt{T'n'N\eta^{*}}`$ in all.
4. The view is simulated as before.
5. Unused calls on $J$ commute with $\mathrm{Sw}^{Q\cup J}$, which shares a $`\mathsf{P}_0`$ with $\mathrm{Sw}^Q$ if $F$ is put before those calls, so we pay for one layer twice.

Each of these five comparisons with a $`\mathsf{P}_0`$ has its own $\gamma_0$, so their squares sum to at most $`(2\lambda^2+2)n\eta^{*}`$. We drop branches twice for the rounds, once where Hid meets $R$, and once for $1-F$ at the end, for $`4Nn\eta^{*}`$ in all. ∎

**Corollary 22 (bare game with recorded calls).** Put $`\kappa''=2\sqrt{(n+N_{\mathcal{V}})\eta}\,\big(6n_t+3n_{\times}+5\sqrt{\bar{n}T}+2\sqrt{N\lambda}\big)`$. The gap in Corollary 17 is at most the bound of Theorem 21 plus

```math
\big(4T_q+2\sqrt{T'n'}+12\sqrt{n_t}\big)\sqrt{N\eta}+16Nn\eta+\kappa''+\big(\kappa''+\sqrt{\kappa_r}\big)^2.
```

Here $T_q$ again sums over queries only, $\kappa_r$ has its additions for $N>0$, and in the last two terms the counts omit the provers' calls.

*Proof sketch.* Simulate the nodes, and reuse the steps of the last proof. Delete the unused calls as in step 5, history by history: each history is a projector on its points, and their sum is an isometry. Delay the round cells as steps 2 and 3 delay Hid, and turn them back. Then delay the calls of $\mathcal{S}$ as in step 5. Each of these three moves pays for one layer twice, which with four dropped branches gives the terms in $12\sqrt{n_t}$ and $16Nn\eta$. Project each programming on the event that it avoids $\mathcal{D}'$, draws no sought digest, and programs no cell at which there was a miss. This has $`\gamma_0^2=(\ell+1)(n+N_{\mathcal{V}})\eta`$.

Now pinch the filled slots, and the sets that the runs for earlier claims test. A hit is here a recorded cell that fills a slot of an earlier one, or is read in the extractor's final record $\varpi$ for an earlier claim. Each $\varpi$ is then frozen from its claim on. So the pinched run is the same with and without the measurements, and both true runs are within $\kappa''/2$ of it. The constraints of accepted claims lie in $Q$, and stay true. ∎

One loss remains. To answer even a classical call off the cube, $\mathcal{B}$ reads App in superposition. An argument in $`\mathsf{G}_0`$ that some point stays hidden would seem to have to count all these reads as steps of Grover's search. By the next lemma it need count only the queries of $\mathcal{A}$ in that way.

**Lemma 23 (hidden points of App).** Run $\mathcal{B}$ twice in the recorded picture. At step $j$ let it read App, without storing any of it, from a function $H_j^0$ in run 0 and $H_j^1$ in run 1. Suppose that these agree outside a shrinking set $`\mathcal{X}_j`$, which holds each point with probability at most $\eta'$ given run 0. Count App in the weights, and let $Q$ include the tests of DAGs but not the challenger's own calls. Then $R(Q)$ meets $`\mathcal{X}_j`$ with probability at most $T\eta'$ in run 0. Until it does, the two states differ in root mean square by at most $\big(2T_q+\sqrt{tn'}+\sqrt{n'}\big)\sqrt{\eta'}$.

*Proof sketch.* For a fixed $H$, the recorded picture differs from the first one only by a phase in $c$. A step reads $H$ only on $B^{+}$ and $R(Q)$. Compare run 1 with $`F_j=[\mathcal{X}_j\text{ avoids }B_Q]`$ applied to run 0. A query adds an error of $2\sqrt{k\eta'}$. Between queries $F_j$ only grows. The error carried so far lies in the range of $`F_{j-1}`$ and the new one comes from $`F_j-F_{j-1}`$, so their squares add. The mean of $`|\mathcal{X}_j\cap B_Q|`$ pays for these squares, $n'\eta'$ over the $t$ runs of calls, and for $1-F_j$ at the end. ∎

To use the lemma we must also bound the points that the tests of DAGs add to $Q$. Let $H^0$ be uniform away from the challenger's calls, and let $n\ge 5$ count those calls too. As a sketch, pinching $n+1$ tests gives that at most $n$ distinct points pass their tests, except with probability $3n^2\eta$.

### Seeded randomness

In practice a prover expands a short seed with the hash. The points that hold the seed are as hard to guess as the seed itself, so we can program them as we did Hid.

**Lemma 24 (seeded randomness).** In the setting of Section 5, let the provers take their randomness from $H$ at App points of a type that no gate or slot uses. Let each of these points hold, at a fixed place, one of $N'$ uniform $s'$-bit seeds that nothing else ever reads, and put $\eta'=N'2^{-s'}$. With the true oracle, replacing these calls by private random functions changes the attacker's view by a distance of at most $(2T_q+\sqrt{n})\sqrt{\eta'}+N'\eta'$. The counts are those of Theorem 16, with App included.

*Proof.* Draw the seeds first. They are distinct except with probability $N'\eta'$. Let $\mathcal{X}$ be the set of points that hold one. Take the world where the provers read spare registers in place of $\mathcal{X}$, and still copy these points to the history. Nothing reads the copies, so the rest of the state does not depend on the seeds. Apply $`\mathrm{Sw}\,[\mathcal{X}\text{ avoids }B(c)]`$ to that state, and compare the result with the true state. The two agree at the start, and no error arises at the provers' calls on $\mathcal{X}$ or at cube calls of other types. Any other step costs $2\sqrt{k\eta'}$, as for $\mathrm{Pl}$ in step (5) of the proof of Theorem 13. Removing the projector at the end costs $\sqrt{n\eta'}$. ∎

### Running time

A label has exponentially many coordinates, but it is a combination of only a few evaluations. We cannot simply store their list, because two lists with the same $c$ must give the same state. Instead we store $c$ as a canonical branching program.

Fix a basis of the polynomials in one variable, and call its members *letters*. A string with one letter for each variable names their product, and one more letter chooses among the $a$ outputs, so a label is a function on strings. A *program* computes such a function as a product of matrices, one chosen by each letter, and its *width* is their size. An evaluation is a product over the letters, so it has width 1. We need two tools.

- (T1) *Relations among programs.* Letter by letter, keep a set of prefixes whose joint state vectors form a basis, as in the identity test of [Raz and Shpilka](https://doi.org/10.1007/s00037-005-0188-8) for noncommutative branching programs. [Ben-Sasson et al.](https://eprint.iacr.org/2016/988) use that test to detect constraints among the values of a low-degree polynomial. This ends in a few strings, on whose values every linear relation among the programs can be read.
- (T2) *A basis of a matrix.* Let a matrix be given by a program on pairs of a row letter and a column letter. For a column prefix $p$, let $r_p$ be its vector over the rows and the column suffixes, which is again a program. If $r_p$ depends linearly on the vectors of lexicographically earlier prefixes, the same holds for every extension of $p$. So if the $r_p$ have rank at most $\varrho$ at each length, we keep at most $\varrho$ prefixes, test their one-letter extensions by (T1), and end with the first basis of the columns. The same goes for rows.

**Lemma 25 (running time, individual model).** Let $d\ge 4$, with no repeated variables. Given Fourier gates over $\mathbb{K}$, the emulator, $\mathcal{E}$ and $\mathcal{S}$ of results 11 to 17 run in time polynomial in $n,m,d,a,\log_2|\mathbb{K}|$ and the number of points asked in App, if $\mathcal{I}$, $\mathcal{V}$, Ext, $J(\cdot)$ and $`\mathcal{S}_0`$ do.

*Proof.* Take the letters $1-z$, $z$ and $z^iz(1-z)$ for $0\le i\le d-2$. Strings in the first two letters name the $`\mathrm{eq}_w`$, and the others name a basis of $V_0$. So $c$ is $\phi$ with the former set to 0. This is a program of width $2n$, whose state is a point and a flag for having seen a letter beyond the first two. The minimal program built on the first independent prefixes depends on $c$ alone, and we store it as the register. Updating it is reversible, since adding $-e$ undoes adding $e$.

Order $C$ lexicographically. Form the matrix with entries $`c(\mathrm{eq}_w\,q')`$, which has a row for each $w$, and a column for each output and basis element $q'$ of $V_2\cap V_0$. It is a program of width $4n$. Its columns span $U(c)$, so $B(c)$ is the first basis of its rows. The row prefixes have rank at most $n$ at each length, so (T2) finds $B(c)$. Adding the columns $`\mathrm{eq}_w(z)`$ for $z\in J\setminus C$ gives $B(U^{+})$, and hence $B^{+}$. These columns alone give $R'(J)$, with one more test for each row of the basis.

For $w\notin B(c)$, the relation between its row and the basis is a $q\in I(c)$ with at most $n+1$ terms. The phases then come from $`\psi_w-\phi(\mathrm{eq}_w)=c((q-1)\mathrm{eq}_w)`$. Finally, store $\mathcal{D}$ as a sorted list, as [Zhandry](https://eprint.iacr.org/2018/276) does, and read App from a plain compressed oracle as in Corollary 11. ∎

The polynomial is a large one. For $j$ off-cube points in general position, the stored program has width at least $j$ at nearly every variable, so the register holds at least some $mj^2$ field elements. Each step off the cube rebuilds it, which by plain elimination takes some $mj^3$ operations. Every simulation calls one such point. So beside $2^{40}$ proofs, at the prototype's $m$, the attacker $\mathcal{B}$ of Corollary 17, run as described here and in Lemma 26, keeps at least $2^{90}$ field elements in superposition and makes more than $2^{165}$ operations, by [our estimate](../../code/quantum-proofs/quantum-query-pcd/bounds.py). Rewriting the register at each such step already takes more than $2^{128}$.

In the total model, $B(U)$ is defined by a maximum over exponentially many sets. Doubling $\delta$ confines the search to a short list of candidates, where it becomes a problem on matroids. For Theorem 14 the prototype then needs $D\ge 1{,}312+4\cdot 87+23+85=1{,}768$, still below its 2,048.

**Lemma 26 (running time, total model).** Let $`n_0<2^{\delta_0-1}`$, and take Lemma 10 at $\delta=2\delta_0$. Let $n\le n_0$ also bound the number of off-cube points that a label and a step on it use together. Given Fourier gates over $\mathbb{K}$, the emulator, $\mathcal{E}$ and $\mathcal{S}$ of results 11 to 17 run in time polynomial in $n,m,D,a,\log_2|\mathbb{K}|$ and the number of points asked in App, if $\mathcal{I}$, $\mathcal{V}$, Ext, $J(\cdot)$ and $`\mathcal{S}_0`$ do.

*Proof.* Take the letters $b_0=1$, $b_1=z$ and $b_j=z^{j-1}(1-z)$ for $j\ge 2$, so that $b_j$ has degree $j$. Write $`b_{\omega}`$ for the product named by a string $\omega$, and $|\omega|$ for its degree. The $`b_{\omega}`$ with $|\omega|\le D'$ are a basis of the polynomials of degree at most $D'$. For $D'\ge m$, those with some letter $j\ge 2$ vanish on $C$ and are all but $2^m$ of them, so they are a basis of the part in $V_0$.

*The register.* Extend $c$ by 0 to the strings that have $|\omega|>D$ or no letter $j\ge 2$. Cube points add nothing to this function, so it is a program of width $2n(D+1)$, whose state is a point, the degree so far and a flag. Store its minimal form as before.

*The space $U$.* The columns of the matrix $`c(b_{\omega'}b_{\omega})`$ span $U(c)$. It has a row for each $\omega'$ with $|\omega'|\le\delta$, and a column for each output and $`b_{\omega}\in V_2\cap V_0`$. Expanding products of two letters in the basis, and adding two degree counters and a flag, makes it a program. An entry is a sum over the label's points $z$. It depends on a column prefix $p$ only through its degree, its flag and, linearly, the values $b_p(z)$. So $\varrho\le 2n(D+1)$, and (T2) gives a basis. Adding the $e_z$ for $z\in J\setminus C$ gives $U^{+}$. Let $U$ be either space; it lies in the span of at most $n$ evaluations.

*Candidates.* Let $U'$ be spanned by the maps $q\mapsto\upsilon(qq')$ on polynomials of degree at most $\delta_0$, for $\upsilon\in U$ and $\deg q'\le\delta_0$. It lies in the span of evaluations at the same points. We get a basis from (T2), run for each basis vector $\upsilon$ with $\varrho\le n(\delta_0+1)$, and then (T1). The candidates are $`R''=\{w\in C:e_w\in U'\}`$. Setting the later letters to $b_0$ restricts $U'$ to the first $i$ variables, and a candidate's prefix has its evaluation in the restricted space. Any $`n+1<2^{\delta_0+1}`$ prefixes have independent evaluations. So at most $n$ prefixes survive at each length, and (T1) lists $R''$.

Only the candidates matter. Let $G\subseteq C$, let $E$ attain $`\Xi^{*}(U,G)`$, and let $w\in E$. Since $\Xi(U,E)\ge\Xi(U,E\setminus w)$, the dimension falls without $w$, so some $`\upsilon=\sum_{x\in E}\upsilon_xe_x\in U`$ has $\upsilon_w\ne 0$. Since $`|E|\le 2n_0<2^{\delta_0+1}`$, some $q'$ of degree at most $\delta_0$ is 1 at $w$ and 0 on the rest of $E$. Then $`\upsilon(\,\cdot\,q')=\upsilon_we_w`$, so $w\in R''$. Hence $`\Xi^{*}(U,G)=\Xi^{*}(U,G')`$ for $G'=G\cap R''$, where the bound on sizes is vacuous.

*The set $B$.* Let $\mathrm{rk}$ be the rank of the candidates' evaluations modulo $U$. This defines a matroid, which (T1) gives as a matrix. The $e_w$ are independent, so $`\Xi(U,E)=|E|-2\,\mathrm{rk}(E)`$ and

```math
\Xi^{*}(U,G)=|G'|-\min_{E\subseteq G'}\big(|G'\setminus E|+2\,\mathrm{rk}(E)\big).
```

The minimum is the rank of $G'$ in the union of two copies of the matroid, which the matroid partition algorithm of [Edmonds](https://doi.org/10.6028/jres.069B.004) finds in deterministic polynomial time. This lists $B(U)\subseteq R''$, and hence $B(c)$, $B^{+}$ and $K(c)$.

*Offsets.* If $w\notin B(c)$ then $e_w\notin U(c)$, and (T1) gives at most $n+1$ strings on which $e_w$ and a basis of $U(c)$ have full rank. Solve for a combination $q$ of these $`b_{\omega'}`$ that $U(c)$ annihilates and that is 1 at $w$. Then $q\in I(c)$, and $`\psi_w-\phi(\mathrm{eq}_w)=c((q-1)\mathrm{eq}_w)`$. The argument lies in $V_0$ and is a sum of at most $n+2$ products of univariate factors, each of which takes one pass of the program. The phase at $w\in B^{+}$ is $`e(\mathrm{eq}_w)`$ plus the change in this value, which is taken as 0 at tied points.

All of this is a deterministic function of $(c,e,J)$, so it can be computed and uncomputed in superposition. Lemma 1(c) of the classical page lists $R'$, and $\mathcal{D}$ and App are handled as before. The second locator of Theorem 14 occurs only in its proof, and is never computed. ∎
