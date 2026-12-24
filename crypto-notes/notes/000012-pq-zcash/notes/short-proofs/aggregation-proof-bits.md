# An asymptotic lower bound on the bits that an aggregate keeps per proof

Suppose that $K$ people each prove a statement, knowing nothing of the others' statements, and someone else aggregates their proofs. [Recursion](../../07-recursion.md) makes the aggregate as short as one proof, but it computes the hash inside a circuit. How short can an aggregate be if the hash is only a random oracle? Corollary 3 of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) limits merging when the verifier makes fewer than $K$ queries. Here it may read every statement and make many queries for each.

For hard enough statements, the length must grow in proportion to $K$. Let each statement claim a value of a function that takes time $W$, exponential in its input length. Assume that the function needs circuits of exponential size even with *PSPACE gates*, which solve a PSPACE-complete problem in one step. Let the number of proofs, their length, the queries made to aggregate and verify, and the verifier's space and code all stay below a small power of $W$. Then, asymptotically, an aggregate needs $\Omega(\log W)$ bits per proof to be sound against classical provers with unlimited computation and about $W$ times an honest prover's queries (Corollary 1).

## The idea

Start with proofs of work. Each proof is a $k$-bit nonce whose hash, taken with the statement, begins with many zeros, and the aggregate keeps the nonces. A nonce steers the verifier to a *point*, an input of the oracle, that it would not have found for itself. But $k$ bits can steer it to only $2^k$ points, and anyone with that many queries can try them all.

Something similar holds for every scheme. Consider a prover that wants a true statement $x$ accepted, but has few queries left once it sees $x$. It invents oracle answers, proves $x$ on them, and aggregates the result with honest proofs made in advance. Its risk is that the verifier asks a point whose answer was invented. So it first rehearses many times, and asks the real oracle at the points that come up in aggregating and verifying.

After that, a verifier left to itself would hit an invented point with some small probability $\theta$. Steering it there costs about $\log_2(1/\theta)$ bits of the aggregate, and these costs add over the $K$ proofs. So with an aggregate of $B$ bits, the trick works at most positions in the list once $\log_2(1/\theta)$ is well above $B/K$. The rehearsals cost only a polynomial in $1/\theta$.

By soundness, no such prover does well on a false statement. So we can tell true from false by the value of a short game, and a PSPACE gate can compute that value. A short aggregate thus gives small circuits.

The game follows [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) (Theorem 1 and Lemma 5.3), and the computation of its value follows [Arnon, Bhangale, Chiesa and Yogev](https://eprint.iacr.org/2022/790) (Section 3.2). For a single proof, [Chiesa and Yogev](https://eprint.iacr.org/2021/281) bound the length from above, and [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) conditionally from below. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) (Theorem 9) show that a verifier of aggregated Schnorr signatures must query every signature's nonce. From the nonces' entropy they argue informally that an aggregate is unlikely to keep much less than $2\lambda$ bits per signature at $\lambda$ bits of security.

## The model

The oracle $O$ has a finite domain and uniform answers of one length. The true statements form a language $`L \subseteq \{0,1\}^n`$ that does not depend on $O$. Each *slot* $i \le K$ of a list has a *maker*, which gets a true statement $x$ and its witness, if any. With at most $m$ queries, it outputs a *message* $(x, \pi)$ whose proof has at most $p$ bits. The *glue* gets only the $K$ messages, may query $O$, and outputs an aggregate $b$ of $B$ bits. Makers and glue may take any time. The public verifier $V^O(x_1, \dots, x_K, b)$ makes at most $v$ queries, and reads its random bits once.

A *run* is the glue followed by $V$. On every input and oracle, $t \ge v$ bounds the total bits of a run's points and answers, the glue's included. It also bounds the space and code of $V$, including any common string. Every party reads that string, which may be fixed, random, or made from $O$ by a setup with any number of queries.

Every list of true statements, with repeats allowed, is accepted except with probability $\gamma$. We write $\varepsilon(Q)$ for the best success of a classical $Q$-query prover on a list that holds a false statement. The prover may take any time. Lists and advice are fixed before $O$ and the common string, and both errors are averaged over that string.

**The game.** The oracle $\tau_1 \triangleright \tau_2$ answers from the table $\tau_1$ where it can, and otherwise from $\tau_2$, and $G$ is always a fresh uniform oracle. A string $c$ holds a slot $j$, statements for the other slots, a table $\mathrm{tab}$, a flag and any common string. In the game on $(c, x)$, the statement $x$ fills slot $j$. A prover exchanges at most $Q'$ bits with $\mathrm{tab} \triangleright G$ and outputs $b$, and $V$ runs on the same oracle.

The value $\mathrm{val}(c, x)$ is the best probability of acceptance, or 0 if $c$ is flagged. By sampling $G$ lazily, it can be approximated in space $\mathrm{poly}(|c|, Q', B, t)$.

## The bound

Let $d(\rho \Vert \theta)$ be the divergence (relative entropy), in bits, between Bernoulli distributions with means $\rho$ and $\theta$. Let $\mathrm{SIZE}(L)$ be the size of the smallest circuit with PSPACE gates for $L$.

**Theorem 1 (short aggregates give small circuits).** Let $D$ be a distribution on $L$, and let $e, \theta \in (0, 1/8)$. There are a budget $Q'$ and a distribution on strings $c$, with $|c|, Q' \le Z = \mathrm{poly}(n, K, p, t, 1/e, 1/\theta)$, such that:

(a) $`\mathbb{E}_{x \sim D,\, c}\, \mathrm{val}(c, x) \ge 1 - \gamma - \rho - 8e`$ for any $\rho \ge \theta$ with $d(\rho \Vert \theta) \ge B/K$, and in particular for $\rho = (B/K + 1)/\log_2(1/\theta)$.

(b) $`\mathbb{E}_c\, \mathrm{val}(c, x) \le \varepsilon(Z(m+1)) + e`$ for each false $x$.

(c) Take $Z$ at $e = 1/256$ and $\log_2(1/\theta) = \max(4, \tfrac{4}{3} (B/K + 1))$. If $\gamma \le 1/32$ and $\varepsilon(Z(m+1)) \le 1/16$, then $`\mathrm{SIZE}(L) \le \mathrm{poly}(n, K, p, t)\, 2^{O(B/K)}`$.

So for a constant $\alpha > 0$, whenever $\gamma \le 1/32$ and $\varepsilon(Q) \le 1/16$,

```math
\frac{B}{K} \ge \alpha \min\left(\log_2 \mathrm{SIZE}(L),\ \log_2 \frac{Q}{m+1}\right) - O\big(\log(nK(p+1)t)\big).
```

For hard statements we use an assumption from derandomization, as Arnon, Bhangale, Chiesa and Yogev do (their footnote 1).

**Assumption (S).** Some Boolean function $f$ on $n$ bits, computable in time $W = 2^{\Theta(n)}$, needs circuits with PSPACE gates of size $2^{\Omega(n)}$ for all large $n$.

**Corollary 1 (bits per proof).** Assume (S), and let the statements be $f(x) = 1$. There is a constant $e_0 > 0$, depending on $f$, such that the following holds for all large $n$. If $K, p, t \le W^{e_0}$, $\gamma \le 1/32$ and $\varepsilon((m+1)W) \le 1/16$, then $B \ge e_0 K \log_2 W$.

*Proof.* Take $Q = (m+1)W$. The minimum above is $\Omega(\log W)$, and the last term is $O(e_0 \log W + \log n)$. ∎

Since $\log_2 W = \Theta(n)$, such an aggregate is at least a constant fraction as long as the list of statements.

**Corollary 2 (ordinary circuits).** Let $t$ bound only a run's points and answers and a common string made from $O$, and let $T$ bound the time and code of $V$. Under the hypotheses of Theorem 1(c), $L$ has ordinary circuits of size $`2^{O(Q' + B)}\, \mathrm{poly}(n, Z, T)`$, where $Q' = \mathrm{poly}(K, p, t, 1/\theta)$ does not involve $n$.

*Proof.* Parts (a) and (b) use $t$ only to count these bits. Fix $O(n + Q' + B)$ random strings for $V$, and evaluate the whole game tree in place of the PSPACE gate. ∎

This is a non-uniform analogue of Lemma 3.2 of Arnon, Bhangale, Chiesa and Yogev, which goes back to Goldreich and Håstad (Information Processing Letters, 1998). The corollary is vacuous once $Q' \ge n$, for instance if $V$ hashes whole statements. At the constants of part (c), $Q' > 2^{82} (K(p+1)vt)^2\, \theta^{-4}$, so $Q'$ exceeds both $2^{98}$ and $2^{16B/(3K)}$. Hence the corollary can force at most $\tfrac{3}{16} \log_2 n$ bits per proof.

## How far the bound reaches

At the constants of part (c), our $Z$ exceeds $2^{400}$, so nothing follows at a ledger's sizes. It also grows about as $2^{20B/K}$, so for $K \le 20$ it is cheaper to try all $2^B$ aggregates, as in Theorem B.1 of Haitner, Nukrai and Yogev.

The theorem is trivial if the makers' queries fit in $Z$ bits, since the game's prover can then be honest. Part (c) is also trivial if $L$ can be decided with space and code of $O(Z)$ bits, since one PSPACE gate then decides it. This includes statements whose witnesses have at most $Z$ bits and are checked in space $Z$. For the same reason, an $f$ as in (S) needs space $W^{\Omega(1)}$.

The bound is also only logarithmic. If $W$ is polynomial in a security parameter $\lambda$, it is of order $\log \lambda$ bits per proof, far short of $\lambda$. It becomes $\omega(\log \lambda)$ only if one length $B(\lambda, K)$ must serve every polynomial $W$. At the soundness that Corollary 1 asks for, concatenating succinct proofs gives $B = O(K \log^3 W)$, and $B = O(Kn)$ is not excluded.

We sketch why three features of the result are needed.

- **The exponential in $B/K$.** With a proof of work in each slot, and $D$ spread over many more than $|c|$ statements, part (a) needs $Q' \ge 2^{B/K}/O(\log K)$.
- **The cheater's queries.** Suppose that $m = \mathrm{poly}(W)$, and that cheaters get only a small constant fraction of $m$ queries. Then one proof of work, which a maker can afford and a cheater cannot, serves as the whole aggregate.
- **The PSPACE gates.** With unlimited time, the glue can prove a list of true quantified Boolean formulas (TQBF) by itself, using a sumcheck over the list and Shamir's protocol, under Fiat–Shamir. This has $p = 0$ and $B = \mathrm{poly}(n, \lambda) \log K$. So part (c) fails for nondeterministic circuits unless TQBF is in NP/poly. Whether it holds for them when the glue and $V$ have bounded time is open.

The model leaves out makers that send a later message, and soundness that holds only when many statements are false. Corollary 1 also leaves out a glue with enough queries to prove the statements again. Nor does it cover a glue that can read a Merkle tree over the table of a low-degree extension of $f$, from a long public key or from long messages. Section 9 of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) sketches a scheme with such a key.

## Proof of Theorem 1

The costs of steering add when the messages are independent, but messages made apart are still correlated through $O$. We remove the correlation by revealing many sample messages and runs.

The accounting is Lemma 9 of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md). Let $\Phi \ge 0$ be the divergence from uniform of the unrevealed answers of $O$, given all that is revealed. Revealing a message raises $\mathbb{E}\Phi$ by at most $p + 1$. A *tree* is an adaptive sequence of queries, here of any length, chosen from revealed data and fresh randomness. Revealing its answers lowers $\mathbb{E}\Phi$ by their expected divergence from uniform. By Pinsker's inequality, a mean divergence of $2e^2$ is a statistical distance of at most $0.84e$.

A common string is revealed first, and everything below is conditioned on it. Like a message of $t$ bits, it raises $\mathbb{E}\Phi$ by at most $t + 1$. The bounds on the rise in Steps 1 and 5 have room for this, since $J > t$ and $A > r_0$ below.

Distributions conditioned on an impossible history are arbitrary. Rounding counts up, we set

```math
M = \frac{K(p+1)}{e^2}, \quad \delta = \frac{\theta e}{32vM}, \quad M'' = \frac{\ln(8v/(\theta e))}{\delta}, \quad J = \frac{32t}{\delta\theta^2 e^2}, \quad Q' = JM''t + t,
```

```math
\zeta = p + 1 + JM''t + 4Mt, \quad r_0 = \frac{K\zeta}{e^2}, \quad A = \max\left(\frac{2M(Kr_0)^2}{e},\ \frac{K(t + \log_2(8/(\theta e)))}{\delta^2}\right).
```

**Grids.** The samples form $J$ grids $\Delta_1, \dots, \Delta_J$, and $c_s$ is all the data of the first $s$. A grid has a column for each slot, $A$ *base* rows, and $r$ *added* rows, with $r$ uniform in $[r_0]$. An entry of $\Delta_s$ holds a statement $x \sim D$, a message for it, and its table $R^{(s-1)}$ from the rehearsals below. A *line* is a run on a tuple of entries, one from each column. Lines arrive during the time $[0, 1]$ as a Poisson process, at rate $2M/A^{K-1}$ per tuple. So by any time $h \ge 1/2$, the expected number through an entry is between $M$ and $4M$. We write $\mathrm{tab}(\cdot)$ for the points and answers in lines and in entries' tables.

**Rehearsals.** For a statement $x$ in a given slot, let $R^{(0)}$ be empty, and let $F_u$ be the history $(c_u, x, R^{(u)})$. Rehearsal $u$ draws an oracle from the distribution of $O$ given $F_u$. On that oracle it makes a message for $x$, and $M''$ runs of it with fresh messages in the other slots. The runs' points outside $\mathrm{tab}(c_u)$ and $R^{(u)}$ are *new*, and asking $O$ at them extends $R^{(u)}$ to $R^{(u+1)}$. So the rehearsals form a tree, and no point is new twice.

**The real run.** Draw $s$ uniformly from $[J]$ and $h$ from $[1/2, 1]$, and stop $\Delta_s$ at time $h$. The *real run* is one more run on a uniform tuple, and $P$ is the set of points that $V$ asks in it. By symmetry, we may take the tuple to be the last added row. Except with probability $2M(Kr_0)^2/A \le e$, no line holds two added entries.

An added entry and its lines into the base rows form a *unit*. Let $U_1, \dots, U_K$ be the last row's units, with statements $x_i$ and tables $R_i$. Let $C$ hold $s$, $r$, $h$, $`c_{s-1}`$, the other entries, and the lines that avoid the last row and have at most one added entry. The *private points* of $U_i$ are those of its lines outside $\mathrm{tab}(C)$ and $R_i$. These are the points whose answers the game's prover will invent.

### Step 1: the real run's unrevealed answers are nearly uniform

The messages and the common string raise $\mathbb{E}\Phi$ by at most $2JKA(p+1)$ in all. Lines arrive at a total rate of at least $2MA$. By Campbell's formula, $\mathbb{E}\Phi$ falls at their rate times the divergence of a run on a uniform tuple. Averaging over $s$ and $h$, the real run has mean divergence at most $2K(p+1)/M \le 2e^2$. So it is within $0.84e$ of a run on the revealed tables and $G$.

### Step 2: the units are nearly independent

This is a de Finetti argument. Let $X$ hold $s$, $h$, $`c_{s-1}`$, and the base rows with the lines among them, and let $U^{(k)}$ be the units of added row $k$. Given $O$ and $X$, the units are independent and the rows identically distributed, whatever $r$ is. So with an extra unit $\tilde U_i$ in column $i$,

```math
\sum_i I(U_i; U_{<i} \mid C) \le \sum_i \mathbb{E}_r\, I(\tilde U_i; U^{(r)} \mid X, U^{(<r)}) \le \frac{K\zeta}{r_0} \le e^2.
```

Here the sum over $r$ telescopes, and a unit has on average at most $\zeta$ bits that depend on $O$. With Step 1, this puts us within $3e$ of an *ideal experiment*. There the $U_i$ are independent given $C$, and the real run uses $\mathrm{tab}(C) \triangleright U_1 \triangleright \dots \triangleright U_K \triangleright G$.

### Step 3: steering costs bits

For a set $P'$, let $\chi_j(P')$ be the probability that it meets the private points of a fresh unit, drawn given $(C, x_j, R_j)$. Let $E_j$ be the event that $V$ hits a private point of $U_j$ while the set of its points so far, including that one, has $\chi_j \le \theta$.

Work in the ideal experiment, given $C$ and every $(x_i, R_i)$. A *transcript* starts with $b$ and the randomness of $V$. For each point asked outside $\mathrm{tab}(C)$, it has one bit per unopened unit, saying whether the point is private to that unit. It then opens in full each unit that was hit, and gives the answer. Let $\nu$ be its distribution, and $\nu_0$ its distribution with a uniform, independent $b$. Then $\nu \le 2^B \nu_0$, so the divergence is at most $B$. By the chain rule $\sum_j \kappa_j \le B$, where $\kappa_j$ is the part due to unit $j$'s bits.

Now draw unit $j$'s bits by the rule of $\nu_0$ and all else by the rule of $\nu$, and stop when $j$ is hit. Up to that stop, the divergence of $\nu$ from this hybrid is $\kappa_j$. Under $\nu_0$, an unopened unit has its prior distribution, conditioned on the misses. So in the hybrid, the path on which every point misses is independent of a fresh $U_j$, and $E_j$ has probability at most $\theta$. Hence $\nu(E_j) \le \theta$ or $d(\nu(E_j) \Vert \theta) \le \kappa_j$. By convexity, the mean of $\nu(E_j)$ over $j$ is at most $\rho$.

### Step 4: the rehearsals leave little to hit by chance

We show that $`\mathbb{E}\, \chi_j(P) \le \theta e`$ in the real experiment. Draw an oracle and a unit on it, given $(C, x_j, R_j)$ and apart from the real run. Call a point *heavy* for an oracle and a message if a run of that message, with fresh messages in the other slots, asks it with probability at least $\delta$. Other points are *light*. The heavy points have total length at most $t/\delta$.

Given the drawn oracle and message, the base messages are independent samples. Apply McDiarmid's inequality, with a union bound over $2^{t+1}$ points. Except with probability $\theta e/4$, a line to a uniform base tuple asks each light point with probability at most $2\delta$. The unit's tuples are independent of $P$, so $P$ meets its light private points with probability at most $8vM\delta + \theta e/4 = \theta e/2$.

For the heavy points, build all $J$ grids, make the real run and its messages apart from them, and do all $J$ rehearsals for $x_j$. None of this depends on $s$, and $C$ is a function of $c_s$ and fresh randomness. The heavy set $`\mathrm{Hv}_j`$ of the real message satisfies

```math
\sum_s I(\mathrm{Hv}_j; \Delta_s \mid F_{s-1}) \le H(\mathrm{Hv}_j) \le 2t/\delta + 1.
```

So for uniform $s$, the drawn heavy set is within $\theta e/4$ of the heavy set of rehearsal $s - 1$, jointly with $P$. That rehearsal's runs miss one of its heavy points in $P$ with probability at most $v(1 - \delta)^{M''} \le \theta e/8$. A point that they do ask can be private only if it is new, and $P$ holds a new point with probability at most $v/J \le \theta e/8$. These terms add another $\theta e/2$.

By Markov's inequality, $\chi_j(P) \le \theta$ except with probability $e$. We add $\rho + 3e$ for $E_j$, and $e$ for lines with two added entries. So for uniform $j$, with probability at least $1 - \rho - 5e$, the verifier asks no point outside $\mathrm{tab}(C)$ and $R_j$ that lies on a line through the real run's entry $j$.

### Step 5: the string

Draw $j$ uniformly. Reveal $s$, $r$, $`c_{s-1}`$, and $\Delta_s$ up to time 1, except for the real run's entry $j$ and the lines through it. The time $h$ and the order of each column stay hidden. This reveals at most $S_0 = 2JKA$ messages. Then go through $S_0$ stages, each with two parts:

1. *Learn.* While some tree of $Q' + t$ bits has answers with divergence above $2e^2$, reveal them.
2. Put a fresh entry in the missing one's position, and reveal it with its lines up to time 1.

Stop after the learning of a uniform stage, and draw a uniform tuple $\sigma$ of entries for the other slots. The string $c$ holds $j$, the statements of $\sigma$, the common string, and the table of all revealed answers, which includes $\mathrm{tab}(C)$.

In all, $\mathbb{E}\Phi$ rises by at most $2S_0(p+1)$, so on average we learn at most $S_0(p+1)/e^2$ trees. We cap trees and lines at $O(1/e)$ times their expected numbers, and flag $c$ if a cap is passed, which has probability at most $e$. Likewise, an average stage lowers $\mathbb{E}\Phi$ by at most $2(p+1)$, and its lines arrive at rate at least $2M$. As in Step 1, a run of its entry with $\sigma$ at time $h$ has mean divergence at most $2(p+1)/M \le 2e^2$.

The learned trees set the size of $Z$. For $K, p, t \le y$, and up to logarithmic factors, $Q'$ is of order $y^8 \theta^{-4} e^{-8}$ and $S_0$ of order $y^{27} \theta^{-11} e^{-28}$. So apart from the $Kn$ bits of statements, $Z$ is of order $S_0(p+1)Q'/e^3$, or $y^{36} \theta^{-15} e^{-39}$.

### The three claims

(a) The prover takes the whole record behind $c$ as advice. It does the rehearsals for $x$ on the game's oracle, and gets a table $R$. Since learning has stopped, this is within $0.84e$ of doing them on $O$. It draws $h$, and invents a message for $x$ and its lines before time $h$, from their distribution given the record, $x$ and $R$. Let $\tau$ be the table of invented answers. The prover runs the glue on its message and $\sigma$, with the oracle $\mathrm{tab} \triangleright R \triangleright \tau \triangleright G$.

If $V$ used that oracle too, the run would be within another $0.84e$ of the real run. As long as $V$ asks no point of $\tau$, that oracle and the game's give it the same answers. With Step 4 and the flag, the prover fails with probability at most $\gamma + \rho + 7.7e$.

(b) A cheater performs Step 5 on $O$ and plays the best strategy for $(c, x)$, with at most $Z(m+1)$ queries in all. Its list is independent of $O$ and the common string. The strategy and $V$ form one tree of $Q' + t$ bits, and learning has stopped, so using $O$ in place of $G$ changes its success by at most $0.84e$.

(c) With $\rho = 3/4$, the mean value is at least $3/16$ on $D$, and at most $17/256$ on each false statement. As in Theorem F(c) of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md), let $D$ be uniform on the true statements not yet accepted. A threshold on the mean value over $O(n)$ fixed strings $c$ accepts a constant fraction of them, and no false statement. So $O(n)$ rounds cover $L$, with PSPACE gates computing the values. The factor $\theta^{-15}$ in $Z$ is $O(2^{20B/K})$, and the gates add a polynomial overhead. The bound on $B/K$ follows, because either $Z(m+1) > Q$ or this circuit exists. ∎
