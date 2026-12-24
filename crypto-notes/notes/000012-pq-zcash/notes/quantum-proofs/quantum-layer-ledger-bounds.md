# Quantum bounds from one proof layer to the ledger

A shielded ledger hides its amounts, so *supply integrity*, the claim that no value is created, rests on proofs. To establish it, we extract a witness from every accepted proof and check that the witnesses balance. How much of that argument survives a quantum attacker, at real parameters and over a ledger's whole life? We work this out for the [registry design](../systems/registry-specification.md), a hash-based ledger in the spirit of [Tachyon](../../01-tachyon.md), whose proofs are merged recursively over a fixed table of circuits.

The main tool is a bound that prices quantum and classical hash queries separately. With hashes modeled as random oracles, it gives theorems at both ends of the argument: for one layer of proof, and for the ledger's rules. The passage between them, through the recursion, needs assumptions.

## Two prices for a query

A cheating prover needs a lucky challenge. Suppose that in each round of the proof at most a fraction $\varepsilon$ of the challenges are lucky; we call $\varepsilon$ the *round error*. With classical queries probabilities add, so $C$ tries succeed with probability at most $C\varepsilon$. With quantum queries amplitudes add, as in Grover's algorithm, and the bound for $T$ queries is about $2T^2\varepsilon$.

The simplest analysis counts every query as quantum, whoever makes it. But a ledger is a busy place. Suppose that wallets make $2^{40}$ proofs over its life. The honest parties and the extractor then take up to $2^{75}$ classical steps (Section F), and we allow each step a query. Take $\varepsilon=2^{-132}$, as the design does. Counted as quantum, these queries contribute $2\cdot 2^{150}\cdot 2^{-132}=2^{19}$, and the bound is vacuous before the attacker has begun. Counted as classical, they contribute $2^{-57}$.

To charge each kind its own price, we start from [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, the quantum version of lazy sampling. It keeps, in superposition, a database of the values that have been looked at, with one *cell* for each input. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) show how to mix classical queries into it. Once an input has been queried classically, its value is on record and can never be forgotten, so its cell leaves the superposition.

We then follow each challenge's cell separately, and bound the expected number of cells that hold a lucky value. Amplitudes can pile up within one cell, but across cells only their squares add. A cell goes on record just once, so $C$ classical queries together add an amplitude of only $\sqrt{C\varepsilon}$ to their own cells. In the same way, a *batch* of $k$ quantum queries made side by side adds only about $\sqrt{2k\varepsilon}$ to the cells that it queries. An attacker with $T$ queries and time for $D$ batches, its *depth*, gains at most about $D\sqrt{2(T/D)\varepsilon}=\sqrt{2DT\varepsilon}$ in this way.

## What the bounds give

**One layer.** Take a proof built from Merkle trees and Fiat–Shamir, in which every hash is tagged with its position in the proof, for a relation that does not call the oracle. Let its digests have $n$ bits, and put $p=2^{-n}$. An extractor measures the database once, and reads from it witnesses for any number of accepted proofs. By Theorem 2 it fails with probability at most about

```math
\Big(\sqrt{2DT\varepsilon}+\sqrt{C\varepsilon}+\text{terms in }p\Big)^2+\mathrm{col}.
```

The terms in $p$ pay for a query that hits a digest which the prover has already used, and so changes a message after its challenge. Queries of either kind can do that, so these terms grow with both $T$ and $C$, and they can exceed the other two. The term $\mathrm{col}$ pays for collisions, and without classical queries it is about $`\min(\frac{8}{9}T^3,6DT^2)\,p`$ (Lemma 4).

**The fold.** A *merge proof*, which verifies other proofs, does not evaluate their circuits' matrices. It takes the values on trust, and *folds* these claims into a single one by a sumcheck, for a validator to check at the end. The same tools bound the probability that a fold hides a false claim, for the layout of hash calls that Section D fixes (Lemma 12).

**The ledger.** Now suppose that we are *given witnesses*: each transaction comes with witnesses in place of its proofs. Then creating value or spending a note (a shielded coin) twice takes a hash collision, or a preimage of one of two fixed digests (Theorem 5). An attacker might instead try to *burn* someone's note, making it unspendable for good. That takes the same events, or theft, which is a spend that the owner did not approve. The bound on *blocking* a note for a while is a little weaker, because a note has up to 182 lookup keys for each era of the ledger (Section E.1), and a collision on any of them may block it. All this holds even against a miner who has the viewing keys, under hypotheses on how validators file old spends. These are the *listing facts* of Section E, which the design's rule meets when validators build the lookup trees themselves and the ledger's constants and eras stay fixed, on chains of up to about 3,100 years.

The table gives $\log_2T$ at which each bound reaches 1, for ideal oracles and the classical loads of Section F. The columns are the design's parameters for our [profiles P1 and P2](../../conventions.md#security-bounds), which aim at about $2^{64}$ and $2^{128}$ quantum queries.

| Bound | P1 as specified: $\varepsilon=2^{-132}$, 256-bit digests, any depth | The same at depth $2^{62}$ | P2 as specified: $\varepsilon=2^{-264}$, wide digests, any depth |
| --- | --- | --- | --- |
| One layer | 65.5 | 69.0 | 130.5 |
| The fold | 85.3 | 93.7 | 128.0 |
| Supply integrity, given witnesses | 85.3 | 95.7 | 128.0 |
| Burning, given witnesses, apart from theft | 85.3 | 95.7 | 128.0 |
| Blocking, given witnesses, apart from theft | 82.8 | 91.9 | 125.5 |

The round error $\varepsilon$ bears only on the first row. The fold draws its own challenges from a field of 192 bits (320 in the last column), which is large enough that the digests set its figures. The wide digests have 392 bits in proofs and 384 in the ledger. The last column is for an ideal compression function whose key and chaining value are as wide.

The last three rows leave out the fold. With it, supply integrity at any depth reads 85.0 and 127.7. Theft depends on the signing device. For notes whose keys all stay on uncorrupted devices of the design at P1, with the signature checked inside the wallet proof, a few added rules on keys and encodings, $2^{30}$ keys, $2^{64}$ requests and the devices' other hashes taken as random oracles, and leaving out hardware faults and timing, our bound on theft reaches 1 at $T=2^{62.9}$ (Section F).

**The passage between.** A merge proof's circuit computes the hash that makes the challenges, and so leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). The design has the wallets' proofs at level 0 and merge proofs at levels 1 to 14. All levels use one compression function, but each proof tags its hash calls with its level, and a circuit verifies only proofs of lower levels. So we idealize one level's calls at a time, extract once, and descend. If the circuits are correct, an attack that treats its top level's calls as an oracle becomes an attack one level down, at the cost of one layer's error (Lemma 11).

To chain these steps, we assume that any attack can be made to treat those calls as an oracle, with a small loss. This is the random-oracle heuristic. Given the bound on the ledger, it is equivalent to the conclusion up to the error terms, so the descent is evidence rather than a reduction. We apply the heuristic once more, to the ledger's compression function, and we let the extractor run a compressed oracle at unit cost per query.

If all these assumptions hold with no loss, the bound on supply integrity through the 15 levels reaches 1 at $T=2^{63.5}$ for P1 as specified and at $2^{127.6}$ for P2 as specified (Corollary 6 and Section F). Both fall about half a bit short of the profile's aim. Halving the round error makes that up at P1, and two more bits in the ledger's digests at P2. For burning and blocking, with theft included, P1 as specified gives $2^{62.7}$, and there the signature's 128-bit values set the limit.

## Related work

The closest work is that of Hamoudi, Liu and Sinha. We follow their model and their way of accounting for classical queries, and our collision bound has the same shape as theirs. Their bound on depth, however, limits each quantum subroutine, and an attack may run any number of these in sequence. Our $D$ counts all the batches of the attack. [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend their framework to classical queries whose inputs are partly random. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) develop the compressed oracle for parallel queries. For sequential queries, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove hash-based succinct arguments secure in the quantum random-oracle model, and our Lemma 3 is a form of their lifting lemma. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) give tight extraction for commit-and-open protocols, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) treat succinct reductions. The extractor of the latter, like that of our Lemma 8, needs no rewinding and lets the prover choose its statements adaptively.

Within these notes, this page combines the constants of [the bounds for one layer and the fold](one-layer-fold-quantum.md), which has forms of our Lemmas 1, 3 and 6 and Theorems 1 to 3, with the classical queries of [the quantum tower theorem](tower-quantum-theorem.md), which has forms of our Lemmas 4, 5, 10 and 11 and Theorem 4. [Note 000001](../../../000001-threshold-ml-dsa/proofs/aggregate-quantum-extraction.md) has a bound like Theorem 2 for the proofs that aggregate its signatures, with the same leading terms $2DT\varepsilon$ and $C\varepsilon$ and a proof in Lean. Its Theorem 7 does without positions in the tags, at the price of larger digest terms.

## A. The model

All sets are finite, and logarithms are to base 2. We identify a predicate on basis states with its diagonal projector, so a union of predicates is at most the sum of their projectors. For a vector $a$, we write $`a^{*}`$ for its bra. The *density* of a set of values is the fraction of all values that lie in it.

### Runs

Each input $x$ of the oracle has a range $`Y_x=\{0,1\}^{w_x}`$, and the values $H(x)$ are uniform and independent. Several oracles count as one oracle on the disjoint union of their inputs.

A *run* contains all the parties, honest or not. It has a quantum work register and a *history* $\Lambda$, which holds everything that has become classical. The history is a list that is only appended to, and every later operation is block diagonal in what has already been written. To measure something is to copy it to $\Lambda$. Control is classical: the type and width of each step are functions of $\Lambda$. There are three types of step.

- A *free step* is an isometry that does not touch the oracle.
- A *batch* of width $k\ge 1$ makes $k$ quantum queries at once. It maps $\vert x_i,\eta_i\rangle$ to $\vert x_i,\eta_i\oplus H(x_i)\rangle$ for $i\le k$.
- A *recorded query* is classical. It reads $x$ from $\Lambda$ and appends $H(x)$, and from then on $x$ is *recorded*.

A $(T,D,C)$ run has, on every history, total width at most $T$, at most $D$ batches and at most $C$ recorded queries. We read $D$ as $\min(D,T)$, put $\bar{T}=T+C$, and write $k_r$ for the width of batch $r$. Recorded queries do not count toward the depth, and $D=T$ means that there is no limit on depth at all. A run stopped at any time is a run with the same budget.

Three conventions let us reshape a run before we analyze it.

- **(M1) Left-out inputs.** The values on a set of inputs fixed before the run may be sampled first and treated as constants. Queries to them are then not counted in $C$. Likewise, fixed output bits of each input may be sampled first. The value is then the remaining bits, and a query stays one query.
- **(M2) Merged inputs.** Several inputs may be merged into one, whose value is the list of their values. A quantum query to one member is one query to the merged input, with the other response registers in uniform superposition. A recorded query to one member may append the whole value to a part of $\Lambda$ that no party reads. This copy is controlled on $H$, so it commutes with all steps, and it leaves unchanged the distribution of the rest of $\Lambda$, the work register and the other cells.
- **(M3) The clock.** Since control is classical, we may insert idle steps until batch $r$ happens at the same time on all histories. We may also apply each batch one input at a time. That gives a $(T,T,C)$ run with the same final state, which we call the *serial form*.

### Compressing the unrecorded cells

Instead of sampling $H$, hold it in superposition. Input $x$ gets a cell $`\mathbb{C}[Y_x\cup\{\perp\}]`$, which starts in the uniform vector $\phi$ on $Y_x$. A cell in the state $\phi$ is one that nobody knows anything about, and we would like it to read as empty. So put

```math
\alpha=\phi-\perp,\qquad S=1-\alpha\alpha^{*}.
```

The reflection $S$ swaps $\phi$ and $\perp$. We conjugate by $S$, controlled on $\Lambda$, every cell that is not recorded. A basis state of all the cells is then a *database* $\Gamma$: a partial function, whose *entries* are the cells that do not hold $\perp$. It starts empty. A recorded cell is exactly $\vert H(x)\rangle$, in product with the rest, so every recorded pair is an entry of $\Gamma$.

To see what a batch does, put its responses in the Fourier basis, so that each is a character of its range. The batch is then block diagonal in $\Lambda$, the inputs and the characters. On one *block*, call a cell *queried* if it is unrecorded and the product of the characters sent to it is not trivial. Up to a sign, the batch is $\bigotimes_xU_x$ over the queried cells, where

```math
U=SOS,\qquad O\vert y\rangle=\pm\vert y\rangle,\qquad O\perp=\perp,
```

with the signs given by that product. The factors commute, and $`U=U^{*}=U^{-1}`$.

For example, one query turns an empty cell into $U\perp=O\phi$, a superposition of all the values with equal weights. The cell is now an entry, and it lies in a set of density $q$ with probability $q$. A second query with the same character empties it again. Quantum queries can thus erase entries as well as write them, and the proofs must follow both.

A recorded query at a new $x$ applies $S$ to the cell and copies its value to $\Lambda$. A run never meets $\perp$ at that point, but we define the step there too: it copies $\perp$, and that history idles. A repeated recorded query is a free step. Each step touches only its own cells, so $\vert\Gamma\vert$ never exceeds the number of queries made, of both kinds. We measure $\Gamma$ once, at the end, and this commutes with reading $\Lambda$ and the work register.

### Physical states

Before conjugation a cell never holds $\perp$. So after it, an unrecorded cell is orthogonal to $S\perp=\phi$. This small fact is the source of our constants. Call a vector *physical in $x$* if $`\phi^{*}`$, applied to cell $x$, sends it to zero. The state of a run is physical in every unrecorded cell, even between the factors of a batch. It stays physical in $x$ when we project $\Lambda$, the inputs, the characters and the other cells on basis states.

A query fixes the forbidden direction, since $U\phi=SO\perp=\phi$. We may therefore remove that direction, and work with

```math
\hat{U}=U-\phi\phi^{*}.
```

This operator is a self-adjoint contraction, and it equals $U$ on physical vectors.

### Notation for the proofs

We write $\langle f\rangle$ for the expectation, in the current state, of a function $f$ of basis states. The *weight* of a step is the probability that it occurs at the given time. All predicates, relations, targets, slots and bad sets below are fixed before the run. They may read left-out values, but never $\Lambda$, unless they mention recorded cells. Letters inside a proof are local to it. Sums of square roots are bounded by an integral:

```math
\sum_{s=1}^a\sqrt{b+s-1}\le\frac{2}{3}\big((a+b)^{3/2}-b^{3/2}\big).
```

## B. The toolkit

### One cell

Everything rests on how much amplitude one query can move into or out of a set of values in one cell. For a set of density $q$, the squared amplitude is at most a constant times $q$. The bound for $U$ on arbitrary vectors has the constant 6 (K4a of [the oracle lemmas](quantum-oracle-kit.md)). Physical states bring it down to 3 in part (b) below, and to about 2 in parts (c) and (d), which treat entering and leaving the set. Parts (a) and (e) are for recorded queries.

**Lemma 1 (one cell).** Let the signs of $O$ be those of a nontrivial character, as in a queried cell, and let $J$ project on a subset of $Y$ of density at most $`q<1`$. The following bounds hold, also after tensoring with an environment.

(a) $\Vert JS(1-J)\Vert^2=\Vert(1-J)SJ\Vert^2\le 2q$.

(b) $\Vert J\hat{U}(1-J)\Vert^2=\Vert(1-J)\hat{U}J\Vert^2\le 3q$, and the off-diagonal part of $J\hat{U}J$ has norm at most $4q$.

(c) For physical $\psi$, $\Vert JU(1-J)\psi\Vert^2\le(2q+4q^2)\Vert\psi\Vert^2$.

(d) Let $P'$ be $1-J$ minus the projector on the line through $(1-J)\phi$. For physical $\psi$,

```math
(1-J)U\psi=P'U(1-J)\psi+P'UJ\psi+\psi_{\parallel},
```

where $\Vert P'UJ\Vert^2\le 2q$, $`P'\psi_{\parallel}=0`$ and $`\Vert\psi_{\parallel}\Vert^2\le\frac{q}{1-q}\Vert\psi\Vert^2`$.

(e) A physical $\psi$ is $\perp\otimes u_0+v$, with $v$ orthogonal to $\phi$ and $\perp$, and $S\psi=\phi\otimes u_0+v$. So $JS\psi=J\psi+J\phi\otimes u_0$, and

```math
-2\sqrt{q}\,\Vert u_0\Vert\Vert Jv\Vert\le\Vert JS\psi\Vert^2-\Vert Jv\Vert^2\le q\Vert u_0\Vert^2+2\sqrt{q}\,\Vert u_0\Vert\Vert Jv\Vert.
```

*Proof.* All the bounds increase with $q$, so take $q$ to be the exact density. Put $\chi=O\phi$. A nontrivial character sums to zero, so the vectors $\chi,\phi,\perp$ are orthonormal. Also $\Vert J\phi\Vert^2=\Vert J\chi\Vert^2=q$.

(a) We have $`JS(1-J)=-J\phi\,\alpha^{*}(1-J)`$ and $\Vert\alpha\Vert^2=2$. The two norms are equal because $S$ is self-adjoint.

For the next parts, expand $U=SOS$. From $O\alpha=\chi-\perp$ and $`\alpha^{*}O\alpha=1`$ we get $`U=O-\alpha(O\alpha)^{*}-(O\alpha)\alpha^{*}+\alpha\alpha^{*}`$, and hence

```math
JU=JO-J\phi\,(\chi-\phi)^{*}-J\chi\,(\phi-\perp)^{*},\qquad J\hat{U}=JO-J\phi\,\chi^{*}-J\chi\,(\phi-\perp)^{*}.
```

Also $JO(1-J)=0$, since $O$ is diagonal.

(b) For a unit vector $\psi'$ in $1-J$, put $`a=\Vert\chi^{*}\psi'\Vert`$ and $`b=\Vert(\phi-\perp)^{*}\psi'\Vert`$. Then $a^2+b^2/2\le 1$, so $a+b\le\sqrt{3}$ and $\Vert J\hat{U}\psi'\Vert\le\sqrt{3q}$. Next, $`J(\hat{U}-O)J=-J\phi(J\chi)^{*}-J\chi(J\phi)^{*}`$ has norm at most $2q$, and so has its diagonal. Since $JOJ$ is diagonal, the off-diagonal part of $J\hat{U}J$ is the difference of these two.

(c) With $\psi'=(1-J)\psi$,

```math
JU\psi'=-J\phi\,\chi^{*}\psi'+J\chi\perp^{*}\psi'+(J\phi-J\chi)\phi^{*}\psi'.
```

The first two terms together have norm at most $`\sqrt{2q}\,\Vert\psi'\Vert`$. As $\psi$ is physical, $`\phi^{*}\psi'=-\phi^{*}J\psi`$ has norm at most $`\sqrt{q}\,\Vert J\psi\Vert`$, so the third term has norm at most $2q\Vert J\psi\Vert$. Now apply Cauchy–Schwarz, with $\Vert\psi'\Vert^2+\Vert J\psi\Vert^2=\Vert\psi\Vert^2$.

(d) Take the adjoint of $JU$ and use $P'\phi=0$, to get $`P'UJ=-P'(\chi(J\phi)^{*}-\perp(J\chi)^{*})`$. The kets $\chi$ and $\perp$ are orthonormal, so the squared norm is at most $2q$. The vector $`\psi_{\parallel}`$ is the component of $w=(1-J)U\psi$ on the line. Since $U\psi$ is physical, $`\phi^{*}w=-\phi^{*}JU\psi`$ has norm at most $`\sqrt{q}\,\Vert\psi\Vert`$. Divide its square by $\Vert(1-J)\phi\Vert^2=1-q$.

(e) The reflection $S$ fixes $v$. Expand the square. ∎

### Adding up the steps

To bound the probability of an event $Z$ of the database, we follow the part of the state in which it holds, $\zeta_t=Z\psi_t$. If $Z$ is false on the empty database, this part starts at zero. Each step carries it along and may leak a little more into it, while a step that commutes with $Z$ leaks nothing. In general the leaks add as amplitudes. But leaks that are orthogonal, for instance because they happen on different histories, add in squares. So we sort the leaks into groups, within each of which they are orthogonal.

**Lemma 2 (unrolling).** Let $\zeta_0=0$ and $`\zeta_t=X_t\zeta_{t-1}+\sum_{\gamma}\epsilon_{t,\gamma}`$, with contractions $X_t$ and an *error* $`\epsilon_{t,\gamma}`$ for each *group* $\gamma$. Accumulate each group's errors as $`\Xi_{0,\gamma}=0`$ and $`\Xi_{t,\gamma}=X_t\Xi_{t-1,\gamma}+\epsilon_{t,\gamma}`$. If $`\epsilon_{t,\gamma}`$ is orthogonal to $`X_t\Xi_{t-1,\gamma}`$ for all $t$ and $\gamma$, then

```math
\Vert\zeta_t\Vert\le\sum_{\gamma}\Big(\sum_{t'\le t}\Vert\epsilon_{t',\gamma}\Vert^2\Big)^{1/2}.
```

In particular, the hypothesis holds for a group $\gamma$ if all the $X_t$ keep the earlier history, each $`\epsilon_{t,\gamma}`$ lies in a predicate $`E_{t,\gamma}`$ of the history before step $t$, and no history satisfies two of these predicates. In that case we also have $`\sum_t\langle E_{t,\gamma}\rangle\le 1`$ along a run.

*Proof.* We have $`\zeta_t=\sum_{\gamma}\Xi_{t,\gamma}`$ and $`\Vert\Xi_{t,\gamma}\Vert^2\le\Vert\Xi_{t-1,\gamma}\Vert^2+\Vert\epsilon_{t,\gamma}\Vert^2`$. In the special case, $`X_t\Xi_{t-1,\gamma}`$ lies in the union of the earlier $`E_{t',\gamma}`$, which excludes $`E_{t,\gamma}`$. The predicates are disjoint events of the random history, so their probabilities sum to at most 1. ∎

The first application puts both kinds of query in one budget. In return it works for any event, and it asks only a classical question: how likely is one new random entry to change whether the event holds?

**Lemma 3 (one budget, any predicate).** Let $B$ be a predicate of the database that is false on the empty database. For a database $\Gamma'$ and an input $x$ outside it, the *flip set* is the set of $y$ with $B(\Gamma'+(x,y))\ne B(\Gamma')$. Let $`d_s<1`$ bound its density whenever $`\vert\Gamma'\vert<s`$. Then in a $(T,D,C)$ run

```math
\sqrt{\Pr[B]}\le\sum_{s\le\bar{T}}\sqrt{2d_s+4d_s^2}+\Big(\sum_{s\le\bar{T}}\frac{d_s}{1-d_s}\Big)^{1/2},
```

and $`\Pr[B]\le\sum_{s\le C}d_s`$ if $T=0$.

*Proof.* Apply Lemma 2 to the serial form. A block fixes the history, the input $x$, the character and the other cells $\Gamma'$. On it, $B$ is either the flip set $J$ or its complement.

- For a quantum query with $B=J$, take $X=JUJ$ and the error of Lemma 1(c).
- For a quantum query with $B=1-J$, take $X=P'U(1-J)$ and the errors $P'UJ\psi$ and $`\psi_{\parallel}`$ of Lemma 1(d).
- For a recorded query, take $X$ to be $BSB$ followed by the copy, with the error of Lemma 1(a).

Group the errors other than $`\psi_{\parallel}`$ by "this is query number $s$", which is a predicate of the history. Group $s$ has norm at most $\sqrt{2d_s+4d_s^2}$. All the $`\psi_{\parallel}`$ form a single group, because $X$ is block diagonal and its range lies in $P'$ on the blocks where $`\psi_{\parallel}\ne 0`$. Their squared norms sum to at most $\sum_sd_s/(1-d_s)$.

For $T=0$, each new answer is fresh and uniform, and a union bound applies. ∎

### Two budgets

Part (e) of Lemma 1 shows why a recorded query is not simply a fresh sample. It may raise the probability of a set by $q$, as a classical query would, but also by a cross term with whatever amplitude earlier quantum queries have left in that set. If we paid the largest cross term at every recorded query, we would be back at the quantum price. We need not, because recording a cell uses that amplitude up. We take this observation from Hamoudi, Liu and Sinha, who keep the account by splitting collisions according to how many of their members are recorded. Following them, the next two proofs track a second quantity $\eta$, which measures how much of the bad event is already on record.

Both use two elementary facts. First, suppose that $\beta_t$ starts at 0, that at some steps $\sqrt{\beta_t}$ rises by at most $e_t\ge 0$, and that at the others $\beta_t$ rises by at most $a_t\ge 0$. Then

```math
\sqrt{\beta_t}\le\sum e+\sqrt{\sum a},
```

by induction from $(u+\sqrt{V})^2+a\le(u+\sqrt{V+a})^2$. Second, for $c,R\ge 0$, the inequality $x^2-2cx\le R$ implies $x\le 2c+\sqrt{R}$.

The first lemma covers collisions, where two entries are related if they have the same digest, and preimages, where the targets are fixed digests.

**Lemma 4 (pairs and targets, two budgets).** Let $\sim$ be a symmetric relation on entries of different cells, with $\Pr_y[(x,y)\sim(x',y')]\le p_0$ for all $x$, $x'$ and $y'$. Let each $x$ have a target set of density at most $e_0$. Let $B$ say that $\Gamma$ holds a related pair, or an entry in its target set. Put $q=e_0+\bar{T}p_0$, $e=\sqrt{Cq}$ and

```math
u=\min\Big\{(1+q)\Big(T\sqrt{2e_0}+\frac{2}{3}\sqrt{2p_0}\,(\bar{T}^{3/2}-C^{3/2})\Big),\ \sqrt{DT(3e_0+6\bar{T}p_0)}\Big\}.
```

Then in a $(T,D,C)$ run

```math
\Pr[B]\le\mathrm{col}(T,D,C;p_0,e_0):=(u+2.06\sqrt{eu}+4.74e)^2,
```

and $\Pr[B]\le Ce_0+C^2p_0/2$ if $T=0$.

Here $u$ is the price of the quantum queries, and $e$ is that of the recorded ones. At $C=0$ and $e_0=0$, the bound is the lesser of $\frac{8}{9}T^3p_0(1+q)^2$ and $6DT^2p_0$.

*Proof.* Read a hit on a target as a pair with a virtual recorded entry. Let $B_i$ say that some related pair has at least $i$ recorded members. Then $B_2\le B_1\le B$, and all three are *monotone*: they stay true when entries are added. Put

```math
\beta=\Vert B\psi\Vert^2,\qquad\eta=\Vert B_1\psi\Vert^2+\Vert B_2\psi\Vert^2,
```

and let $b^2$ be the largest value of $\beta$ on the clock (M3). Free steps change neither quantity.

*Batch $r$ raises $\beta$ little.* Let the batch take $\psi$ to $\psi'$, and take a block with $k$ queried cells and $t\le\bar{T}-k$ other entries. If those entries already satisfy $B$, nothing changes. Otherwise $`B\le\sum_iJ_i+\sum_{i<l}E_{il}`$. Here $J_i$, of density at most $e_0+tp_0$, says that queried cell $i$ hits its target or is related to one of the other entries, and $`E_{il}`$ says that queried cells $i$ and $l$ are related. Such an $E$ has density at most $p_0$ in one cell when the other is fixed. So inserting $1=(1-E)+E$ between the two factors gives $`\Vert E\hat{U}_i\hat{U}_l(1-E)\Vert\le 2\sqrt{3p_0}`$, by Lemma 1(b). With $\hat{U}$ for the product over the queried cells,

```math
\Vert B\hat{U}(1-B)\Vert^2\le 3k(e_0+tp_0)+6k(k-1)p_0\le k(3e_0+6\bar{T}p_0).
```

Blocks are orthogonal, so $\sqrt{\beta}$ rises by at most $e_r=\sqrt{\langle k_r\rangle(3e_0+6\bar{T}p_0)}$. By Cauchy–Schwarz over the $D$ batches, $\sum e_r$ is at most the second expression for $u$.

For the first expression, use the serial form instead, on its own clock. At quantum query $r$, on a block whose other entries do not satisfy $B$, that predicate is a set of density at most $d=e_0+(C+r-1)p_0\le q$. Lemma 1(c) gives $e_r=(1+q)\sqrt{2d}$, and we sum over $r$. We continue in whichever form gives the smaller expression, so that $\sum e_r\le u$.

*Batch $r$ lowers $\eta$ little.* Run the batch backward: $\psi=U\psi'$, with $\psi'$ physical. On a block, $B_1$ is either 1 or a union of one-cell sets of density at most $e_0+Cp_0$. So $\Vert B_1\psi\Vert\le\Vert B_1\psi'\Vert+e_r$. The predicate $B_2$ reads only the history. Hence $\eta$ falls by at most $2be_r$.

*A recorded query at a new $x$.* On a block $(\Lambda,\Gamma')$, write the state as in Lemma 1(e). Let $J_1$ be the values related to a recorded entry, and $J_0$ the other values related to an entry of $\Gamma'$. Their densities $q_1$ and $q_0$ sum to at most $q$. Let $\tau$ be the weight of the step. The squared amplitude that was waiting in the cell is the following sum over blocks:

```math
\gamma=\sum_{\text{outside }B_2}\Vert J_1v\Vert^2+\sum_{\Gamma'\notin B}\Vert J_0v\Vert^2.
```

The quantity $\beta$ moves only where $\Gamma'\notin B$, and there $B=J_1+J_0$. By Lemma 1(e), it rises by at most $q\tau+2\sqrt{q\tau\gamma}$.

Meanwhile $\eta$ gains nearly $\gamma$. On blocks outside $B_2$, that predicate goes from 0 to $J_1$, and gains at least $\Vert J_1v\Vert^2-2\sqrt{q_1}\Vert u_0\Vert\Vert J_1v\Vert$. Where $\Gamma'\notin B_1$, which puts the block outside $B_2$, the predicate $B_1$ goes from $J_1$ to $J_1+J_0$. It loses at most the same cross term. It gains $\Vert J_0S\psi\Vert^2$, which is at least 0 and at least $\Vert J_0v\Vert^2-2\sqrt{q_0}\Vert u_0\Vert\Vert J_0v\Vert$. Elsewhere nothing changes. By Cauchy–Schwarz, $\eta$ rises by at least $\gamma-4\sqrt{q\tau\gamma}$.

*The sums.* Over all recorded queries $\sum\tau\le C$. So with $G=\sum\gamma$ we have $\sum\sqrt{q\tau\gamma}\le e\sqrt{G}$. Since $\eta\le 2b^2$ at the end,

```math
G-4e\sqrt{G}\le 2b^2+2ub,\qquad\text{so}\qquad\sqrt{G}\le 4e+\sqrt{2}\,(b+u/2).
```

The additive rises of $\beta$ total $V\le e^2+2e\sqrt{G}$, and $b\le u+\sqrt{V}$. If $z=b-u>0$, these give $`(z-\sqrt{2}\,e)^2\le 11e^2+3\sqrt{2}\,eu`$. Finally, $`\sqrt{2}+\sqrt{11}<4.74`$ and $`(3\sqrt{2})^{1/2}<2.06`$. The case $T=0$ is Lemma 3. ∎

The second lemma is made for Fiat–Shamir. Think of $\mathrm{CL}$ as a collision, and of $g_z$ as saying that the challenge at input $z$ is lucky. A new entry can matter in two ways. Its digest may equal one that is already in the database, as a value or inside an input, or its own value may be a lucky challenge. Section C.1 makes this precise.

**Lemma 5 (events with links, two budgets).** Let $B$ be the union of a monotone predicate $\mathrm{CL}$, false on the empty database, and of predicates $g_z$, each of which implies that $z$ is an entry. Suppose that for every $\Gamma'\notin\mathrm{CL}$ and $x$ outside $\Gamma'$ there are sets $J_1$ and $J_0$, of densities at most $\vert\Gamma'\vert p$ and $\varepsilon$, with this property: adding $(x,y)$ with $y\notin J_1$ changes neither $\mathrm{CL}$ nor any $g_z$ with $z\ne x$, and makes $g_x$ true only if $y\in J_0$. Put

```math
q=\bar{T}p,\qquad u=T\sqrt{3(\varepsilon+q)},\qquad e=\sqrt{C\varepsilon},\qquad\omega=Cq+2\sqrt{qCT}.
```

Then in a $(T,D,C)$ run, $\sqrt{\Pr[B]}\le u+2\sqrt{eu}+4.24e+\sqrt{\omega}$.

*Proof.* Use the serial form. Let $B_R\le B$ be the union of $\mathrm{CL}$ and those $g_z$ with $z$ recorded. Put $\beta=\Vert B\psi\Vert^2$ and $\eta=\Vert B_R\psi\Vert^2$, and let $b^2$ be the largest value of $\beta$.

*A quantum query.* The flip sets of $B$ and $B_R$ lie in $J_0\cup J_1$. Use Lemma 1(b), forward for $B$ and backward for $B_R$. Then $\sqrt{\beta}$ rises by at most $u/T$, and $\eta$ falls by at most $2bu/T$.

*A recorded query at a new $x$, of weight $\tau$.* Nothing changes on blocks with $\Gamma'\in\mathrm{CL}$. Say that a block has type I if $\Gamma'\notin B$. There $B=J_a+J_b$, with $J_a\subseteq J_0\setminus J_1$ and $J_b\subseteq J_1$. On the remaining blocks $B=1-J$ with $J\subseteq J_1$. With $v$ as in Lemma 1(e), put

```math
\gamma=\sum_{\text{type I}}\Vert J_av\Vert^2,\qquad\nu=\sum\Vert v\Vert^2,\qquad c=2\sqrt{q\tau\nu}.
```

By that lemma, $\beta$ rises by at most $(\varepsilon+q)\tau+2\sqrt{\varepsilon\tau\gamma}+c$. Before the query, $B_R$ is $J'$ or $1-J'$ for some $J'\subseteq J_1$. After it, $B_R$ contains the same set. In type I, where it was $J'$, it also gains $J_a$, on which $B$ holds only through $g_x$. So $\eta$ rises by at least $\gamma-2\sqrt{\varepsilon\tau\gamma}-c-q\tau$.

*The sums.* The expected number of unrecorded entries falls by at least $\nu$ at such a query, and rises by at most 1 at a quantum query. So $\sum\nu\le T$, and $\sum(c+q\tau)\le\omega$. With $G=\sum\gamma$, the bound $\eta\le b^2$ gives

```math
G-2e\sqrt{G}\le b^2+2ub+\omega,\qquad\text{so}\qquad\sqrt{G}\le 2e+b+u+\sqrt{\omega}.
```

The additive rises of $\beta$ total $V\le e^2+2e\sqrt{G}+\omega$. If $z=b-u>0$, then $z^2\le V$ gives $(z-e)^2\le 5e^2+(e+\sqrt{\omega})^2+4eu$. Finally, $`2+\sqrt{5}<4.24`$. ∎

### Many cells at once

Lemma 5 takes no advantage of limited depth. For that we must know what a whole batch can do to the question that an extractor keeps asking: which entry has this digest? Suppose that $k$ queried cells are candidates, and that $J_i$ says that cell $i$ has the digest. The answer may be "none", "only cell $i$, with value $y$" or "several". The next lemma shows that, while $\bar{T}p$ is small, a batch changes the answer with amplitude of order $\sqrt{kp}$. Taking the $k$ queries one at a time would give $k\sqrt{p}$.

We call the answers *patterns*, and describe them by a list of orthogonal projectors. The diagonal blocks of a contraction, for such a list, form another contraction, which keeps the pattern. What remains when they are removed is the *off-pattern part*.

**Lemma 6 (one name, many candidates).** Let $`W=\hat{U}_1\otimes\ldots\otimes\hat{U}_k`$ with $k\le\bar{T}$, and let $J_i$ be a set of density at most $p$ in cell $i$. Let $\Omega_0$ say that no $J_i$ holds, and $`\Omega_{i,y}`$ that only $J_i$ holds, with value $y$. Put $`\Omega_i=\sum_y\Omega_{i,y}`$. Then $\Phi=\sum_i\Omega_i$ says that exactly one holds, and $\Omega=\Omega_0+\Phi$ that at most one does. Put

```math
\kappa=3p\Big(1+\sqrt{6\bar{T}p}\Big)^2.
```

(a) $\Vert(1-\Omega_0)W\Omega_0\Vert^2\le 3kp$.

(b) For the patterns $\Omega_0$ and $`\Omega_{i,y}`$, the off-pattern part of $\Omega W\Omega$ has squared norm at most $\kappa k$.

(c) $\Vert(1-\Omega)W\Omega\Vert^2\le 2\kappa k$.

(d) For the patterns $1-\Phi$ and $`\Omega_{i,y}`$, the off-pattern part of $W$ has squared norm at most $3\kappa k$, and so has $(1-\Phi)W\Phi$. Also $`\Vert\sum_{i\ne l}\Omega_lW\Omega_i\Vert\le 3kp`$.

*Proof.* Put $\gamma_0=\sqrt{6\bar{T}p}\ge\sqrt{6kp}$, so that $\kappa=3p(1+\gamma_0)^2$. In (b) to (d) the main term has order $\sqrt{kp}$, and $\gamma_0$ absorbs the terms of order $kp$.

(a) Use $1-\Omega_0\le\sum J_i$ and Lemma 1(b).

(b) The off-pattern part is $`(A_1+A_1^{*})+A_2+A_3`$, according to what happens to the candidate.

- It appears or disappears: $A_1=\Phi W\Omega_0$. The sum $`A_1+A_1^{*}`$ is off-diagonal for two blocks, so its norm is $\Vert A_1\Vert\le\sqrt{3kp}$.
- It moves to another cell: $`A_2=\sum_{i\ne l}\Omega_lW\Omega_i`$. Each term is $`J_l\hat{U}_l(1-J_l)\otimes(1-J_i)\hat{U}_iJ_i`$ tensored with contractions, and has norm at most $3p$. The $\Omega_i$ are orthogonal, so these terms are the blocks of a matrix with $k-1$ nonzero blocks in each row and column, and Schur's test gives $\Vert A_2\Vert\le 3(k-1)p$.
- It changes its value: $A_3$ is the direct sum of the off-diagonal parts of the $`J_i\hat{U}_iJ_i`$, tensored with contractions. Its norm is at most $4p$.

The last two together have norm at most $4kp\le\gamma_0\sqrt{3kp}$.

(c) We have $`1-\Omega\le\sum_{i<l}J_iJ_l`$. Take a unit vector $\psi$ in $\Omega$, and put $a_i=\Vert\Omega_i\psi\Vert$. On $\Omega_i\psi$ and $\Omega_l\psi$ one more cell must enter its set for $J_iJ_l$ to hold, and on the rest of $\psi$ both must. So $`\Vert J_iJ_lW\psi\Vert\le\sqrt{3p}\,(a_i+a_l)+3p`$. As $`\sum_{i<l}(a_i+a_l)^2\le 2k`$, the $\ell_2$ norm over pairs is at most $\sqrt{6kp}+3kp/\sqrt{2}\le(1+\gamma_0)\sqrt{6kp}$.

(d) The operator $(1-\Phi)W\Phi$ is the sum of $`A_1^{*}`$ and $(1-\Omega)W\Phi$, whose ranges are orthogonal. So its norm is at most $\sqrt{9kp}+3kp/\sqrt{2}$. To get the off-pattern part, we add its adjoint, which keeps the norm, and $A_2+A_3$, which adds at most $4kp$. Then use $6.2kp\le\gamma_0\sqrt{9kp}$. The last claim is the bound on $A_2$. ∎

## C. One layer of proof, and the fold

### C.1 Link systems

Here is a very small proof. The prover hashes two leaves, hashes their digests into a Merkle root, and hashes the root to get a challenge. Each of the four hashes has a tag of its own. An extractor reads the database in the other direction. The input $z$ of the last hash holds a digest, so the extractor looks for an entry with that digest and the root's tag. That entry's input holds two more digests, which lead to the leaves. The leaves are the prover's message, and the message decides which values of $H(z)$ are lucky.

A full proof has more trees and a longer chain of challenges, and a fold draws on the transcripts of several proofs. In each case, though, the extractor walks from inputs to the entries that they name, so we treat all such walks together.

In a *link system*, each input $x$ has a *tag*, and each tag has a *rank*. The *digest* of a value is a prefix of it, whose length is fixed by the tag, and the values with any one digest have density at most $p$. An input also has *slots*. A slot holds a digest and a tag, both functions of $x$, and we call such a pair a *name*. The slots of one input have different tags, all of lower rank than its own. A *match* of a name is an entry with that tag and digest.

The *walk* from $z$ in a database $\Gamma$ starts by *assigning* $z$. The slots of assigned inputs supply names, and the walk handles them in order of decreasing rank. It breaks ties by a rule that reads only the names found so far, and it handles a repeated name once. If a name has exactly one match, the walk assigns it. Otherwise the name is *unresolved*. The walk is *clean* if no name has two matches. Let $`m_{*}`$ bound the number of names at one tag in one walk; in the example, $`m_{*}=1`$.

The walk's *trace* lists the names, the number of matches of each (0, 1 or more), and the assigned entries below $z$. The ranks rule out circularity. The names at a tag depend only on cells of higher rank, and the trace depends only on cells of lower rank than $z$.

Finally, each pair of an input $z$ and a trace has a *bad set* of values, of density at most $\varepsilon$. These are the lucky challenges. Let $g_z$ say that $z$ is an entry whose value lies in the bad set of its trace, and let $\mathrm{CL}$ say that two entries have the same tag and digest. Put

```math
\mathrm{Bad}=\mathrm{CL}\vee\bigvee_zg_z,\qquad\mu=\sum_z\Vert g_z\psi_{\mathrm{end}}\Vert^2.
```

So $\mu$ is the expected number of lucky challenges in the final database. The event $g_z$ can come about in two ways. A query at $z$ itself may put a lucky value there. Or a query elsewhere may add or erase a match, and so change the message after the challenge has been drawn. The next lemma says that the second way requires hitting a digest.

**Lemma 7 (flip sets).** In a link system:

(a) The hypothesis of Lemma 5 holds.

(b) For $x\ne z$, with the other cells fixed, the flip set of $g_z$ in cell $x$ has density at most $`m_{*}p`$. It is empty unless $z$ is an entry.

*Proof.* (a) Each entry of $\Gamma'$ forbids at most one digest for $x$. If it has the tag of $x$, it forbids its own digest, and it has no slot with that tag. Otherwise it forbids the digest in its slot with that tag, if it has one. Let $J_1$ be the values with a forbidden digest. Outside $J_1$ no collision appears, and $x$ matches no name of a walk from an entry, so no such trace changes. The trace of $x$ itself does not read cell $x$, and we let $J_0$ be its bad set.

(b) The names at the tag of $x$ do not depend on cell $x$. With any digest but theirs, $x$ matches nothing, just as if it were absent. ∎

We can now bound $\Pr[\mathrm{Bad}]$ in several ways, and we will take whichever is least. Part (a) below is the classical bound. Part (b) counts every query as quantum, which costs little when $T$ is far above $C$. Parts (c) and (d) separate the two budgets, at any depth. Part (d) follows each cell separately and has the better constant for $T^2\varepsilon$, but it pays a term $\rho^2$ of order $`m_{*}C^3p`$ even at $T=0$, which (c) avoids. Part (e) is the one that profits from limited depth. It pays $\rho^2$ too, and it leaves one term open, which Sections C.2 and C.3 bound for proofs and for folds.

**Theorem 1 (any link system).** In a $(T,D,C)$ run, put $d=\varepsilon+\bar{T}p$ and suppose that $`d<1`$. Put

```math
\varepsilon'=2\varepsilon+4\varepsilon^2,\qquad\rho=\frac{2}{3}\sqrt{2m_{*}p}\,(\bar{T}^{3/2}-T^{3/2}),\qquad\mathrm{own}(\varepsilon)=\sqrt{\varepsilon'DT}+\sqrt{\varepsilon C}+\rho.
```

(a) If $T=0$, then $\Pr[\mathrm{Bad}]\le C\varepsilon+C^2p/2$.

(b) We have

```math
\sqrt{\Pr[\mathrm{Bad}]}\le(1+d)\frac{2\sqrt{2}}{3p}(d^{3/2}-\varepsilon^{3/2})+\sqrt{\bar{T}d/(1-d)}.
```

The leading terms of the square are $2\bar{T}^2\varepsilon$ and $\frac{8}{9}\bar{T}^3p$.

(c) The bound of Lemma 5 holds for $\mathrm{Bad}$.

(d) We have $\Pr[\mathrm{Bad}]\le\mathrm{col}(T,D,C;p,0)+\mu$, and

```math
\sqrt{\mu}\le T\sqrt{\varepsilon'}+\sqrt{\varepsilon C}+\rho+\frac{2}{3}\sqrt{3m_{*}p}\,(\bar{T}^{3/2}-C^{3/2}).
```

(e) For each $z$, fix an ordered partition of the inputs in which the part that holds $z$ has no input of lower rank than $z$. Apply each batch in steps, one part at a time. Let $`\lambda_{r,z}`$ be the sum of $\Vert g_z\hat{U}(1-g_z)\psi\Vert$ over the steps of batch $r$ on the parts that do not hold $z$, where $\hat{U}$ is the product over the step's queried cells and $\psi$ is the state before the step. Then

```math
\sqrt{\mu}\le\mathrm{own}(\varepsilon)+\sum_r\Big(\sum_z\lambda_{r,z}^2\Big)^{1/2}.
```

*Proof.* By Lemma 7(a), and because nothing flips inside $\mathrm{CL}$, Lemma 3 applies to $\mathrm{Bad}$ with $d_s=\varepsilon+(s-1)p$. This gives (a). With $\sqrt{2d_s+4d_s^2}\le(1+d)\sqrt{2d_s}$ and the integral bound, it gives (b). Part (c) is Lemma 5. The first claim of (d) is a union bound and Lemma 4.

For (e), apply Lemma 2 to each $g_z$ on the clock (M3). Then apply the triangle inequality in $\ell_2$ over $z$, group by group. There are four kinds of step.

*The step of batch $r$ on the part that holds $z$.* On a block where $z$ is queried, $g_z$ is a set $J$ of density at most $\varepsilon$ in cell $z$. Cells outside the step fix this set, and the step's other factors commute with it. On the other blocks the whole step commutes with $g_z$. So Lemma 1(c) bounds the squared error by $\varepsilon'\langle z\text{ queried}\rangle$. The sum over $z$ is at most $\varepsilon'\langle k_r\rangle$, and Cauchy–Schwarz over the $D$ groups gives $\sqrt{\varepsilon'DT}$. This is why the bound has the largest round error, and not the sum over the rounds.

*The recorded query at $z$.* By Lemma 1(e), we may take $X$ to be the copy, with error $J\phi\otimes u_0$. The error lies in the predicate "$`z`$ is first recorded now", which is true at most once on each history. So these errors form one group. Their squared norms, summed over $z$ and over time, are at most $\varepsilon C$.

*The $i$-th recorded query, at some $x\ne z$.* Take $X$ to be $g_zSg_z$ followed by the copy. By Lemmas 7(b) and 1(a), the squared error is at most $`2m_{*}p`$ times the weight of the blocks in which $z$ is an entry. At most $T+i-1$ inputs are entries, so group $i$ gives $`\sqrt{2m_{*}p(T+i-1)}`$. The sum over $i\le C$ is at most $\rho$.

*The other steps of batch $r$.* The state is physical, so $g_zU\psi=g_z\hat{U}g_z\psi+g_z\hat{U}(1-g_z)\psi$. In Lemma 2 each step is a group, and for one $z$ the norms of the errors of batch $r$ add up to $`\lambda_{r,z}`$. We add them before passing to $\ell_2$ over $z$, so that the batch gives a single term.

For the second claim of (d), use (e) in the serial form, with $D=T$ and the parts $`\{x\ne z\}`$ and $`\{z\}`$. By Lemmas 7(b) and 1(b), $`\sum_z\lambda_{r,z}^2\le 3m_{*}p(C+r-1)`$. ∎

Classical queries still pay a cubic term in (d) and (e). For every $T$, $\rho^2$ is at least $`\frac{8}{9}m_{*}C^3p`$, so with 256-bit digests both parts are void once $C$ reaches $2^{85.4}$ at $`m_{*}=1`$, or $2^{84.1}$ at $`m_{*}=16`$, the value for the fold (Lemma 12). Part (c) pays the $\omega$ of Lemma 5 instead, which is about $2C\sqrt{Tp}$ when $C$ lies far above $T\ge 1$ and far below $p^{-1/2}$.

Both bounds on the open term will end with the same step, so we take it here. Let $n_r$ be the number of queries, of both kinds, made before batch $r$. The batch has $k_r$ queries with which to disturb the walks from at most $n_r$ earlier entries, and on every history $\sum_rk_rn_r\le T(C+T/2)$. With $\kappa$ from Lemma 6, define the *link term*

```math
\mathrm{lk}(c)=\sqrt{\kappa cDT(C+T/2)}.
```

If numbers $`a_{r,z}`$ satisfy $`\sum_za_{r,z}^2\le\kappa c\langle k_rn_r\rangle`$ for every $r$, then Cauchy–Schwarz over the batches gives $`\sum_r(\sum_za_{r,z}^2)^{1/2}\le\mathrm{lk}(c)`$.

### C.2 The compiled proof

We start from a public-coin *oracle proof*, in which the prover sends long arrays and the verifier reads a few of their symbols. Compiling it with Merkle trees and Fiat–Shamir gives a link system.

**Round errors.** Fix a relation $\mathcal{R}$ that does not call the oracle. The prover sends messages $`f_1,\ldots,f_{R+1}`$, with the statement $\xi$ in $f_1$, and between them the verifier sends uniform challenges $y_1,\ldots,y_R$. A message may have arrays and a part sent in the clear, but $`f_{R+1}`$ is wholly in the clear. The verifier is deterministic. It reads $\xi$, the challenges, the clear parts and some symbols of the arrays.

The proof has *round error* $\varepsilon$, with extractor $\mathsf{Ext}$, if the following holds. Every prefix $\tau_i=(f_1,y_1,\ldots,f_i)$ has a set $B^1(\tau_i)$ of lucky challenges, of density at most $\varepsilon$, and every accepted transcript $\tau$ with $y_i\notin B^1(\tau_i)$ for all $i$ has $(\xi,\mathsf{Ext}(\tau))\in\mathcal{R}$. The usual round-by-round notions imply this, by Lemma 1 of [the page on depth-bounded attackers](depth-bounded-quantum-soundness.md). Grinding, a proof of work on the challenge, is included in $\varepsilon$.

**Compilation.** A *component* is one shape of proof with tags of its own. We call these tags *positions*. They form a tree, with the hash for the last challenge at the top. An input at a position holds data, and for each child an $n$-bit slot that names that child. So $p=2^{-n}$ and $`m_{*}=1`$.

The transcript is hashed along the *chain*, a path of positions that ends at the top. Its data are $\xi$ and the clear parts of $f_1,\ldots,f_R$. Round $i$ ends at a chain position $e_i$, and the whole value there is $y_i$; a long challenge takes several output blocks, whose inputs we merge by (M2). The $e_i$ lie on the chain in order, with $e_R$ at the top, and the data and trees of $f_i$ lie at or below $e_i$. The other positions are *tree positions*. They hash the leaves, whose data are the symbols of the arrays, and also the Merkle nodes and the lists of subtree roots.

Here we call the ranks *classes*. A child has a lower class than its parent. Tree positions have classes $`1,\ldots,n_{\mathrm{tr}}`$, and each chain position has a class of its own above these. There are $`n_{\mathrm{cl}}`$ classes, with $N_j$ positions in class $j$ and $N=\sum_jN_j$ in all. The small proof of Section C.1 has $N=4$, $`n_{\mathrm{tr}}=2`$ and $`n_{\mathrm{cl}}=3`$. One oracle may serve any set of components, and then $N$, $`n_{\mathrm{cl}}`$, $`n_{\mathrm{tr}}`$ and $\varepsilon$, like $m$ and $\varepsilon_0$ below, are maxima over them.

**Extraction.** A *proof record* is what a verifier has seen and hashed. It consists of a set of positions that contains the chain and is closed under taking parents, a recorded pair at each of these positions, and $`f_{R+1}`$. It is *accepted* if each digest equals its parent's slot and the verifier, reading only these positions, accepts. Slots that name unopened positions may hold anything.

Let $z$ be an input at $e_i$ whose walk assigns every chain position below it. From the walk we read a prefix $`\tau_{\Gamma}(z)`$, with a default symbol wherever a needed position is unassigned. The bad set of $z$ is $`B^1(\tau_{\Gamma}(z))`$ if this prefix is defined and the walk is clean. All other bad sets are empty.

The extractor measures $\Gamma$. For each accepted proof record, with the pair $`(x_{*},y_{*})`$ at the top, it outputs $`\mathsf{Ext}(\tau_{\Gamma}(x_{*}),y_{*},f_{R+1})`$. Let $P$ be the probability that some output is not a witness.

**Lemma 8 (extraction).** $P\le\Pr[\mathrm{Bad}]$, for any number of proof records, statements and components.

*Proof.* Recorded pairs are entries. Outside $\mathrm{CL}$ all walks are clean. Going down from $`x_{*}`$, each pair of the proof record is a match, and hence the only one. So the transcript read from $\Gamma$ has the same statement, clear parts, challenges and opened symbols, and it is accepted. The walk from the proof's input $z$ at $e_i$ is part of this walk, so $`\tau_{\Gamma}(z)=\tau_i`$. Since $g_z$ is false, $y_i\notin B^1(\tau_i)$. ∎

#### Limited depth, and slack

Parts (a) to (d) of Theorem 1 now bound $P$, whatever the size of the proof. The size enters when we want to profit from limited depth. A prover can leave holes in its tree, draw the challenge, and then search for inputs that fill the holes. A batch of $k$ queries, spread over $N$ positions, fills each with an amplitude of order $\sqrt{kp/N}$. If these amplitudes all add, the total is $\sqrt{Nkp}$, and the bound's term in $p$ gains a factor $N$. Our proofs have millions of positions.

Most positions, though, lie above only a few symbols. Suppose that each challenge singles out a codeword, and is lucky when the array agrees with that codeword in at least $a$ places. Filling a hole of eight symbols can make it lucky only if the agreement was already $a-8$ or more. So one small hole matters only for challenges that were lucky by a slightly looser standard, and these may still be rare. We make this a hypothesis on the oracle proof, and call it *slack*.

- Every prefix $\tau_i$ has a second set of challenges $B^0(\tau_i)$, of density at most $\varepsilon_0$.
- An input $z$, its value and its list of assigned chain entries determine a split of the tree positions into *strong* and *light*. Chain positions are strong. Class $j$ has at most $m_j$ strong positions, where $m_j$ depends only on the position of $z$, and $m\ge\sum_j(m_j+2)$.
- Suppose that $\Gamma$ and $\Gamma'$ agree on $z$ and on the chain, and that their traces from $z$ differ only at or below one light position. Then $`\Gamma(z)\in B^1(\tau_{\Gamma}(z))`$ implies $`\Gamma'(z)\in B^0(\tau_{\Gamma'}(z))`$.

Every proof has slack trivially, with no light position and $`m=N+2n_{\mathrm{cl}}`$.

**Theorem 2 (one layer).** In a $(T,D,C)$ run, $P$ obeys the bounds of Theorem 1(a)–(d) with $`m_{*}=1`$. With slack as above, we also have $P\le\mathrm{col}(T,D,C;p,0)+\mu$, where

```math
\sqrt{\mu}\le\mathrm{own}(\varepsilon)+\mathrm{lk}(m)+D\sqrt{\kappa n_{\mathrm{tr}}NT}\,R_0+\frac{1}{2}\kappa NT\sqrt{D\bar{T}},\qquad R_0=\mathrm{own}(\varepsilon_0)+\mathrm{lk}(3N).
```

If no position is light, the last two of the four terms are absent. We write $\mathcal{E}(T,D,C)$ for the least of these bounds on $P$.

At $C=0$, and apart from those two terms, the new bound is about

```math
\Big(\sqrt{2DT\varepsilon}+\sqrt{1.5\,mDT^2p}\Big)^2+6DT^2p,
```

so only the strong positions count in full. The third term pays for a change at one light position. That matters only at inputs $z$ that are already lucky by the looser standard, and $R_0^2$ bounds their expected number. It may exceed 1; the gain is that it stands in place of $\bar{T}$, which counts all the entries. The fourth term pays for changes at two or more light positions at once.

*Proof.* By Lemma 8, it remains to bound the open term of Theorem 1(e). We apply batch $r$ in one step $(r,j)$ for each class $j$, lowest class first. Steps above the class of $z$ commute with $g_z$. So fix $z$ of class above $j$, put $G=g_z$, and take a block, which fixes all the cells that the step does not query. Let it query $K_j\le T$ cells, $k_b$ of them at position $b$. The factors of other components commute with $G$.

*Patterns.* The block fixes the names $(b,v_b)$ in class $j$, at most one per position. If $z$ is not an entry, or if two unqueried entries match a name, then $G=0$. For a tree class the block also fixes the chain entries, so either $G=0$ or the split into strong and light is fixed. Apply Lemma 6 to the queried cells at $b$ and the digest $v_b$, and define a projector $Q_b$ as follows.

- If no unqueried entry matches the name, $Q_b=\Omega$, with the patterns of Lemma 6(b).
- If one does, $Q_b=\Omega_0$, with a single pattern.
- If $b$ has no name, $Q_b=1$, with a single pattern.

A clean walk implies $Q=\bigotimes_bQ_b$, and inside $Q$ a tuple of patterns fixes the trace. So $G\le Q$ is a union of tuples, and the state can enter it from outside $Q$ or from inside.

*From outside.* We have $1-Q\le\sum_b(1-Q_b)$. So Lemma 6(a) and (c) and self-adjointness give $\Vert Q\hat{U}(1-Q)\Vert^2\le 2\kappa K_j$.

*From inside.* Write $Q\hat{U}Q=\bigotimes_b(M_b+A_b)$, where $M_b$ keeps the pattern and $A_b$ is the off-pattern part. Both $M_b$ and $M_b+A_b$ are contractions, and $\Vert A_b\Vert\le\theta_b=\sqrt{\kappa k_b}$. Let $`M_{\mathrm{st}}`$ and $`M_{\mathrm{li}}`$ be the products of the $M_b$ over the strong and the light positions. Telescoping once over the strong positions and twice over the light ones gives

```math
Q\hat{U}Q=A+M_{\mathrm{st}}\otimes(M_{\mathrm{li}}+V_1+V_2).
```

- In $A$ some strong position changes, and $`\Vert A\Vert\le\sum_{b\text{ strong}}\theta_b\le\sqrt{\kappa m_jK_j}`$.
- In $`M_{\mathrm{st}}\otimes M_{\mathrm{li}}`$ no pattern changes, so nothing enters $G$.
- In $V_1$ exactly one light position changes: each of its terms is one $A_b$ tensored with the other light $`M_{b'}`$. Its norm is at most $\Theta=\sqrt{\kappa N_jK_j}$.
- In $V_2$ at least two light positions change, and $`\Vert V_2\Vert\le\sum_{b<b'}\theta_b\theta_{b'}\le\Theta^2/2`$.

Slack is what tames $V_1$. Let $g_z^0$ say that $z$ is an entry, that $`\tau_{\Gamma}(z)`$ is defined and that $`\Gamma(z)\in B^0(\tau_{\Gamma}(z))`$, whether or not the walk is clean. Only such states can enter $G$ by one light change, so $`G(M_{\mathrm{st}}\otimes V_1)=G(M_{\mathrm{st}}\otimes V_1)g_z^0`$.

*The sums.* Blocks are orthogonal, and so are the parts of the state inside and outside $Q$. Let $1_z$ say that $z$ is an entry, and let $`\psi_{r,j}`$ be the state before step $(r,j)$. Then the error of that step is at most

```math
\sqrt{\kappa(m_j+2)\langle K_j1_z\rangle}+\sqrt{\kappa N_jT}\,\Vert g_z^0\psi_{r,j}\Vert+\frac{1}{2}\kappa N_j\sqrt{\langle K_j^21_z\rangle},
```

where the last two terms occur only for tree classes. For each of the three terms, we sum over $j$ by Cauchy–Schwarz, square, and sum over $z$, using $\sum_jK_j\le k_r$.

- The batch has not yet touched the classes above $j$, so at most $n_r$ such $z$ are entries. The first term gives $\kappa m\langle k_rn_r\rangle$, and hence $\mathrm{lk}(m)$.
- The second gives $`\kappa n_{\mathrm{tr}}NTR_0^2`$ for each of the $D$ batches, provided that $`\sum_z\Vert g_z^0\psi_{r,j}\Vert^2\le R_0^2`$ at every step.
- The third gives $(\kappa N/2)^2\bar{T}T\langle k_r\rangle$, and Cauchy–Schwarz over the batches gives the theorem's last term.

*The proviso.* The $g_z^0$ are the events of the same link system with other bad sets. So Theorem 1(e) applies to them, and its proof holds for a run stopped before any step. On a block, $g_z^0$ is again a union of tuples of patterns, which now cover the whole space. We use the patterns of Lemma 6(d) where no unqueried entry matches the name, $\Omega_0$ and $1-\Omega_0$ where exactly one does, and a single pattern elsewhere. By Lemma 6(d) and (a), each off-pattern part has squared norm at most $3\kappa k_b$. Telescoping bounds the squared error by $3\kappa N_j\langle K_j1_z\rangle$, which gives $\mathrm{lk}(3N)$. ∎

**Slack in the design's proof.** The design uses [our binary-field oracle proof](../zero-knowledge/hiding-binary-iop.md). Theorem 4 of [the bounds for one layer and the fold](one-layer-fold-quantum.md) finds slack in it, by raising the threshold of agreement by $s$ symbols in each round of its proximity test. The strong tree positions are mainly the opened paths and the nodes above more than $s$ leaves of the tree under test. This gives $m\approx 2^{14}$ at a cost of 0.15 to 1.13 bits of $\varepsilon$, and the protocol does not change.

That theorem rests on the oracle proof's lemmas and root counts, which cover the wider formats too (its Section 3.5), and on [the theorem on correlated agreement](../short-proofs/johnson-correlated-agreement.md). In Section F, only the parameter set PD uses slack.

### C.3 Full walks

The verifier of a fold recomputes every hash in its walk, so there are no holes to allow for. We need call a challenge lucky only when every name in its walk is resolved, and that lets us do without slack.

Start from such a full walk and run a batch backward. If the walk no longer holds, there is a first name at which it fails. States in which different names are the first to be unresolved are orthogonal, so these errors add in squares. The length of the walk enters only through a correction, for the case that a name passes from one match to another.

**Theorem 3 (full walks).** Take a link system in which values equal digests, every walk has at most $L_w$ names, and the bad set is empty unless every name has exactly one match. Then in a $(T,D,C)$ run, $\Pr[\mathrm{Bad}]\le\mathrm{col}(T,D,C;p,0)+\mu$, where

```math
\sqrt{\mu}\le\mathrm{own}(\varepsilon)+\Big(1+\sqrt{L_wm_{*}Tp}\Big)\,\mathrm{lk}(3m_{*}).
```

*Proof.* Use Theorem 1(d) and (e), with the parts $`\{x\ne z\}`$ and $`\{z\}`$. Take a block of the first step, with $k$ queried cells and a fixed value at $z$, and put $G=g_z$. We bound the adjoint of the error, that is, $(1-G)\hat{U}\psi$ for a unit vector $\psi$ in $G$.

For a list $\varrho$ of inputs, let $`W_{\varrho}`$ say that the first $\vert\varrho\vert$ names resolve uniquely to $\varrho$. The list fixes the next name, if there is one. Let $`k_{\varrho}`$ count the queried cells at that name's tag, let $R_x$ say that it resolves uniquely to $x$, and put $`\Phi_{\varrho}=\sum_xR_x`$. A complete list $\pi$ fixes the trace, since the values are the named digests. So $`W_{\pi}`$ lies inside $G$ or is disjoint from it, and $`\psi=\sum_{\pi}\psi_{\pi}`$ with $`\psi_{\pi}=W_{\pi}\psi`$.

Split $`\hat{U}\psi_{\pi}`$ according to the longest prefix $\varrho$ of $\pi$ that still holds. The part with $\varrho=\pi$ lies in $G$. In the others, the next name has either become unresolved or passed to another match. Collecting terms,

```math
(1-G)\hat{U}\psi=(1-G)\sum_{\varrho}W_{\varrho}\Big((1-\Phi_{\varrho})\hat{U}\Phi_{\varrho}+\sum_{x'\ne x}R_{x'}\hat{U}R_x\Big)W_{\varrho}\psi.
```

If no unqueried entry matches the name, Lemma 6(d) bounds the two operators in the bracket by $`\sqrt{3\kappa k_{\varrho}}`$ and $`3k_{\varrho}p`$. If one does, then $`\Phi_{\varrho}=\Omega_0`$, so Lemma 6(a) bounds the first and the second is 0. If two do, both are 0. Along one list $\pi$, a queried cell is counted for at most $`m_{*}`$ proper prefixes, so $`\sum_{\varrho<\pi}k_{\varrho}\le m_{*}k`$.

The predicates $`W_{\varrho}(1-\Phi_{\varrho})`$ are disjoint. So the first operators together contribute a squared norm of at most

```math
3\kappa\sum_{\varrho}k_{\varrho}\Vert W_{\varrho}\psi\Vert^2=3\kappa\sum_{\pi}\Vert\psi_{\pi}\Vert^2\sum_{\varrho<\pi}k_{\varrho}\le 3\kappa m_{*}k.
```

For the second operators, the $`W_{\varrho}`$ of equal length are disjoint. Cauchy–Schwarz over the lengths bounds their norm by $`3\sqrt{L_w}\,m_{*}kp\le\sqrt{L_wm_{*}kp}\sqrt{3\kappa m_{*}k}`$. Finally, the first step acts on the state before batch $r$, in which at most $n_r$ inputs $z$ are entries, so summing over $z$ and $r$ gives the link term. ∎

## D. The tower

A transaction is made of *parts*, and a wallet proves each part separately. A merge proof verifies up to 16 proofs and hashes what they cover into a binary tree. A proof together with the root of that tree is a *stamp*. Merges stack into a *tower*, of which a validator need see only the top. In a block, that is the *block proof*.

Suppose that a stamp of level 2 covers some part. If the hash calls of level 2 were a random oracle, Theorem 2 would extract the stamp's children. We keep the one child that lies on the path to our part, say a stamp of level 1. Then we idealize level 1 instead and extract a wallet proof, and a third extraction gives the part's witness. We hold only one stamp per part at any time, and one measurement serves all the stamps of a level. So the errors add over the levels, rather than over the proofs.

### D.1 Objects

#### Hash calls

Proofs and the ledger's trees are hashed with one compression function $F(\mathsf{cv},\text{block},\text{counter},\text{length},\text{flags})$, where $\mathsf{cv}$ is the chaining value. With 256-bit digests it is BLAKE3's. For wider digests, our results concern an ideal $F$ whose chaining value is as wide as a digest and whose message block holds two digests. A longer output alone would not do, since with a 256-bit chaining value Lemma 9 gives only $p=2^{-256}$.

The counter serves as a *tweak*, a label that says what a call is for. Four of its bits name a *family*, so families are disjoint sets of inputs. We cut each output to the digest length of its family, and leave out the other bits by (M1). Each use of the hash, or *domain*, has a constant $`K_{\mathrm{dom}}`$. These constants are the outputs of different calls, with counter 0 and with flags that are used nowhere else. An *evaluation* is one of four kinds.

- $`H_{\mathrm{dom}}(x)`$ iterates $F$ from $`\mathsf{cv}=K_{\mathrm{dom}}`$ with counter 0. It sets a start flag on the first message block and end flags on the last. The domain fixes the length of $x$, which is never 16 bytes.
- $`\mathrm{PRF}_k(x)`$ is one call with $\mathsf{cv}=k$, counter 0, length 16 and all these flags.
- $h_t(k;m)$ is one call with the *key* $\mathsf{cv}=k$, a full message block $m$, a tweak $t\ne 0$ and all these flags.
- A *chain* iterates $h$ from the key $`K_{\mathrm{dom}}`$, with the tweaks $(\mathrm{dom},i,\text{last})$. Its first message block fixes its length, and it pads with zeros. The hashes $`H_{\mathrm{stmt}}`$ and $`H_{\mathrm{agg}}`$ below, and $E$ in Section E, are of this kind.

The *ledger families* are those of counter 0, of the ledger's trees and of these chains. In them, a single $h_t$ counts as an evaluation only for a tree's tweak, and a chain's tweaks occur only in whole chains. All the tweaked calls in the validators' structures of Section E count as tree calls, including each of the seven steps that hash a "cover" there. With this layout, a collision between two such evaluations yields one between two calls.

**Lemma 9 (collisions).** Take any set of evaluations in the ledger families. Suppose that no two different calls made for them and for the $`K_{\mathrm{dom}}`$ have equal outputs. Then evaluations with equal outputs have the same kind, the same domain, key or tweak, and the same input.

*Proof.* The last calls coincide, and their counter, length and flags fix the kind. For $\mathrm{PRF}$ and for tree nodes, that is all. For $H$, either both calls carry the start flag, and $`\mathsf{cv}=K_{\mathrm{dom}}`$ gives the domain, or both chaining values are outputs of earlier calls, and we recurse. For chains we recurse through $i$ down to the first message block, which fixes the length. ∎

#### Circuits and stamps

**The registry.** A fixed table lists the circuits. It gives each circuit number $\mathsf{id}$ its allowed levels and a *geometry*, which is a shape of proof. A geometry serves either wallet proofs, at level 0, or merge proofs, at levels 1 to 14. For a merge circuit the table also gives the geometry of the children and their number $`k\in\{1,2,8,16\}`$. The function $`M:\{0,1\}^{n_M}\to\mathbb{F}`$ lists the matrices of all the circuits, over a field of characteristic 2, and $\mathsf{reg}$ is a digest of the table and $M$.

Proofs and folds have a family each. A proof call's tweak holds its level, geometry, position and output block, and $`P_{\ell}`$ is the set of proof calls with level $\ell$. A fold call's tweak holds $\mathsf{id}$ and a call number. The specification adds a registry number to both, to allow for later tables. We omit it, since it only adds components, provided that all registries are fixed before the oracle and that no code (registry, level, geometry) or (registry, $\mathsf{id}$) is reused for another shape. With several registries, each stamp names one, a merge has that of its children, and $\mathsf{reg}$ and $M$ below are those of the registry named.

**Claims.** A *claim* is a pair $(w,y)$ with $`w:\{0,1\}^{n_M}\to\mathbb{F}`$, and it is true if $\sum_aM(a)w(a)=y$. An *accumulator* $\mathsf{acc}=(r,y)$ is the particular claim $\tilde{M}(r)=y$, where the tilde marks the multilinear extension.

**The verifier.** Let $V(\mathsf{reg}',\mathsf{id},\ell,X,\pi,v_1,v_2)$ be the verifier of Section C.2 for a proof $\pi$ of a statement $X$, in the component given by $\ell$ and the geometry. We call the hashes on its chain *transcript calls*. The first has the key $\mathsf{reg}'$ and the data $(1,X,\mathsf{id},\ell,0)$, and the last gives a digest $\mathsf{st}$. The verifier needs two values of the matrices, which it takes as *hints* $v_1$ and $v_2$, and its calls do not depend on them. It thus leaves two claims $(w_1,v_1)$ and $(w_2,v_2)$, where the $w_i$ are fixed by $\mathsf{id}$ and by prefixes of the transcript's digests.

**Stamps.** A stamp is $\sigma=(\mathsf{id},\ell,\mathsf{root},\mathsf{acc},\pi)$. At level 0 it has no $\mathsf{acc}$, and its statement is $X=\mathsf{root}$. Otherwise $`X=H_{\mathrm{agg}}([\mathsf{id},\ell],\mathsf{reg},\mathsf{root},\mathsf{acc})`$. It is accepted, written $\mathrm{Acc}(\sigma)$, if $(\mathsf{id},\ell)$ is in the table, $V$ accepts with $\mathsf{reg}$ and the true hints, and $\mathsf{acc}$ is true.

The tree under a stamp's root is hashed with $`H_{\mathrm{sn}}`$. A *path* lists siblings and their sides, and $\mathrm{up}(\mathsf{path},d)$ is the result of hashing a digest $d$ upward along it.

**The fold.** Each child of a merge leaves the two claims for its hints, and its accumulator if it has one. These are the fold's input claims $(w_j,y_j)$, for $`j<N_c\le 64`$. The fold takes a random combination of them and reduces it by a sumcheck to one accumulator. Its challenges come from iterating $h$ on the circuit's fold tweaks, starting from the key $\mathsf{reg}$.

1. For each child $`i<k`$, call $i$ absorbs $`(\mathsf{st}_i,\mathsf{id}_i,\ell_i,v_{1,i})`$. Further calls absorb all the $`v_{2,i}`$, and a prefix of the last digest is the challenge $\nu_0\in\mathbb{F}$. The combined claim is $(W,c)$, with $W=\sum_j\nu_0^jw_j$ and $c=\sum_j\nu_0^jy_j$.
2. In each round $`b<n_M`$, one call absorbs the constant and leading coefficients $(u_0,u_2)$ of a quadratic, and its digest gives the challenge $r_b$. The quadratic must sum to $c$ over $`\{0,1\}`$, which fixes its middle coefficient. The new $c$ is its value $u_0+r_b(c+u_2)+r_b^2u_2$.
3. The prover gives a $`y_{*}`$ with $`y_{*}\tilde{W}(r)=c`$, and the output is the accumulator $`(r,y_{*})`$.

An *opened fold* holds what we need to replay this outside any proof. It gives $\mathsf{id}$, the round messages and $`y_{*}`$, and for each child $`(\mathsf{id}_i,\ell_i,\mathsf{root}_i,\mathsf{acc}_i)`$, the hints and the message blocks of the transcript calls. The fold verifier $\mathrm{FV}$ looks up $k$ for $\mathsf{id}$ and checks that each $`(\mathsf{id}_i,\ell_i)`$ is in the table, with any geometry. It then recomputes the children's statements, transcripts and claims, and runs the fold. It returns the output or rejects.

**Witnesses.** In both of the following relations, every hash is the concrete $F$. A *merge witness* for $(\mathsf{id},X,\ell)$ holds $\mathsf{reg}'$, $\mathsf{root}'$, $\mathsf{acc}'$, the children's stamps $\sigma_i$ with hints, and the fold's messages. It must meet these conditions, with $\mathsf{reg}'$ in place of $\mathsf{reg}$ throughout:

- $`X=H_{\mathrm{agg}}([\mathsf{id},\ell],\mathsf{reg}',\mathsf{root}',\mathsf{acc}')`$;
- each $`(\mathsf{id}_i,\ell_i)`$ is in the table with the children's geometry, $`\ell_i<\ell`$, and $V$ accepts child $i$;
- the fold returns $\mathsf{acc}'$, and $\mathsf{root}'$ is the root of the complete binary tree over the $`\mathsf{root}_i`$.

A *wallet witness* for $(\mathsf{id},X)$ is $(x',\mathsf{wit},s)$, where $(x',\mathsf{wit})$ is in the *inner relation* $R$ of Section E, and either $`X=H_{\mathrm{stmt}}(x')`$ or $`H_{\mathrm{td}}(s)=0`$. The second alternative is the [simulation trapdoor](../../08-zero-knowledge.md) of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), which serves the argument for privacy, as in Lemma 12 of [the page on routed nullifiers](../sets/routed-nullifiers.md). Nobody generates a secret, since the target is a public constant, but whoever found a preimage could forge proofs.

**Breaks.** Even when extraction succeeds, three things could stop the descent, and we call each a *break*: two different evaluations in the ledger families with one output; an $s$ with $`H_{\mathrm{td}}(s)=0`$; and an opened fold with a false input claim and a true output. We will carry breaks down the tower, and pay for them just once, at the bottom.

### D.2 Games, machines and assumptions

#### Games

There is a game $`G_{\ell}`$ for each level, and below them the game given witnesses, $`G_{-1}`$. In each, the attacker talks to a *core* $\mathcal{C}$, a classical interactive program that stands for the honest signing devices, or does nothing. The core uses $F$ only through call instructions, never on the tweaks of proofs, folds or $`H_{\mathrm{agg}}`$, and it sees no stamp. At the end the attacker outputs either a break or a triple $(\mathsf{sk},\mathsf{ev},\mathsf{aux})$.

- The *skeleton* $\mathsf{sk}$ is a blockchain of at most $N_P$ parts, without stamps. The predicate $\mathrm{NV}(\mathsf{sk})$ is what validators check outside the circuits (Section E). From $\mathsf{sk}$ they compute each part's statement $x$ and its digest $`d=H_{\mathrm{stmt}}(x)`$.
- The *evidence* $\mathsf{ev}$ depends on the game. For $\ell\ge 0$, it holds for each part one *item* $(\sigma,\mathsf{path})$, where $\sigma$ has level at most $\ell$, $\mathrm{Acc}(\sigma)$ holds and $\mathsf{root}=\mathrm{up}(\mathsf{path},d)$. For $\ell=-1$, it holds for each part a $\mathsf{wit}$ with $(x,\mathsf{wit})\in R$.
- The data $\mathsf{aux}$ exhibit the *event* $\mathcal{W}$ that we fear, such as the creation of value. This is a predicate of $\mathsf{sk}$, $\mathsf{aux}$ and the core's final state.

The attacker wins with a valid break, or with $\mathrm{NV}$, $\mathcal{W}$ and valid evidence. The game's evaluation of this condition is the *final check*, and the advantage $\mathrm{Adv}$ is the probability of winning. There is one family of games for each event and top level $L$. If $L=0$, opened folds are not breaks.

To see why the event must read the core's final state, take the event to be theft. An attacker could show an unapproved part, then ask for the approval, and only then prove it. If theft were judged when the part is shown, this attacker would win with certainty while stealing nothing.

We idealize the games in two ways. In $`G_{\ell}[O]`$, the check $\mathrm{Acc}$ for stamps of level $\ell$ calls a random oracle $O$ on $`P_{\ell}`$, while $M$, $\mathsf{reg}$, the relations, lower stamps and breaks all keep $F$. In $`G_{-1}[F]`$, every call to $F$ by any party goes to a random oracle, and the table, $M$ and $\mathsf{reg}$ are fixed strings.

In that last game, the core and the final check make at most $C_0$ calls in the ledger families. We divide this cap into three shares, the same in every game. The core refuses to exceed the first. The second is large enough to check any break or $N_P$ witnesses. The third is for the checks that read neither evidence nor a break, and a game is lost if they need more.

#### Machines

Counting queries is no longer enough. In $`G_{\ell}[O]`$, an attacker with unlimited time could find a collision of $F$ by brute force, without a single query. So we count all work, and we choose the class of machines so that an attacker together with its extractor is again in the class.

A *machine* is a classical program with memory that drives qubits. Its next instruction and every width are classical. A *call* maps $(j,x,\eta)$ to $(j,x,\eta\oplus f(x))$, in superposition, where a small classical table chooses $f$ from the 4-bit $j$ and the family and level of $x$. The table can route a call to $F$, to another of the system's hashes, to $O$, to a bank or to nothing.

A *bank* is a private compressed oracle: a random function on the inputs of $h$, with the output blocks of each transcript call merged. A machine may open any number of banks. Closing one takes a time step, at price 0, and yields the measured database $\Gamma$ of Section A as a table. A lookup by tweak and digest has price 1.

The class $\mathcal{X}(T,D,C)$ allows $D$ *time steps*. In a time step, each wire takes part in one call, or in quantum or classical gates of depth at most $d_0$. All this is charged to $T$, at 1 per call and $1/g$ per gate. The other hashes take one unit and one time step per message block. Between time steps, the core answers, and the machine may use classical gates, coin flips and classical calls whose output it copies, at any depth. These are charged to $C$, at the same prices. An attacker that runs against the clock has all its work in $T$, and $C$ is there for honest work and extraction. Our results hold for every $g\ge 2^{13}$ and every $d_0$.

For any oracle of a game, a machine and the core form a run in the sense of Section A. A time step that holds calls is one batch, because its inputs do not depend on its answers, and calls between time steps are recorded queries. A call on one message block is at most one query and some free steps. Where it is routed elsewhere, it queries a fixed input with a response register in uniform superposition, which touches no cell. A hash that is built on $F$ makes one query for each message block, and is charged for each. Banks are purified in the work register.

#### The four assumptions

- **(S1) Correct circuits.** Every geometry is a component of Section C.2 with round error $\varepsilon$. The verifier of its oracle proof requires a first call $(\mathsf{reg};1,X,\mathsf{id},\ell,0)$ with $(\mathsf{id},\ell)$ in the table, and then accepts whenever $V$ does with the true hints. A linear-time decoder maps its witnesses to merge or wallet witnesses. The table, and hence $\mathsf{reg}$, describes each geometry in full: field, rate, queries, grinding and digest width. Last comes the *layout clause*: every challenge that defines a claim is a prefix of output block 0 of a transcript call, and $\mathrm{FV}$ makes fewer than $2^{14}$ calls. In [the design's shapes](../../code/quantum-proofs/one-layer-fold-quantum/shapes.py), each of the 16 children has fewer than 600 transcript calls, which leaves room for the rest.
- **(S2) One instantiation per level.** For $\ell=0,\ldots,L$, every machine of $\mathcal{X}(T,D,C)$ in $`G_{\ell}`$ has a *counterpart*: a machine with the same three budgets whose advantage in $`G_{\ell}[O]`$ is lower by at most $`\delta_{\ell}`$.
- **(S3) One instantiation at the bottom.** The same holds from $`G_{-1}`$ to $`G_{-1}[F]`$, with loss $\delta_F$. This treats [a compression function under freely chosen keys](../systems/hash-modes.md) as a random oracle, here against quantum queries too. The loss $\delta_F$ includes whatever an attacker gains from the block cipher inside $F$ (Section F).
- **(S4) The class.** We assume (S2) and (S3) for machines that have banks at unit price. They are credible only if $g$ and $d_0$ do not exceed the true cost and depth of a call.

The first is a property of the circuits, which could be checked. The next two are the [random-oracle heuristic](../../07-recursion.md), written out.

The words "every machine" need the usual care. Every fixed compressing hash has collisions, by counting, so a short program that prints one exists even if nobody can write it down; [Rogaway](https://eprint.iacr.org/2006/281) discusses this dilemma. We therefore mean every program that someone exhibits, with the work behind its constants charged to $T$, and we ask the same of its counterpart: whoever exhibits the machine can exhibit that too. Lemma 11 below is an explicit program, so the descent stays among such machines. Alternatively, one may take a keyed family of hashes, whose key each game draws at its start, after any advice is fixed.

#### From a real ledger to the top game

A *validator of type $L$* accepts a blockchain only if $\mathrm{NV}$ holds and each part has a stamp of level at most $L$. It checks $\mathrm{Acc}$ itself, and recomputes the stamp's root from a pruned tree with the part's $d$ at a leaf. In [the specification](../systems/registry-specification.md), a validator that checks all stamps has $L=10$. One that skips the stamps of past ranges of blocks, and checks only the level-14 stamps that cover them (rule C7), has $L=14$. It still checks $\mathrm{NV}$ on those blocks, and paths concatenate. One that saw an accepted wallet proof for every part in history has $L=0$.

**Lemma 10 (real runs).** Let $A_0\in\mathcal{X}(T,D,C')$ interact with the core and with honest wallets, provers, miners and validators. Their work, together with that of copying one item for each part, is cut off at $C_h$. Say that $\mathcal{W}$ *happens* if $A_0$ stops by naming $\mathsf{aux}$ and a blockchain, within the caps $N_P$ and $C_0$, that a validator of type $L$ has accepted and for which $\mathcal{W}$ holds. The probability of this is at most the advantage in $G_L$ of a machine in $\mathcal{X}(T,D,C'+C_h)$.

*Proof.* Run $A_0$, and run the honest parties between time steps. They are classical and need no extracted witness. At the stop, copy one item per part from the validator's trees. If $\mathcal{W}$ happens, then $\mathrm{NV}$ and $\mathcal{W}$ hold and the items are valid evidence. ∎

The honest wallets run inside that machine, so the lemma also holds if $\mathsf{aux}$ takes in their openings, copied within $C_h$. This is how the event for inflation (Section E.1) sees value that an attacker creates and then withdraws: the event holds once the shielded balance falls below the value of those honest notes for which no identifier has been shown.

To keep honest mining out of $C_h$, we may make it a service of the core, on inputs outside the ledger families.

### D.3 The descent

The descent by one level is folklore, and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursive composition loses essentially no security when the argument can prove statements that call its own oracle and its extractor is straight-line, that is, needs no rewinding. For hash-based recursion they propose a single classical conjecture, that attacks do no better than against an ideal scheme that is not succinct (their Section 2.3), whereas (S2) takes one heuristic step for each level. What we need from the descent is the exact budget of the new attacker: it has the same $T$, one more time step, and some more classical work.

Let $k_V$ bound the calls of $V$, and let $t_X\ge k_V$ bound the classical work per item in the proof below. That work is a run of $V$ with its two hints, at most $N$ lookups for the walk, the extractor and the decoder, the test of one child's three claims on $M$, and the comparisons along the path. Let $`\mathcal{E}_{\ell}`$ be the bound $\mathcal{E}$ of Theorem 2 for the geometries allowed at level $\ell$.

**Lemma 11 (one level).** Assume (S1). For every function $F$ and every $A'\in\mathcal{X}(T,D,C)$ in $`G_{\ell}[O]`$, there is an explicit $A''\in\mathcal{X}(T,D+1,C+N_Pt_X)$ in $`G_{\ell-1}`$ with

```math
\mathrm{Adv}(A')\le\mathrm{Adv}(A'')+\mathcal{E}_{\ell}(T,D,C+N_Pk_V).
```

*Proof.* The machine $A''$ runs $A'$ with $O$ routed to a new bank, and relays its messages to the core. It passes on any break, $\mathsf{sk}$, $\mathsf{aux}$ and the items of lower level. It runs $V$ on the items of level $\ell$ by classical calls, and closes the bank. Until then the state is that of $`G_{\ell}[O]`$, since nothing else in the game reads $O$. This is a $(T,D,C+N_Pk_V)$ run for $O$, and $M$ and the relation are fixed before $O$. So by Theorem 2 and (S1), except with probability $`\mathcal{E}_{\ell}`$, every accepted item yields a decoded witness. Below, whenever two evaluations with one output differ, $A''$ outputs them as a break, so we may suppose them equal.

Let $\ell\ge 1$. The stamp and the witness give inputs of $`H_{\mathrm{agg}}`$ for the same $X$, so $(\mathsf{reg}',\mathsf{root}',\mathsf{acc}')=(\mathsf{reg},\mathsf{root},\mathsf{acc})$. The witness's tree has depth $a=\log k$; let the item's path have length $b$. Follow the path down from the root. At each depth below $\min(a,b)$, the path and the tree give inputs of $`H_{\mathrm{sn}}`$ for one value, so they agree. If $`b<a`$, then $`d=H_{\mathrm{stmt}}(x)`$ is also an output of $`H_{\mathrm{sn}}`$, which is a break. Otherwise we reach a child $i$ with $`\mathsf{root}_i=\mathrm{up}(\mathsf{path}',d)`$, where $\mathsf{path}'$ is the rest of the path.

Evaluate that child's claims on $M$. If one is false, the witness contains an opened fold with a false input that returns the true $\mathsf{acc}$, and this is a break. Otherwise $\mathrm{Acc}(\sigma_i)$ holds under $F$, and $`\ell_i<\ell`$. So $(\sigma_i,\mathsf{path}')$ is an item of $`G_{\ell-1}`$, and it replaces the old one.

Let $\ell=0$. If $`H_{\mathrm{td}}(s)=0`$, output $s$. Otherwise $`\mathsf{root}=H_{\mathrm{stmt}}(x')`$. If the path is not empty, this is also an output of $`H_{\mathrm{sn}}`$, which is a break. If it is empty, then $x'=x$, and $\mathsf{wit}$ is the part's witness. ∎

The reduction does not rewind, program the oracle or simulate a proof, and its breaks are classical strings. So where it needs a hash to bind, collision resistance is enough. We do not need [Unruh's](https://eprint.iacr.org/2015/361) stronger property of *collapsing*, which concerns superpositions of preimages.

**Theorem 4 (the tower).** Let $A\in\mathcal{X}(T,D,C)$ play $G_L$, and put $`C_{*}=C+(L+1)N_Pt_X`$ and $`D_{*}=D+L+1`$. Assume (S1), and assume (S2) and (S3) at the budgets met on the way from $(T,D,C)$ to $`(T,D_{*},C_{*})`$. Then some $`A_F\in\mathcal{X}(T,D_{*},C_{*})`$ has

```math
\mathrm{Adv}_{G_L}(A)\le\sum_{\ell=0}^L\big(\mathcal{E}_{\ell}(T,D_{*},C_{*})+\delta_{\ell}\big)+\delta_F+\mathrm{Adv}_{G_{-1}[F]}(A_F).
```

*Proof.* For $\ell=L,\ldots,0$, pass to a counterpart and apply Lemma 11. A run within one budget is within every larger one. Then apply (S3). ∎

Every allowed level counts, whether or not honest provers use it. Each is charged the full $T$, since a counterpart may spend its whole budget on its own level.

#### The fold's error

In the bottom game no proof remains, and a bad fold is an ordinary Fiat–Shamir forgery against a sumcheck. The fold absorbs only a digest of each child's transcript, so its walk has to go through that transcript, and the statement under it, to find the claims.

**Lemma 12 (the fold).** Assume the layout clause of (S1). A machine of $\mathcal{X}(T,D,C)$ in $`G_{-1}[F]`$ outputs an opened fold that is a break with probability at most $`\mathcal{E}_f`$. This is the least of the bounds of Theorems 1 and 3 at $(T,D,C+2^{14})$, with $\varepsilon=63/\vert\mathbb{F}\vert$, $`m_{*}=16`$, $L_w=2^{14}$, and $p$ the largest density of a digest.

*Proof.* Keep the tweaks that some run of $\mathrm{FV}$ uses: those of the fold, of output block 0 of the transcript calls, and of $`H_{\mathrm{agg}}`$. Leave out the rest, and all output bits beyond the digest, as every challenge that defines a claim is a prefix of a digest. The core calls no kept tweak, and $M$, $\mathsf{reg}$ and $`K_{\mathrm{agg}}`$ are constants.

*The links.* The tags are the tweaks. We rank $`H_{\mathrm{agg}}`$ below the transcripts and the transcripts below the fold, and then by call number. In each chain, the key of every call but the first names the previous call. If $`(\mathsf{id}_i,\ell_i)`$ is in the table, then in fold call $`i<k`$ the field $`\mathsf{st}_i`$ names the last transcript call for level $\ell_i$ and the geometry of $`\mathsf{id}_i`$. In a first transcript call above level 0, the field $X$ names the last call of $`H_{\mathrm{agg}}`$. So a walk has at most one name per child at any tag. It has no more names than $\mathrm{FV}$ makes calls on an opened fold with the same circuits and levels, and hence fewer than $2^{14}$.

*The bad sets.* Take a fold call that yields a challenge. If its trace is fully resolved, every $`(\mathsf{id}_i,\ell_i)`$ in it is in the table, and the first calls carry the keys and constants that $\mathrm{FV}$ uses, then the call and its trace fix all the claims, messages and earlier challenges. All other bad sets are empty. If some claim is false, the bad values of $\nu_0$ are the roots of

```math
\sum_j\nu_0^j\Big(y_j+\sum_aM(a)w_j(a)\Big),
```

of which there are at most $N_c-1\le 63$. Let $S_b$ be the sum of $\tilde{M}\tilde{W}$ over the variables that are unbound after $b$ rounds. The bad values of $r_b$ are those with $c\ne S_b$ before the round and $`c=S_{b+1}`$ after it. The sent and the true polynomial have degree at most 2, and they sum to $c$ and $S_b$ over $`\{0,1\}`$. So they differ, and agree on at most 2 values.

The calls of $\mathrm{FV}$ are recorded, so outside $\mathrm{Bad}$ each walk retraces them and no challenge is bad. A false input claim then leaves $`c\ne S_{n_M}=\tilde{M}(r)\tilde{W}(r)`$ at the end, and hence $`y_{*}\ne\tilde{M}(r)`$. ∎

#### What (S2) asserts

The security that we want to conclude implies (S2) in turn. Suppose that no machine wins $G_L$ with probability above $\delta$ at the largest budget. The same then holds for every $`G_{\ell}`$ with $\ell\ge 0$, whose items are items of $G_L$, and the machine that does nothing is a counterpart with loss $\delta$. So, given a bound on the bottom game, (S2) is equivalent to the conclusion up to the terms of Theorem 4.

What the descent adds is Lemma 11. An attack that treats $`P_{\ell}`$ as a black box has an obvious counterpart, which reroutes its calls. For such an attack (S2) is the heuristic in its plain form, that calls to $F$ are no more useful than calls to a random function, and the lemma turns it into an attack one level down. But the new attack need not treat $`P_{\ell-1}`$ as a black box. Even an honest prover of level $\ell$ inside it runs a circuit that checks its children under $F$. So only for $L=0$ is there a class of attacks that the plain form of the heuristic excludes.

Even there, (S3) is not a rerouting, since a wallet prover inside the machine evaluates $F$ in its circuit. For the events of Theorem 5(a), though, (S3) only puts a price on a collision or a preimage. Lemmas 9 and 13 hold for every $F$, so under (T1) and (T2) of Section E a machine that wins $`G_{-1}`$ at $L=0$, run with the core and the final check, prints two different calls in the ledger families with one output, or an $s$ with $`H_{\mathrm{td}}(s)=0`$.

One oracle for all the levels is no way out, since it would sit inside the relations. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that no succinct argument in the random-oracle model covers all relations that call the oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that the heuristic can fail for a circuit that computes its own challenge hash, in an argument based on GKR.

#### What a bank costs

A real machine would have to build its banks from gates, and [the quantum tower theorem](tower-quantum-theorem.md) prices this in its Lemmas 1, 6 and 7 and Theorem 5. (Its banks have a cell for each output block. That makes no difference to $A''$, which reads the transcript's values from its own calls.) Its figures at 256 bits take $g=2^{15}$ gates for a call. To this, each level's bank adds 5,186 gates per call with an associative quantum memory, which is addressed by the whole input, and $2^{22.2}$ to $2^{22.7}$ with quantum RAM. With neither, it takes of order $nT^2$ gates in all, and that is necessary for a simulator that fixes its memory accesses before each query.

These costs compound, since each level's extractor is part of the next level's attacker. Without associative memory, just one of that page's bounds survives at 256 bits and $2^{40}$ parts: supply integrity at $L=0$, with quantum RAM. With that page's assumptions and constants, it reaches 1 at $T=2^{64.7}$, and stays above $2^{-10}$ for every $T$. Whether another argument can do better is open.

## E. The ledger

In Zerocash, a spend shows the note's nullifier, and validators keep every nullifier forever. The registry design lets them [forget old ones](../../05-sets.md), building on [routed nullifiers](../sets/routed-nullifiers.md). Time is divided into epochs, and epochs are grouped into eras. A note has a pseudorandom *identifier* for each era, and a spend shows the current one, together with the next if the era is about to end. Validators check a spend only against a *window* of recent identifiers, and refuse a repeat. Older spends are filed in sorted Merkle trees, the *tiles*, under lookup keys derived from what they showed. The largest tile spans an era, so to build it validators also keep one era of spends.

A spender must prove that its note is absent from tiles that reach from the note's creation to the window. In each tile it opens two neighboring keys, between which its own would fall. So an earlier spend of the same note is either in a tile, where it spoils this proof, or in the window, where the validators see the repeat.

Suppose that we are given witnesses, that the tiles are built correctly and that no two calls collide. Then no note is spent twice and the books balance, by an argument with no probability in it (Lemma 13). So to create value, a quantum attacker must find a collision or another break. Theorem 5 bounds this by Lemmas 4 and 12, and also treats burning and blocking.

We restate the rules that the proofs use from Sections 2 to 7 of [the specification](../systems/registry-specification.md), in the form where validators build the tiles themselves and signatures are checked inside the wallet proof. Tile keys are full digests, and conflicts are judged on identifiers alone. The rules and range checks that we omit only reject more. That is safe everywhere except in Theorem 5(d), which shows that a note can be spent. The witnesses built there also pass two omitted range checks: neither the note's creation nor the start of a proof of absence is later than the epoch that the proof is made for ($s_0,c\le e$ in the notation below).

We take the numeric constants and the table of eras to be the same along the chain, and fixed before the oracle. The specification adds eras over time, but only Theorem 5(c) reads their table inside a bound on a probability. Every hashed integer except the public amount $\mathsf{pub}$ is one unsigned 64-bit word, and negative heights are read as 0. The ledger's digests have $n_a$ bits, and $p_a=2^{-n_a}$.

### E.1 Definitions

Letters are local to Section E. In particular, $t$ and $h$ are now heights of blocks.

#### Time

Block $t$ lies in the *epoch* $e(t)=\lfloor t/E_b\rfloor$, where $E_b=4096$. A proof sees the chain as of a recent block, its *anchor*, which stays usable for $G_a=512$ blocks. An epoch can go into tiles a little after it ends: at height $t$, this is so for the epochs below

```math
U(t)=\lfloor\max(0,t-1536)/E_b\rfloor.
```

Wallets are given a further $D_s=2048$ blocks before they must prove absence from such an epoch.

The *eras* $j=0,1,\ldots$ are consecutive intervals of 3 to 126 epochs. The last epochs of each are *bridged*, and in era $j=[a,b)$ the first of these is $`\mathsf{br}_j\in[a,b-3]`$. The *nodes* of an era are the intervals that get tiles. The *era node* spans the whole era. The others are *inner*, and they include one for each single epoch. An era has at most 182 nodes. The longest allowed era has that many, namely 125 nested intervals, 56 added single epochs and the era node, and [the other shapes have fewer](../../code/quantum-proofs/quantum-layer-ledger-bounds/tiles/slots.py).

A *PRF word* is a 16-byte input of $\mathrm{PRF}$. There are five types: identifier, node, pad, checkpoint and dummy. Words of different types are distinct, and each word determines its fields. An inner node has a PRF word, which names its era, and one of four *label slots*. The schedule $\mathrm{sched}(y)$ gives, for epoch $y$, one word in each label slot, either a node's word or a pad word.

#### Notes and entries

A note has an asset $\mathsf{ast}$, where 0 is the chain's own coin, and a value $\mathsf{val}$. Its owner has a nullifier key $\mathsf{nk}$, and a policy $\mathsf{pol}$ that says who may sign. The owner's address and the note's commitment are

```math
\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk},\mathsf{pol}),\qquad\mathsf{cm}=H_{\mathrm{cm}}([1,\mathsf{ast},\mathsf{val}],\mathsf{rcm},\mathsf{pk},\mathsf{sp}).
```

Square brackets list 64-bit words, and $\mathsf{rcm}$ is the commitment's randomness. The field $\mathsf{sp}$ may have any value here, and serves only the specification's privacy argument.

Each output of a transaction is a string $o$, usually a commitment. If it appears in block $t$, validators wrap it in a *leaf* $\lambda$, from which the owner derives the *note key* $\mathsf{mk}$:

```math
\lambda=H_{\mathrm{leaf}}(o,[\mathsf{mode},\mathsf{amt},s_0,\mathsf{pos},\ldots],\ldots),\qquad\mathsf{mk}=H_{\mathrm{mk}}(\mathsf{nk},\mathsf{rcm},\lambda).
```

Here $s_0=e(t)$, the position $\mathsf{pos}$ is unique in the chain, and the dots stand for fields that our proofs do not use. An *opening* of $\lambda$ gives all these preimages, with $o=\mathsf{cm}$ and $`\mathsf{val},\mathsf{amt}<2^{51}`$. The public field $\mathsf{amt}$ adjusts what the note is worth, its *effective value*. In the mode *proved* it is a fee, and the effective value is $(\mathsf{ast},\mathsf{val}-\mathsf{amt})$, with $\mathsf{amt}\le\mathsf{val}$. In the mode *mint* it is a miner's reward, and the effective value is $(0,\mathsf{amt})$, with $\mathsf{ast}=\mathsf{val}=0$.

A key $k$ has the *identifier* $`p_j(k)=\mathrm{PRF}_k(\mathrm{id},j)`$ in era $j$, and its *label* for a PRF word is 32 bits of $`\mathrm{PRF}_k`$ of that word. For an epoch $y$ in era $j$, the *ledger entry* $\mathrm{Pub}(k,y)$ consists of $p_j(k)$, the four labels for $\mathrm{sched}(y)$ and, if $`y\ge\mathsf{br}_j`$, also $`p_{j+1}(k)`$. The entry *shows* these one or two identifiers, and two entries *conflict* if they show a common value. The second identifier is there so that spends on either side of an era's end can conflict.

For a node $v$ of era $j$, the lookup key or *tile key* $\mathrm{Key}(k,v)$ is $p_j(k)$ if $v$ is the era node. For an inner node it is $p_j(k)$ with its top 32 bits replaced by the label for $v$. Finally, the *checkpoint string* $`\mathsf{ck}_k(c,\mathsf{ctr})`$ is $`\mathrm{PRF}_k`$ of a checkpoint word, which holds an epoch $`c<2^{32}`$ and a counter. It will stand for the claim that the note was unspent before epoch $c$.

#### The validators' trees

The *forest* is a ternary Merkle tree of fixed depth over all the leaves. Each of its nodes is one tweaked call, with the node's height in the tweak, and the empty leaf is $`Z_0=H_{\mathrm{empty}}()`$. The trees below are hashed in the same way, and each kind of node has tweaks of its own.

An entry is *filed* at the epoch of its anchor. The *tile* $(v,I)$, for a node $v$ and an interval $I$ of epochs, takes one key from each entry filed in $I$. This is the entry's first identifier, with the top bits replaced by its label in the slot of $v$ if $v$ is inner. The $N$ keys are sorted and padded at both ends:

```math
\kappa_0=0\le\kappa_1\le\ldots\le\kappa_N,\qquad\kappa_i=1^{n_a}\text{ for }i>N.
```

They go under a ternary tree of fixed depth $\Delta$, where $`N<2\cdot 3^{\Delta}`$. For $`i<3^{\Delta}`$, *tile leaf* $i$ is the tweaked call on $`(\kappa_{2i};\kappa_{2i+1},\kappa_{2i+2})`$. Any two neighboring keys thus share a tile leaf, and one Merkle path shows that nothing lies between them.

A tile's *record* is its root, the PRF words that define $\mathrm{Key}(\cdot,v)$, and the start and end of $I$, both below $2^{24}$. A *null record* has the start $2^{63}$. A *cover* chains seven records, starting from $Z_0$, by calls with the record's number in the tweak. Covers are appended to a ternary tree with empty leaf $Z_0$, and a tile is *listed* once a cover with its record has been appended.

#### The listing facts

A consensus rule decides which tiles are listed and when. It also sets a *frontier* $f_0(h)$, an epoch up to which a spender with anchor $h$ must prove absence. The theorems use this rule only through four facts, which they take as hypotheses. The first two keep the ledger safe, and the last two let an owner spend.

- **(T1)** A tile $(v,I)$ listed at height $t_0$ is computed by the validators from all the entries filed in $I$, and the caps on blocks keep all trees within capacity. Every $y\in I$ has $(y+1)E_b+G_a\le t_0$ and lies in the era of $v$ (the *era clause*). If $v$ is inner, its word is in its label slot of $\mathrm{sched}(y)$ (the *slot clause*).
- **(T2)** The frontier $f_0$ is nondecreasing, and $f_0(h)\le U(h-D_s)$.
- **(T3)** For every $`y<U(h)`$, a tile with $`I=\{y\}`$ is listed by height $h$.
- **(T4)** For every era $[a,b)$, the tile of the era node over $[a,b)$ is listed by the first height $t_b$ with $U(t_b)=b$.

A spender must also reach the previous era's bridge, since an entry from before it shows no current identifier. So the epoch to reach is $`f(h)=\max(f_0(h),\mathsf{br}_{j-1})`$ when $e(h)$ lies in an era $j>0$, and $f(h)=f_0(h)$ in era 0.

The design's *listing rule* is C6 of [the specification](../systems/registry-specification.md#listing-tiles). Validators keep a list of tiles that covers the epochs below some $\mathsf{end}\le U$ without gaps or overlaps, and $f_0(h)$ is the value of $\mathsf{end}$ after block $h-D_s$. After each block, step (i) of the rule lets the tile of a node that is *ready*, that is, due and built, replace the tiles inside it or extend the list. Step (ii) adds shorter tiles if $\mathsf{end}$ lags behind $U$. Validators then append a cover for each run of seven consecutive tiles with a new member and, if $U$ grew, one for the last seven single epochs. A list of one to six tiles counts as one run, filled up with null records.

**Lemma (listing).** Let validators build every tile themselves (the specification's $`S_{\mathrm{nat}}`$ is at least the length of every era), and let blocks obey the specification's caps (rule C1c). Then the listing rule meets (T1) to (T4) on every chain of at most 318,864 epochs, or about 3,100 years.

*Proof.* Facts (T1) and (T2) are Lemma L of [the tower theorem](../recursion/tower-theorem.md), where the limit on the chain's length keeps the trees within capacity.

For (T3), $U$ grows by at most 1 per block. When it grows to $y+1$, the cover of single epochs that is appended holds the tile for $`\{y\}`$.

For (T4), leave aside the added single epochs. Exactly one of the other nodes ends at each $y+1$, and we call it $\mathrm{cl}(y)$ (Lemma 1(e) of [the page on routed nullifiers](../sets/routed-nullifiers.md)). Two such nodes are nested or disjoint. This follows by induction on the schedule, in which a segment's top node contains its left part and is disjoint from its right part, and an era node contains its era. Call the list *canonical* if each tile that ends at $y+1$ spans the whole of $\mathrm{cl}(y)$. We show that after each block the list is canonical and $\mathsf{end}=U$, as it is at genesis.

Suppose that this holds before a block. Every node that ends at or below $U$ is ready, since validators build all the tiles. A node that ends at the end of a tile in the list spans just that tile, so step (i) passes it over. Step (i) takes only nodes that end at the end of a tile or above $\mathsf{end}$, and step (ii) needs $`\mathsf{end}<U`$. So if $U$ does not grow, nothing changes. If $U$ grows from $y$ to $y+1$, the only other candidate is $\mathrm{cl}(y)$. Its start is 0 or the end of a tile. Otherwise that start would lie strictly inside a tile that ends at or below $y$, and the tile's node and $\mathrm{cl}(y)$ would overlap without being nested. The node lies inside no tile, and the list is canonical, so step (i) puts the tile of $\mathrm{cl}(y)$ in place of all the tiles above its start. The list is again canonical, with $\mathsf{end}=U$, and the rule stops.

At the height $t_b$ the new tile is that of $\mathrm{cl}(b-1)$, the era node, and a cover that holds it is appended. ∎

If outside builders made the era tiles, (T4) would need their proofs of correctness to arrive in time.

#### The inner relation

An input proves absence by moving a pointer forward through the epochs. Say that a note was created in epoch 1, that the frontier is 5, and that tiles for $[0,3)$ and $[3,5)$ are listed. The pointer starts at 1. Showing that the first tile lacks the note's key moves it to 3, and the second tile moves it to 5, where the note can be spent. One input slot has room for seven tiles. If that is not enough, the slot ends in a *checkpoint*, from which another slot resumes.

A transaction may have several parts, and each can pass two things to the next. A *port* passes a checkpoint string, and a *link* is a commitment to value that is carried over.

The fee is paid on a *ladder*, so that it can be raised without a new approval. The payer approves a level $\mathsf{top}\le 8$, and hashes a secret $`w_{\mathsf{top}}`$ down to $w_0$. Revealing $w_i$ then pays $\mathrm{fee}(i)=F_0\vartheta_i$, for a base fee $F_0\ge 0$ and constants $`0<\vartheta_0<\ldots<\vartheta_8`$.

The statement $x$ of a part with anchor $h$ holds:

- what it sees of the chain: $e=e(h)$, $f=f(h)$, $\mathrm{sched}(e)$, and the roots of the forest and the covers after block $h$;
- one entry for each input slot, the output strings $o_l$, and the values of its links and ports;
- $F_0$, $w_0$, and the integer $\mathsf{pub}$, which is the value that leaves the shielded pool apart from the fee;
- its shape and flags, its index, its expiry and the signature hash.

Each input slot $l$ is a *spend*, a *checkpoint* or a *dummy*, and we call the first two kinds *real*. The relation $R$ has eight rules.

- **(R1) Opening.** A real slot opens some leaf $\lambda$ and computes its $\mathsf{mk}$.
- **(R2) Source.** A real slot takes its starting epoch $c$ from one of four sources.
  - *Root:* a path leads from $\lambda$ to the forest's root, and $c=s_0$.
  - *Checkpoint leaf:* a path leads to that root from a leaf $`H_{\mathrm{leaf}}(\mathsf{ck}_{\mathsf{mk}}(c,\mathsf{ctr}),[\text{proved},0,\ldots],\ldots)`$.
  - *Previous slot:* slot $l-1$ is a checkpoint with the same $\mathsf{mk}$, and $c$ is the epoch $`c'_{l-1}`$ at which it stopped.
  - *Port:* $l=0$, and the incoming port is present and equals $`\mathsf{ck}_{\mathsf{mk}}(c,\mathsf{ctr})`$.
- **(R3) Absence.** The pointer starts at $`z_0=c<2^{32}`$. Each of a cover's seven records is either skipped, so that $`z_i=z_{i-1}`$, or used. A used record starts at or below $`z_{i-1}`$, and $z_i$ is its end. The key $\kappa$ is computed from $\mathsf{mk}$ and the record's words, and a tile leaf with adjacent keys $`\kappa'<\kappa<\kappa''`$ has a path of depth $\Delta$ to the record's root. If any record is used, the cover has a path to the root of the covers.
- **(R4) Entry.** A spend has $z_7\ge f$ and the entry $\mathrm{Pub}(\mathsf{mk},e)$. It *pins* $\lambda$, and its effective value counts as an input. A checkpoint stops at an epoch $`c'_l\le z_7`$. A checkpoint or dummy has value 0, and publishes $\mathrm{Pub}(\cdot,e)$ for the *dummy key* $`\mathrm{PRF}_{\mathsf{th}}(\mathrm{dum},l)`$, where $`\mathsf{th}=H_{\mathrm{th}}(\theta,w_0)`$ for a string $\theta$ in the witness.
- **(R5) Outputs.** Output $l$ is a commitment with $`\mathsf{val}<2^{51}`$, whose value counts as an output; or else $l>0$, slot $l$ is a checkpoint and $`o_l=\mathsf{ck}_{\mathsf{mk}_l}(c'_l,\mathsf{ctr})`$. Output 0 pays the fee, and has $\mathsf{ast}=0$ and $\mathrm{fee}(\mathsf{top})\le\mathsf{val}$. If there is an outgoing port, the last slot is a checkpoint and the port is its checkpoint string, for its $c'$.
- **(R6) Ladder.** We have $\mathsf{top}\le 8$, $`w_{\mathsf{top}}=E`$ and $`w_i=H_{\mathrm{lad}}([i],w_{i+1})`$ for $`i<\mathsf{top}`$, where the chain $E$ absorbs $\mathsf{top}$, $\theta$, a policy and the pinned leaves.
- **(R7) Balance.** Each counted value has a bit $\beta$. Its asset is the part's hidden asset $`\mathsf{ast}_{*}`$ if $\beta=1$, and is 0 otherwise. For each $\beta$, over the integers, $`\mathrm{inputs}_{\beta}+\mathrm{in}_{\beta}=\mathrm{outputs}_{\beta}+\mathrm{out}_{\beta}+[\beta=0]\,\mathsf{pub}`$. The incoming link is $`H_{\mathrm{lk}}(\mathsf{salt},[\mathsf{ast}_{*},\mathrm{in}_0,\mathrm{in}_1])`$. If there is none then $`\mathrm{in}_0=\mathrm{in}_1=2^{62}`$, an offset that lets a carry be negative. The same holds for $\mathrm{out}$ and the outgoing link.
- **(R8) Signatures.** The part is signed under the policy of the spent notes. Only the bound on theft in Section F uses this rule.

#### The validators' check

The check $\mathrm{NV}$ runs outside the circuit, and has five rules.

- **(N1)** Part $i+1$ of a transaction has an incoming link or port exactly if part $i$ has an outgoing one, and the values agree. The first part has nothing incoming, and the last nothing outgoing. Parts joined by a port share their anchor.
- **(N2)** In block $t$, every anchor satisfies $`t-G_a\le h<t`$ and $h\ge 0$. A part's entries are filed at $e(h)$.
- **(N3)** Entries are checked in order. Each must conflict with no earlier entry filed at epoch $f_0(t-G_a)$ or later. Those entries are the validators' *window*.
- **(N4)** A part sends a level $\mathsf{lvl}\le 8$ and the string $`w_{\mathsf{lvl}}`$, from which validators compute $w_0$. Its outputs are appended to the forest in the mode proved, with $\mathsf{amt}=\mathrm{fee}(\mathsf{lvl})$ for output 0 and $\mathsf{amt}=0$ for the others. A coinbase appends each mint of value $\mu$ in the mode mint, with $\mathsf{amt}=\mu$.
- **(N5)** The shielded balance $\mathsf{pool}$ is 0 at genesis, and changes by $\sum\mu-\sum(\mathsf{pub}+\mathrm{fee}(\mathsf{lvl}))$.

That these flows match the transparent pool and the issuance is public arithmetic, which our proofs do not use. Headers, transaction ids and proof of work use other hash functions, which we leave out by (M1), so mining is free. If they share $F$, their inputs must avoid the proof, fold and $\mathrm{agg}$ tweaks, and honest mining counts in $C_0$.

#### What counts as an attack

An event must make sense in every game $`G_{\ell}`$, so it cannot mention witnesses. Instead the attacker shows what it has done, by opening distinct appended leaves in $\mathsf{aux}$. It may know $\mathsf{nk}$, $\mathsf{rcm}$ and all viewing keys.

- **Inflation,** $`\mathcal{W}_{\mathrm{sup}}`$. Take the opened leaves none of whose identifiers has been shown. Their total effective value exceeds $\mathsf{pool}$ in asset 0, or is positive in another asset.
- **Double spending,** $`\mathcal{W}_{\mathrm{dbl}}`$. Two entries show identifiers of one opened $\mathsf{mk}$.

The other two events concern a note that ought to be spendable. Let $\mathrm{Prot}$, for "protected", be any predicate of an opened leaf, $\mathsf{sk}$, $\mathsf{aux}$ and the core's state. The one that we have in mind says that the leaf's policy is honest and that no executed approval pins it. A listed tile $(v,I)$ is *blocked* for that leaf if $\mathrm{Key}(\mathsf{mk},v)$ is one of the tile's keys, or is 0 or $1^{n_a}$, so that its absence cannot be proved.

- **Burning,** $`\mathcal{W}_{\mathrm{burn}}`$. An opened leaf satisfies $\mathrm{Prot}$, and either an entry shows an identifier of its $\mathsf{mk}$ or a tile of an era node is blocked.
- **Blocking,** $`\mathcal{W}_{\mathrm{blk}}`$. The same, with any listed tile.

In $`G_{-1}`$, where there are witnesses, we can also name theft. The event $\mathrm{Auth}$ says that $\mathrm{NV}$ holds, all the witnesses are valid, and one of them spends an opened leaf that satisfies $\mathrm{Prot}$.

The game's final check evaluates the $`K_{\mathrm{dom}}`$, $Z_0$, $\mathrm{NV}$, all the validators' trees (empty subtrees once per height), the witnesses, the event and any break. Its calls are recorded queries. Let $\mathrm{Coll}$ say that two different calls among them, in the ledger families, have the same output.

### E.2 The ledger without collisions

Without a collision, every digest that the final check meets has just one meaning. The main case is that of two spends of one note. Each proves that the note was unspent before its own frontier, so each is filed at or after the other's. The earlier one is therefore still in the window when the later one arrives, and the bridge ensures that they share an identifier.

**Lemma 13 (the ledger without collisions).** Assume (T1) and (T2). Suppose that $\mathrm{NV}$ holds, that all the witnesses are valid, and that $\mathrm{Coll}$ does not occur.

(a) Two openings have equal $\lambda$ exactly if they have equal $\mathsf{mk}$, and then they are equal. An entry that shows an identifier of an opened $\mathsf{mk}$, or that has the key $\mathsf{mk}$, belongs to a spend of its $\lambda$.

(b) A record used at anchor $h$ is the record of a tile $(v,I)$ listed by height $h$, and $\mathrm{Key}(\mathsf{mk},v)$ is none of that tile's keys.

(c) The $\lambda$ of a real slot is a leaf appended by height $h$, so $e(h)\ge s_0$. It is a mint, or a commitment output whose creator's witness has the same $(\mathsf{ast},\mathsf{val})$. Either $c=s_0$, or $c\le z_7$ for an earlier real slot of $\lambda$.

(d) If a real slot of $\lambda$ ends with the pointer $z_7$, then no spend of $\lambda$ anywhere in the chain is filed in $[s_0,z_7)$.

(e) No leaf is spent twice.

(f) After each block, $\mathsf{pool}$ is the sum of the effective values in asset 0 of the unspent leaves, counting a mint at $\mu$ and a checkpoint string at 0. Each of these values is at least 0, and other assets have value 0.

*Proof.* We use Lemma 9 throughout: evaluations with equal outputs are equal. In particular, take a path of fixed depth to a root that the validators computed. Going down from the top, it agrees with their call at each height, so it ends at a value that they put at the bottom.

(a) The leaf $\lambda$ determines $\mathsf{cm}$ and its own words, $\mathsf{cm}$ determines $(\mathsf{ast},\mathsf{val},\mathsf{rcm},\mathsf{pk},\mathsf{sp})$, and $\mathsf{pk}$ determines $(\mathsf{nk},\mathsf{pol})$. So $\lambda$ determines $\mathsf{mk}$, which in turn determines $\lambda$. Every entry is $\mathrm{Pub}(k',e)$ for a key $k'$ in a witness, and an equal identifier gives $k'=\mathsf{mk}$. A dummy key is a PRF output and $\mathsf{mk}$ is not. So the slot is a spend, whose input to $`H_{\mathrm{mk}}`$ holds $\lambda$.

(b) The cover's digest is not $Z_0$, so the validators appended it, and its seven steps unwind to their records. The pointer starts below $2^{32}$. While it is there, a used record starts below $2^{32}$, so it is not null, and its end is below $2^{24}$. So no null record is used. The opened tile leaf is theirs too, so $\kappa'$ and $\kappa''$ are consecutive in the sorted list.

(c) Order the slots by block, transaction, part and slot number, and use induction. For the source *root*, the bottom value is not $Z_0$, so it is an appended leaf. Its string is a commitment. So in the mode proved, (R5) shows that its creator made it as a commitment output, from the same input.

For the source *checkpoint leaf*, the appended leaf has the mode proved and a PRF output as its string. So a checkpoint slot $l$ created it, in a block at most $`h<t`$, with $`\mathsf{mk}_l=\mathsf{mk}`$ and $`c'_l=c`$. For *port*, (N1) and (R5) give the last slot of the previous part, with the same $h$ and $\mathsf{mk}$, and with $c'=c$. For *previous slot*, (R2) gives it directly. In these three cases the earlier slot has the same $\lambda$ by (a), an anchor at most $h$, and $c'\le z_7$.

(d) Use induction in the same order, and take an epoch $y\in[s_0,z_7)$. If $`y<c`$, the earlier slot from (c) covers it. Otherwise the least $i$ with $z_i>y$ is a used record with $y\in I$, and its tile was listed at some $t_0\le h$. Could a spend be filed at $y$ after the tile was built? A block $t'$ that files at $y$ has an anchor $h'$ with

```math
t'-G_a\le h'<(y+1)E_b\le t_0-G_a,
```

so $`t'<t_0`$. By (T1), a spend of $\lambda$ filed at $y$ therefore puts $\mathrm{Key}(\mathsf{mk},v)$ in the tile, which contradicts (b).

(e) Take two spends of one leaf, with anchors $h_1,h_2$ and epochs $e_1,e_2\ge s_0$. Let the second come later, in block $t$. By (d) and (T2), $e_1\ge f(h_2)\ge f_0(t-G_a)$, so the first is in the window. Likewise $e_2\ge f(h_1)$. If the two epochs are in one era, both entries show its identifier. Otherwise let $j$ be the later era. The other epoch is at least $`\mathsf{br}_{j-1}`$, so its entry also shows $p_j$. Either way (N3) rejects the second spend.

(f) The validators reach $w_0$ from the level $\mathsf{lvl}$, and the witness reaches it from $\mathsf{top}$. Unwind both up to the lower of the two. If $\mathsf{lvl}>\mathsf{top}$, then $E$ would be an output of $`H_{\mathrm{lad}}`$. So $\mathrm{fee}(\mathsf{lvl})\le\mathrm{fee}(\mathsf{top})\le\mathsf{val}$, and no effective value is negative.

Adjacent parts open their link to the same asset and carries, so (R7) telescopes along each linked sequence of parts, from $2^{62}$ to $2^{62}$. In each transaction and each asset, the inputs thus equal the outputs, plus $\sum\mathsf{pub}$ in asset 0. By (c) and (e), each spend removes a distinct unspent leaf, at the value with which it was created. By induction the inputs in other assets are 0, and hence so are the outputs, while the unspent value in asset 0 moves as in (N5). ∎

### E.3 Supply integrity, burning and blocking

It remains to price the collisions, which Lemma 4 does. Blocking needs a second use of that lemma, because our tile keys for inner nodes are spliced from two PRF outputs. Two keys can agree on such a tile key without any collision of $F$. Each tile key is still $n_a$ uniform bits, but an era offers up to 182 of them, so a match is up to 182 times as likely. The era node's key is a whole identifier, and its tile lets the owner go around a blocked inner tile once the era is over. That is the difference between blocking and burning, and part (d) makes it precise.

**Theorem 5 (the ledger, given witnesses).** Assume (T1), (T2) and, if $L>0$, the layout clause of (S1). Let $A_F\in\mathcal{X}(T,D,C)$ play $`G_{-1}[F]`$. Put

```math
c_1=\mathrm{col}(T,D,C+C_0;p_a,2p_a),\qquad c_2=\mathrm{col}(T,D,C+C_0;182p_a,364p_a),
```

and let $`\mathcal{E}_f`$ be the bound of Lemma 12 on the fold, or 0 if $L=0$.

(a) For $`\mathcal{W}_{\mathrm{sup}}`$ and for $`\mathcal{W}_{\mathrm{dbl}}`$, the advantage is at most $`\mathcal{E}_f+c_1`$.

(b) For $`\mathcal{W}_{\mathrm{burn}}`$, it is at most $`\mathcal{E}_f+c_1+\Pr[\mathrm{Auth}]`$.

(c) For $`\mathcal{W}_{\mathrm{blk}}`$, it is at most $`\mathcal{E}_f+c_1+c_2+\Pr[\mathrm{Auth}]`$.

(d) Take an opened leaf such that no entry shows any of its identifiers. If (T3) holds and no listed tile is blocked, then at every anchor $h$ at or above the leaf's block there are slots that satisfy (R1)–(R4) and end in a spend whose entry has no conflict. They number at most one per epoch of the leaf's age, plus one. If (T4) holds and no tile of an era node is blocked, the same is true with one slot per era, at every anchor in $[t_b,t_b+E_b+D_s)$, for every era end $b>s_0$.

*Proof.* We take a union bound, in which each term has its own left-out inputs (M1). For $c_1$, keep the ledger families, relate two database entries if their values are equal, and take the targets $`\{0,1^{n_a}\}`$. Lemma 4 then bounds $\mathrm{Coll}$, the breaks of the first two kinds (by Lemma 9), and the event that an identifier is 0 or $1^{n_a}$. Assume that none of these occurs, and that there is no break of the fold.

(a) The event $`\mathcal{W}_{\mathrm{dbl}}`$ contradicts Lemma 13(a) and (e). A spend shows an identifier of its $\mathsf{mk}$, so by Lemma 13(a) the leaves counted in $`\mathcal{W}_{\mathrm{sup}}`$ are unspent. As in Lemma 13(c), their opened values are the ones with which they were created, and Lemma 13(f) applies.

(b) Every key in the tile of an era node is an identifier that was shown. So in both cases of $`\mathcal{W}_{\mathrm{burn}}`$ an entry shows an identifier of $\mathsf{mk}$, and Lemma 13(a) gives $\mathrm{Auth}$.

(c) For $c_2$, form one merged input $(k,j)$ for each key $k$ and era $j$, from the calls of $`\mathrm{PRF}_k`$ on that era's identifier word and node words (M2). Leave out the rest. Each $\mathrm{Key}(k,v)$ is uniform on $n_a$ bits. Relate $(k,j)$ and $(k',j)$ if their tile keys agree at some node, which has density at most $182p_a$. Let the target be that some tile key is 0 or $1^{n_a}$, which has density at most $364p_a$.

By (T1), the key that an entry $\mathrm{Pub}(k',y)$ puts in a tile of $v$ is $\mathrm{Key}(k',v)$. Suppose that it blocks the tile. If $k'\ne\mathsf{mk}$, two recorded merged inputs are related. If $k'=\mathsf{mk}$, Lemma 13(a) gives $\mathrm{Auth}$.

(d) If a tile is not blocked, then $`\kappa_i<\kappa<\kappa_{i+1}`$ for some $i\le N$, and tile leaf $`\lfloor i/2\rfloor<3^{\Delta}`$ holds both neighbors. Start from the source *root*, use one record per slot, and set $c'=z_7$. Continue by the sources *previous slot* and *port*, and spend once $z_7\ge f(h)$.

In the first case $f(h)\le U(h)$, by (T2) and because $`\mathsf{br}_{j-1}\le e(h)-3`$ and $U(h)\ge e(h)-1$. The one-epoch tiles reach $U(h)$. In the second case $U(h-D_s)\le b$, and $`e(h)\in\{b,b+1\}`$ lies in the era that starts at $b$, so $f(h)\le b$. The era tiles reach $b$, and the leaf's block is below $bE_b\le h$. ∎

So under (T4), a note that is blocked but not burned waits up to an era, at most 126 epochs, and is then spendable for at least $E_b+D_s$ blocks. Without (T4) we have only the bound (c). Part (d) supplies the slots, and the owner still needs everything else that a spend takes: an anchor that consensus admits, fees, signers whose keys are in date, someone to serve the tiles, inclusion in a block, and room among a transaction's $2^{13}$ slots. If one of the dummy entries conflicts, then outside a collision it shares its $\theta$ with an earlier part, and a new $\theta$ avoids the conflict.

The theorem holds for every core and every $\mathrm{Prot}$, so it uses no rule of the signing device. The price of that is the term $\Pr[\mathrm{Auth}]$, which (R6) and (R8) tie to signature forgery, and which Section F bounds for the design's devices. Nor does the theorem say what an approval means. If a device can log an approval that its user never gave on that screen, then $\mathrm{Prot}$ is false for the note, and parts (b) and (c) are silent.

We can now join the two ends.

**Corollary 6 (end to end).** Assume (S1)–(S4), (T1) and (T2), and take a real run as in Lemma 10. Put $`C_{*}=C'+C_h+(L+1)N_Pt_X`$ and $`D_{*}=D+L+1`$. Each event $\mathcal{W}$ of Theorem 5 happens with probability at most

```math
\sum_{\ell=0}^L\big(\mathcal{E}_{\ell}(T,D_{*},C_{*})+\delta_{\ell}\big)+\delta_F
```

plus its bound in Theorem 5 at the budget $`(T,D_{*},C_{*})`$, where $\Pr[\mathrm{Auth}]$ is for the machine $A_F$ of Theorem 4.

*Proof.* Apply Lemma 10, Theorem 4 and Theorem 5 in turn. ∎

## F. Parameters

### Inputs

We evaluate the bounds for six parameter sets. Two are the bare [profiles P1 and P2](../../conventions.md#security-bounds), and the other four come from Section 12 of [the specification](../systems/registry-specification.md). The last two aim at $2^{128}$ queries at depth $2^{62}$, which is over a century at one batch per nanosecond. PD as specified is sized for one layer and wide PD for the whole tower, so the first has no column in the tables of bits.

| Set | Round error $\varepsilon$ | Proof digests, $n$ bits | Ledger digests, $n_a$ bits | The fold's field, bits |
| --- | --- | --- | --- | --- |
| P1 | $2^{-128}$ | 256 | 256 | 192 |
| P1 as specified | $2^{-132}$ | 256 | 256 | 192 |
| P2 | $2^{-256}$ | 384 | 384 | 320 |
| P2 as specified | $2^{-264}$ | 392 | 384 | 320 |
| PD as specified | $2^{-192.3}$ | 336 | | |
| Wide PD | $2^{-197}$ | 360 | 360 | 256 |

Tile keys and $\mathrm{agg}$ digests also have $n_a$ bits, and the fold's bound uses the smaller width. The round errors are hypotheses of the theorems. At 256 bits, [the analysis of the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) gives $2^{-128}$, and the same formulas give at most $2^{-132.04}$ for the shapes in [the design's prototype](../../code/systems/registry-specification) (Section 8 of [the bounds for one layer and the fold](one-layer-fold-quantum.md)). That section also has shapes that meet the three wider sets of the specification, by the same formulas, which Section 3.5 of [the oracle proof's page](../zero-knowledge/hiding-binary-iop.md) extends to those formats.

In the letters of Section C.2, we take $`n_{\mathrm{cl}}\le 2^{10}`$ classes, and $N\le 2^{24}$ positions for wallet proofs. For merge proofs, and for the row on one layer, we take $N\le 2^{25.2}$ at 256 bits and $N\le 2^{29}$ at wider digests. The shapes in Sections 8 and 9 of that page meet these caps.

The ledger carries $N_P=2^{40}$ parts. We allow the honest parties $2^{31}$ steps per part, and the extractor $t_X=2^{31}$ per part and level. At wider digests both are $2^{35}$. These round up [a count of gates](../../code/quantum-proofs/tower-quantum-theorem/work.py) for the shapes above, at the least price $g=2^{13}$ (Sections 1 and 4 of [the quantum tower theorem](tower-quantum-theorem.md)). A run in which the attacker provokes more honest work, say by flooding validators with false proofs, needs a larger $C_h$, and the figures depend on it only slowly (see the loads below). All the attacker's work is in $T$, so $C'=0$. At $L=14$ this gives $`C_{*}=2^{75}`$, or $2^{79}$ at wider digests. The row on one layer has $C=2^{63}$ instead.

The game's cap on the core and the final check is $C_0=2^{77}+2^{71}$. The first term allows the devices $2^{64}$ requests of $2^{13}$ calls each, as in Section 1 of that page, and the second allows the final check $2^{31}$ calls per part. At wider digests we add $2^{83}$ mining calls, in case the puzzle shares $F$.

### Bits

By *bits* we mean $\log_2T$ at which the bound reaches 1. One script prints [the two tables](../../code/quantum-proofs/quantum-layer-ledger-bounds/table.py), and another [the figures outside them](../../code/quantum-proofs/quantum-layer-ledger-bounds/bits.py). They round down to a tenth, except that a value within 0.005 below a tenth is given as that tenth. A triple is for any depth, $D=2^{62}$ and $D=2^{40}$. The P2 columns are for any depth, and the last column is for $D=2^{62}$. No row uses slack, and the rows on burning and blocking omit $\Pr[\mathrm{Auth}]$.

The first table holds our theorems about ideal oracles. The fold's row assumes the layout clause of (S1). The ledger's rows assume (T1) and (T2), are given witnesses, and leave out the fold.

| Bound | P1 | P1 as specified | P2 | P2 as specified | Wide PD |
| --- | --- | --- | --- | --- | --- |
| One layer (Theorem 2) | 63.5 / 65.0 / 86.9 | 65.5 / 69.0 / 90.8 | 127.3 | 130.5 | 132.7 |
| The fold (Lemma 12) | 85.3 / 93.7 / 100.8 | the same | 128.0 | 128.0 | 145.8 |
| Supply integrity and burning ($c_1$) | 85.3 / 95.7 / 106.7 | the same | 128.0 | 128.0 | 147.7 |
| Blocking ($c_1+c_2$) | 82.8 / 91.9 / 102.9 | the same | 125.5 | 125.5 | 143.9 |

At 256 bits the bound on the ledger is far stronger than the one on a proof, since it has no round error. Collisions set it: $\frac{8}{9}T^3\cdot 2^{-256}=1$ at $T=2^{85.3}$. For $L>0$, Theorem 5(a) is the sum of the bounds in the two middle rows. At any depth that sum gives 85.0 bits at P1 and 127.7 at P2, and at depth $2^{62}$ the fold dominates it.

The second table runs through the levels, by Corollary 6. Recall that $L=0$ is for a validator who has seen every wallet proof, $L=10$ for one who checks every stamp, and $L=14$ for one who relies on stamps that cover past ranges of blocks. These rows, and every later figure that runs through the levels, are under (S1)–(S4), with every $\delta=0$.

| Bound | P1 | P1 as specified | P2 | P2 as specified | Wide PD |
| --- | --- | --- | --- | --- | --- |
| Supply integrity and burning, $L=0$ | 63.5 / 65.0 / 86.9 | 65.5 / 69.0 / 90.8 | 127.1 | 128.0 | 133.6 |
| The same, $L=10$ | 61.7 / 61.7 / 83.5 | 63.7 / 65.5 / 87.4 | 125.6 | 127.6 | 130.0 |
| The same, $L=14$ | 61.5 / 61.5 / 83.0 | 63.5 / 65.0 / 87.0 | 125.4 | 127.6 | 129.6 |
| Blocking, $L=14$ | 61.5 / 61.5 / 83.0 | 63.5 / 65.0 / 87.0 | 125.1 | 125.5 | 129.6 |
| Supply integrity, $L=14$, where the bound reaches 1/2 | 61.0 / 61.0 / 82.0 | 63.0 / 64.0 / 86.0 | 125.0 | 127.3 | 128.7 |
| Supply integrity, $L=14$, classical attacker | 124.0 | 126.2 | 190.4 | 191.9 | 178.4 |

For P1 as specified, the figures at $L=14$ come from 15 copies of one layer's leading term. We have $15\cdot 2T^2\cdot 2^{-132}=1$ at $T=2^{63.5}$, and with $D=2^{62}$ we have $15\cdot 2DT\cdot 2^{-132}=1$ at $T=2^{65.0}$. The last row puts $T=0$, uses the union bounds, and counts the attacker's work in $C'$. Wide PD does need its limit on depth, without which it gives 98.0 bits for one layer and 96.0 at $L=14$.

A threshold says little about a weaker attacker, so here is the bound itself, for supply integrity with P1 as specified, at $L=14$ and any depth. With no quantum queries it is $2^{-53}$, by the union bound of Theorem 1(a). Part (c) gives $2^{-38}$ at $T=2^{20}$ and $2^{-28}$ at $T=2^{40}$, and part (d) gives $2^{-15}$ at $T=2^{56}$.

### Meeting the targets

Through 15 levels and at any depth, P1 as specified is half a bit short of its target of 64. A round error of $2^{-133}$ closes the gap, and $2^{-134}$ does so with the bound at 1/2. For supply integrity, P2 as specified is also just short, mostly because of its 384-bit ledger digests, and widening them to 386 bits gives 128.2. With 392-bit digests throughout and $\varepsilon=2^{-263}$, blocking reaches 128.0 too, and with 400 bits and $2^{-262}$ both do so with the bound at 1/2. All this omits theft.

Slack saves two bytes per digest for one layer at depth $2^{62}$. Take PD as specified, with $N=2^{29}$, $\varepsilon_0=2^{-160}$, $m=2^{14.4}$ and $`n_{\mathrm{tr}}=128`$. Its 336-bit digests give 128.0 bits. Without slack they give 122.0, and the least number of whole bytes that passes 128 bits is 44, with 128.3. The shapes in Section 8 of [the bounds for one layer and the fold](one-layer-fold-quantum.md) have this slack.

### What the figures depend on

**The loads.** Start again from 63.5 / 65.0 / 87.0, for P1 as specified at $L=14$. With $2^{48}$ parts this becomes 63.1 / 63.9 / 83.4. If instead the attacker also gets $T$ classical steps that do not count toward its depth, it becomes 63.5 / 65.0 / 83.1. Such steps matter more for wide PD, which falls from 129.6 to 118.0. The cap $C_0$ matters little: at $2^{83}$ the three figures stay as they are, and $c_1$ alone falls from 85.3 to 85.1 at any depth.

**The heuristic.** We supposed that each counterpart in (S2) needs no more queries than the attack that it replaces. Any growth compounds over the 15 levels. If each counterpart may multiply $T$ by 1.1, then 63.5 becomes 62.2, and if each may double it, 50.2.

**The constants.** [The quantum tower theorem](tower-quantum-theorem.md) uses the constant 6 for one cell, where Lemma 1 has 2 and 3, and collisions then cost $\frac{8}{3}T^3p$ and $12DT^2p$. With that constant, $c_1$ gives 84.8 / 95.2 / 106.2 at P1 and 127.5 at P2, and $c_1+c_2$ gives 82.3 / 91.4 / 102.4 and 125.0. So physical states are worth half a bit in the ledger, which is just what brings $c_1$ to 128 bits with 384-bit digests. For supply integrity at $L=14$ that page has 62.7 / 63.4 / 85.2, against our 63.5 / 65.0 / 87.0.

Lemma 1 treats $F$ as a random function, whereas BLAKE3 builds it from a block cipher. Whether our bounds carry over to an ideal cipher is open. K9 of [the oracle lemmas](quantum-oracle-kit.md) conjectures that some do, with two added terms and in places the constant 6. To see how much the constants alone matter, put 6 for both 2 and 3 in the bound for a random function. One layer then gives 64.7 bits for P1 as specified and 129.9 for P2 as specified, but only 126.9 for PD with slack (Section 8 of [the bounds for one layer and the fold](one-layer-fold-quantum.md)).

**Tightness.** The shape of $c_1$ matches the generic attacks. [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) find a collision in about $2^{n/3}$ queries, with a large quantum memory whose cost [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847) discuss. The parallel form of that search succeeds at $DT^2\approx 2^n$ ([Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305)). For both kinds of query and no limit on depth, [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) give an attack that matches the shape $(C^2+CT^2+T^3)p$. The round error, by contrast, is an upper bound at [the Johnson radius](../../06-short-proofs.md), and is not known to be attained.

### Theft

To finish the bounds on burning and blocking we need one on $\Pr[\mathrm{Auth}]$, and that depends on the signing device. [The analysis of the device](../signing/device-authority-quantum.md) bounds forgery by a term $`\mathrm{Adv}_{\mathrm{DEV}}`$ (its Theorem 1), and shows that without a forgery or a collision every spend under an honest policy was approved (its Theorem 2). It does so for a device that follows its rules R1 to R8, which keep keys and hash inputs of different purposes apart. Its Section 7 lists what they add to the specification. Rule R7 asks for its Assumption R, that outside a collision a session acts as one atomic call on what the device first reads, possibly cut short, and, short of a forgery, gives no secret away. The specified device reads each item only once and counts a press only under the page that it approves (rule D0). Lemma (atomic calls) in Section 8 of [the specification](../systems/registry-specification.md) derives the assumption from that, in a model without faults or timing.

To join these results to ours, let $R$ and $\mathrm{NV}$ be the specification's full rules, with the specified signature checked inside the wallet proof. Transaction ids, signature hashes and derived keys use three hashes other than $F$, called $\mathrm{B2}$, $\mathrm{H2}$ and $\mathrm{G}$. In $`G_{-1}[F]`$ we now take these to be random oracles too, along with any other hash that a device applies to its seed (its rule XK). We extend (S3) to them, and count the calls of the core and the final check to them in $C_0$. A $\mathrm{B2}$ that is built on $F$, as it may be at P2 and wide PD, is not covered.

**Proposition (theft).** Let the core run the devices, and let it and the final check meet conditions (c1) to (c5) and (b2) to (b4) of [the quantum tower theorem](tower-quantum-theorem.md), which list the rules for the devices and exclude faults. Let $\mathrm{Prot}$ say that the leaf's policy is honest, in the sense of (b4), at every height from the leaf's block to the end of the chain, and that no executed approval pins the leaf. Then parts (b) and (c) of Theorem 5 hold with $`\mathrm{Adv}_{\mathrm{DEV}}`$ in place of $\Pr[\mathrm{Auth}]$. It is taken with the caps of (c4), with $C+C_0+2^{77}$ for its count $l$ of honest calls, and with $C+2^{77}$ for its count $l_V$ of calls that verify signatures.

*Proof.* In the event that $c_1$ bounds, keep the inputs of the three hashes as well, with their values cut to $n_a$ bits. The densities and the budget in Lemma 4 do not change, so $c_1$ bounds the larger event, which contains the collision events of both cited pages. Suppose that it does not occur, and that $\mathrm{Auth}$ does. Then a part in some block $t$ pins a leaf $\lambda$ that satisfies $\mathrm{Prot}$. By Lemma 13(c) that block is above the leaf's, so the policy is honest at $t$.

Suppose also that no signature and no sealed record of a device is forged. By Lemma (device join) of the quantum tower theorem, the devices' calls are then atomic. So Theorem 2(a) of the analysis of the device applies, and its proof uses neither of that theorem's hypotheses on double spends. It gives an approval of this transaction's signature hash that opened the part, with the witness's preimage of $E$. That approval is executed, and by (R6) it pins $\lambda$, against $\mathrm{Prot}$. So there is a forgery without a collision, and Lemma (device join) bounds its probability by $`\mathrm{Adv}_{\mathrm{DEV}}`$. Part (a) reads no record of a payee, so we may use the last clause of that lemma, in which the keys for those records are handed to the attacker. ∎

A device may also hash long inputs in two stages, provided that it uses the format LC of its analysis, which keeps every seed and secret key out of the first stage. The first stage's oracle then joins the three hashes in all of the above, and Lemma (long calls) there takes the place of the injective encodings in (b2).

For P1 as specified, with $2^{30}$ keys and $2^{64}$ requests, $`\mathrm{Adv}_{\mathrm{DEV}}`$ is about $4DT\cdot 2^{-127.99}$, plus about $2^{-128}$ for each classical query. It gives 62.9 / 63.9 / 85.9 bits by itself, so no round error can raise our bound on burning past these figures. Through the levels, at $L=14$, burning and blocking both give 62.7 / 63.4 / 85.4. The specification fixes no signature set for P2. There the derived keys must be as wide as the digests, since keys of 32 bytes would leave [only 106.9 bits](../../code/signing/device-authority-quantum/bounds.out).

The bound does need atomic sessions. If our device fetched its data from the host again after the user has approved, the host could have one payment shown and another signed. Checking each new read against a digest of what was reviewed is not enough, since a stale page of the device's memory, or an item read as another type, passes such a check. And unless a rule forbids it, a button press that begins before a screen appears confirms that screen unseen. Section 8 of the analysis of the device describes these attacks, which need no hash collision. For a device that must read its data twice, it gives a rule that implies Assumption R, again in a model without faults or timing. Whether the specification's calls can be written to meet that rule is open, so for such a device the assumption remains a hypothesis.

### Costs

The theorems add no hash calls, interaction or state to the design. They need the position, level and geometry in each tweak, which has 58 bits of the counter, and they need each stamp's circuit id and level in the clear.

| Parameters | Wallet proof | Block proof | Basis |
| --- | --- | --- | --- |
| P1 as specified | 89 kB | 67 kB | prototype |
| PD as specified | at least 227 kB | 143 kB | count from the shape |
| Wide PD | at least 238 kB | 152 kB | count from the shape |
| P2 as specified | at least 358 kB | 224 kB | count from the shape |

In [the prototype](../../code/systems/registry-specification), on one core, a wallet proof with two inputs and two outputs [takes](../../code/systems/registry-specification/leaf_bench.out) 0.22 to 0.23 s. Merging [takes](../../code/systems/registry-specification/block_bench.out) 88 ms per transaction, and checking the block proof 58 to 59 ms (Section 14 of [the specification](../systems/registry-specification.md)). The prototype's proof tweaks, fold, trees and levels are [those of Section D](../../code/systems/registry-specification/payment/tests/tower.rs). That its circuits are correct remains the hypothesis (S1).

The counts for the wider sets are in Section 8 of [the bounds for one layer and the fold](one-layer-fold-quantum.md), with an estimate that each merge circuit can hold its children's verifiers. A prover with 384-bit digests [takes](../../code/zero-knowledge/hiding-binary-iop/hashes.out) 4.9 times as long as at P1, and 9.9 times the work to merge in pairs. Both ratios are measured on another prototype, at round errors $2^{-256}$ and $2^{-128}$ (Section 6.1 of [the oracle proof's page](../zero-knowledge/hiding-binary-iop.md)).

## G. Scope, comparisons and Lean

### Scope

The theorems speak of one chain, the one that the attacker names at the end, and rule (N3) reads that chain's whole window. A reorganization can move the window back, so a validator that prunes old entries must keep or restore those that it would then need, as the specification requires. On small cases, [our checker](../../code/quantum-proofs/quantum-layer-ledger-bounds/tiles) finds double spends in our design when they are not restored.

The model fixes several things in advance. The widths of batches are classical, the registries are chosen before the oracle, and the attacker has no non-uniform advice. The constants never change: $`K_{\mathrm{dom}}`$ names the network and the domain but no parameters, so two parameter sets on one chain are not covered. The extractor runs once, at the end, and reads the honest parties' queries too. So we do not cover extraction in mid-run, or honest proofs that must stay hidden from the extractor. We prove nothing here about privacy, delivery or censorship.

Section E treats the design's basic form, with one class of transaction, full-width tile keys and tiles that validators build. It ignores block headers, so it neither rules out two bodies under one header nor gains anything from the cost of mining.

On the other hand, the bounds ask very little of wallets. A note's key, identifiers, labels and checkpoints are bound to its leaf, whose position comes from the chain, and no bound needs $\mathsf{nk}$, $\mathsf{rcm}$, $\theta$, $\mathsf{ctr}$ or a salt to be fresh. Apart from the theft term, a seed that is cloned, or used under two firmwares, is just one more attacker.

### Two neighboring results

[The page on depth-bounded attackers](depth-bounded-quantum-soundness.md) has the terms $6DT\varepsilon$ and $`(6.03N+27n_{\mathrm{cl}})DT^2p`$ for one layer, and counts honest queries in $T$. Theorem 2 here has $2DT\varepsilon$ and $`1.5(N+2n_{\mathrm{cl}})DT^2p`$, takes classical queries out of $T$ and $D$, and under slack removes $N$ from the leading term. At depth $2^{62}$, with $\varepsilon=2^{-193}$, 352-bit digests and $N=2^{25.5}$, that page gives 128.0 bits and Theorem 2 gives 129.4. That page also treats salted challenges, which we do not.

Theorem 2 of [soundness through recursion](../recursion/soundness-through-recursion.md) gives each level a hash of its own, and allows simulated proofs. It leaves the ledger's game as a term and prices extraction as quantum time. By the estimate in its Section G, a year at 50,000 transactions per second makes it vacuous at P1. Theorem 4 here has no simulated proofs, and separates the levels only by tweaks of one function, a case that is open there and that (S2) assumes. In return it keeps one item per part and adds depth and the classical budget, and Sections E and F bound the ledger's game.

### Lean and code

[The Lean files](../../lean/quantum-proofs/quantum-layer-ledger-bounds) cover single steps and models of the ledger's rules, and none of our theorems is formalized. [OperatorBounds.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/OperatorBounds.lean) and [CellLeak.lean](../../lean/recursion/flat-block-seal/CellLeak.lean) prove the estimates of Lemma 1 for one cell with no environment: (a) is `Kit.Cell.cell_leak_reflect`, (b) is `hat_enter`, `hat_leave` and `hat_stay`, (c) is `physical_enter`, (d) rests on `phys_leave` and `phys_line`, and the identity in (e) is `physical_record`. Every nontrivial character of bit strings gives such a cell (`Kit.cell_bits`). The induction that precedes Lemma 4 is `Kit.recursion`. There is no model of a run.

For the ledger, [NoDoubleSpend.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/NoDoubleSpend.lean) has ports, checkpoints, covers and eras, but no values, and paths in its trees hold by definition. It proves that no note is spent twice unless two of the chain's checkpoint calls collide (`NoDoubleSpend.no_double_spend`, `NoDoubleSpend.era_no_double_spend`). The design's constants and default table of eras satisfy its hypotheses, for any identifiers, labels and checkpoint hash (`Glue.design_ok`), and accept a spend with an anchor and a shape that the specification allows (`Glue.design_spends`).

[TileListing.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/TileListing.lean) models the listing rule, and proves that it stops in one state (`TileListing.terminates`). For this model, [ListingInterface.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/ListingInterface.lean) proves (T2), (T3), the clauses of (T1) on epochs and eras and, when validators build every tile, (T4), for any table of eras (`Glue.frontier`, `Glue.unit_listed`, `Glue.era_listed`, `Glue.listed_closed`). The capacity of the trees is outside it. A separate model, in [BalanceRule.lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds/BalanceRule.lean), assumes single spends and paths to leaves. It proves balance over linked parts, unless two link openings collide (`ValueBalance.tx_balance`), and that the pool is the value of the unspent notes, unless links, commitments, checkpoint strings or calls of the ladder collide (`ValueBalance.solvency`). [Three more files](../../lean/quantum-proofs/quantum-layer-ledger-bounds/README.md) treat the signing device. The rules of these models are close to ours but are not matched to them clause by clause, so Lemma 13 and Lemma (listing) rest on their written proofs.

[The code](../../code/quantum-proofs/quantum-layer-ledger-bounds) evaluates the bounds of Section F. It also tests Lemmas 1 and 6, single steps of Lemmas 3 and 5, and the listing rule, all on small cases.
