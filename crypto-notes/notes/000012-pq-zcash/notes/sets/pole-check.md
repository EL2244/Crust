# The pole check: refusing repeated values with a small secret sketch

A shielded ledger stops double spends by refusing repeats. Each spend publishes a *nullifier*, a value that marks its *note*, or coin, as spent, and validators check that they have not seen it before. Tachyon keeps this affordable by cutting the chain into *epochs*, fixed runs of blocks. Validators keep only the values published in the current and the previous epoch, which include commitments to new notes as well as nullifiers. A spend proves absence from older epochs ([Chapter 5](../../05-sets.md)). Under heavy load, even two epochs are a lot. With our working length of 3.6 days for an epoch, we count 18 GB at 100 transactions per second, and 9 TB at 50,000. Can a validator enforce the same rule without keeping the values?

It can, with a secret and some untrusted help. In the *pole check*, the validator compresses the values into a *sketch*, by evaluating rational functions at a point that only it knows. The sketch takes 189 MB in place of 18 GB. With each block, an untrusted party sends a *hint*, which the validator checks with one identity at its secret point. No proof system is involved, and transactions do not change.

## The idea

Arrange an epoch's values in a large, sparse table. Some bits of a value choose a column, some choose a row $X$, and others go into a short *payload* $P$, which the cell stores. Write each column as a rational function with a pole at each occupied row. A column with payload 6 in row 1 and payload 7 in row 3 becomes

```math
S(Z)=\frac{6}{Z-1}+\frac{7}{Z-3}.
```

To ask whether row $X$ is occupied, divide by $Z-X$ and expand in partial fractions. Row 2 is empty, and all the poles are simple:

```math
\frac{S(Z)}{Z-2}=-\frac{6}{Z-1}-\frac{1}{Z-2}+\frac{7}{Z-3}.
```

Row 3 is occupied, and a double pole appears. Its coefficient is the occupant's payload:

```math
\frac{S(Z)}{Z-3}=-\frac{3}{Z-1}+\frac{3}{Z-3}+\frac{7}{(Z-3)^2}.
```

For each column, the validator keeps just one field element, $S(r)$, where $r$ is random and secret. That is enough to store a new value, by adding $P/(r-X)$. It is also enough to check an expansion that someone else has worked out, by evaluating both sides at $r$. Two different expansions agree at very few points, so a sender who hides a double pole without knowing $r$ is almost surely caught.

The hint is short because it covers a whole block at once. All columns have the same rows, so we can add up the expansions for all of a block's values, and the sum still has only two coefficients per row. That sum is the hint. It is computed by a *holder*, an untrusted party that keeps the table. The validator's state grows with the number of columns and the hint with the number of rows, while the table's capacity is their product.

This is the trade that [Aaronson and Wigderson](https://doi.org/10.1145/1490270.1490272) make in their protocol for set disjointness ("Algebrization", 2009), where a verifier checks a polynomial at a private point. [A companion page](sparse-annotated-streams.md) studies that trade for a verifier that reads a stream of values once. A secret digest for each column is the online memory checker that [Naor and Rothblum](https://eprint.iacr.org/2006/091) describe. [Jutla, Nema and Roy](https://eprint.iacr.org/2025/2081) commit to dictionaries as sums of the same fractions, and prove absence by partial fractions.

One difficulty remains. A new value may find its cell taken by a different value, and a ledger should not refuse a payment for that. So most of the construction is about shared cells. Usually the double pole settles the matter, by showing a payload that differs from the newcomer's. The newcomer then goes into a second, smaller table or, if its cell there is taken too, into a Merkle tree. Where the poles cannot settle it, the block carries a *receipt*, a Merkle path that shows the cell's true occupant.

## What it gives and what it costs

The rule enforced is exactly the old one. Barring hash collisions, no valid block contains a repeat, and any block without repeats can be made valid, if the size limit leaves room for what the check adds (Theorem 1). A validator that keeps its secret is almost never fooled by a hint (Theorem 2). That bound is statistical, so it holds against any attacker, classical or quantum. The only computational assumption in these two theorems is that the ledger's hash resists collisions.

We give figures for a *lower load* of 100 transactions per second and a *higher load* of 50,000. We take an epoch to be 4,096 blocks of 75 s, and assume that a transaction takes 960 bytes and publishes nine uniform 32-byte values in all. The parameters are the first set of Section 9. The scripts [sizes.py](../../code/sets/pole-check/sizes.py) and [evidence.py](../../code/sets/pole-check/evidence.py) compute the sizes, and [costs.py](../../code/sets/pole-check/costs.py) scales up the times that Section 9.2 measures.

| | Lower load | Higher load |
|-|-|-|
| Raw values of two epochs | 18 GB | 9 TB |
| The sketch that replaces them, at its largest | 189 MB | 10.9 GB |
| The sketch, with records for undoing 128 blocks | 275 MB | 54 GB |
| A holder's tables | 3.3 GB | 1.7 TB |
| A full block | 7.2 MB | 3.6 GB |
| Its hint and receipts | 136–155 kB | 8.7–10.2 MB |
| Core-seconds to compute the hint, estimated | 0.10–0.14 | 490–770 |
| Bound on the probability that a false hint passes | $2^{-168}$ | $2^{-162}$ |

The large saving goes only to validators that do not mine. A miner must keep a holder's tables or trust someone who does, and someone must still archive the raw values for the rarest receipts. There are three further limits.

- **Someone must serve hints.** Nobody is paid to, and a validator that lacks a block's hint has to wait for it.
- **The secret can leak.** A stolen backup is enough to forge hints for that validator. Its protection against repeats then falls to that of a client that checks only headers, though a timely fraud proof can bring it back to the valid chain (Section 5).
- **Users can aim at occupied cells.** By grinding their values, they can make a block carry receipts that they do not pay for. A miner cannot drop just those transactions, because *aggregators* merge many into an *aggregate* under one proof. So with our check, aggregators would have to screen values first (Section 9.3).

For a statistical check of a single value, by a hint that serves every validator alike, the trade between state and hint is unavoidable (Theorem 5). Hashing escapes it. A Merkle tree whose updates are proved needs less state than the pole check and no secret, but by our estimate its proof takes more work per block than our hint. And at the lower load, it is simpler to keep the raw values on disk behind a filter. Section 9.5 compares the three.

## 1. Setting

**The chain.** Blocks have heights $t$, come every 75 s, and lie in epochs $e(t)=\lfloor t/L\rfloor$ of $L=4096$ blocks. Each header carries an amount of work, and the work of a chain is the sum. A *full validator*, which keeps the raw values, follows a valid chain of most work. One that runs the pole check is a *sketch validator*, or just a validator. It follows reorganizations of at most $\phi=128$ blocks below its highest tip so far.

**The rule to enforce.** We call the protocol that uses the check the *ledger*. It supplies two things for each block $t$. A validator computes both directly, from the earlier chain and from the ledger's block body, to which the header commits by a hash.

- A *window start* $\kappa(t)$, the oldest epoch that the block may ask about. It never decreases along a chain, and $`0\le e(t)-\kappa(t)<256`$.
- A list of at most $`n_{\max}`$ *requests* $(\sigma,a,b)$. Each asks that the $`n_{\sigma}`$-bit value $\sigma$ be absent from epochs $a$ to $b$, where $\kappa(t)\le a\le b\le e(t)$. A request with $b=e(t)$ is *stored*: its value joins the current epoch. A request with $`b<e(t)`$ is *probe-only*.

Block $t$ is *repeat-free* if its stored requests have distinct values and, for each of its requests $(\sigma,a,b)$, no block $`t'<t`$ of the chain with $a\le e(t')\le b$ has a stored request with value $\sigma$. This is the rule that a full validator enforces.

For a window of two epochs, $\kappa(t)$ is the previous epoch, and each published value makes one stored request $(\sigma,\kappa(t),e(t))$ (Section 8.1). Longer ranges and probe-only requests serve the variant of Section 8.2.

**Tables.** Each epoch $z$ has two tables, at *levels* $l=0$ and $l=1$. The table at level $l$ has $v_l$ columns of $h$ cells each. A value splits into disjoint bit fields: a position $x_l\in[0,h)$ and a column $y_l\in[0,v_l)$ for each level, a *fingerprint* $u\in[0,2^{b_u})$, and a remainder. At the lower load, $h=2^{14}$ and $v_0=2^{21}$, and a full epoch fills about one level-0 cell in $2^7$.

A request looks at its value's cell in both tables of every epoch in its range. Each look is a *probe*: a triple of a request, an epoch $z\in[a,b]$ and a level $l$. The probe's *column* is $(z,l,y_l)$, and its *cell* is $(z,l,y_l,x_l)$. The *row* of that cell, and of the probe, is

```math
X=x_l+(z\bmod 256).
```

The shift puts a request's probes at one level in different rows. There are $h'=h+256$ rows, numbered $0,\ldots,h'-1$, and within one column different cells have different rows.

**Payloads.** Since all columns share the rows, a hint shows only a sum of payloads for each row. We make such sums readable by giving every payload a leading 1, so that one payload is always smaller than a sum of two. After the 1 comes a *tag*, $b_g$ bits of the column number, which indicates where the payload came from. Last comes the fingerprint. With $T=2^{b_g+b_u}$, the payload of $\sigma$ at level $l$ is

```math
P_l(\sigma)=T+(y_l\bmod 2^{b_g})\,2^{b_u}+u\in[T,2T),
```

and the tag of an integer $P\in[T,2T)$ is $\lfloor(P-T)/2^{b_u}\rfloor$. A probe's payload and tag are those of $P_l(\sigma)$.

**Fields.** Rows and payloads are read as elements of $`\mathbb{F}_p`$, with $p=2^{61}-1$. We need $h'\le p$, so that the rows are distinct. So that sums of payloads never wrap around, the parameters also satisfy the *wrap condition* $`2n_{\max}(2T-1)<p`$. The secret point lies in an extension $`K=\mathbb{F}_{p^d}`$ with $2\le d\le 257$; our figures take $d=3$. Sections 1 to 6 fix one parameter set for the whole chain, and Lemma 7 treats a change.

**Hash trees.** We write $\mathsf{H}$ for the ledger's hash, which the check never computes inside a circuit. A tree over an array has a fixed depth $\delta$. Its bottom nodes are $\mathsf{H}(0\Vert\text{leaf})$, or $\mathsf{H}(2)$ at unused positions, and its inner nodes are $\mathsf{H}(1\Vert\text{left}\Vert\text{right})$. The leading label goes in the key of a keyed hash, so an inner node hashes 64 bytes. Leaves are encoded injectively, and the symbols $\pm\infty$ in the pairs of Section 2.1 differ from every value. A *path* is an index, the input of a bottom node and $\delta$ siblings.

A *collision* is two different pairs of a label and data with the same output, so the labels may differ too. With BLAKE3's keyed hash, as in our timings, this asks for collision resistance across public keys, which [our assumption on keyed modes](../../conventions.md#hashes) covers. [Plain calls](../short-proofs/plain-hash-calls.md) avoid it: the label becomes a constant 64-byte prefix, whose compression is stored, so an inner node still takes one compression. A chain, with any further paths and bodies, is *collision-free* if there is no collision among the evaluations of $\mathsf{H}$ needed to check them and to build the trees from the chain's data. We write $\mathrm{Adv}^{cr}$ for a bound on the probability that an adversary outputs data that is not collision-free, and we assume that it is small.

**Lemma 1 (paths).** Without a collision, a path that verifies against the root of an array shows the true input at its index and the true siblings. Recomputing the path with a new input then gives the root of the array changed at that index. Two arrays of the same depth with the same root are equal.

*Proof.* Go down from the root. If the path's value at a node is the true one, then the pair that it hashed is the true pair of children, or collides with it. So every sibling is true, and so is the input at the bottom. Changing one position changes only the nodes above it, and these are computed from the true siblings. Finally, every path of a second array verifies against the common root, so it shows the input of the first. ∎

## 2. Construction

We define validity first, as a public property of the chain, in terms of the sums of payloads that a hint will show. Hints and the secret come afterward, as the way in which a validator learns those sums.

### 2.1 What a block commits to

A miner has a few choices to make. It must say where each new value goes. It must also keep the sums readable: if two probes in one row both meet occupied cells, the two payloads add and the validator can read neither. So the miner may split the probes into $g$ *groups*, each with its own hint, or take a probe out and answer it with a receipt.

For each request, the block commits to an *item*, which adds three fields to $(\sigma,a,b)$.

- A *placement* $\pi$. For a stored request this is level 0, level 1, or $\mathrm{ov}$ for the overflow tree defined below. For a probe-only request it is $\bot$.
- A *class* for each of its probes: either *receipt* or a group number $`\gamma\in\{1,\ldots,g\}`$.
- A *path flag* for each epoch $z\in[a,b]$. When set, it promises a proof that $\sigma$ is absent from that epoch's overflow tree.

The default is $\pi=0$, group 1 and no flag, so only exceptions are encoded. Items stay on chain. They are ordered by $(\sigma,a,b)$, and then by position in the ledger's list. The *record* of an item with $`\pi\in\{0,1\}`$ is $`(\pi,y_{\pi},x_{\pi},u)`$, which is all that the table knows of it.

The block's *evidence* is one byte string that lists exactly the receipts and paths required by rules N3 and N4 below, by item, epoch and level. It may be pruned later. The header commits to four things.

- $R_t$, the root of the tree of depth $`\lceil\log_2n_{\max}\rceil`$ over the ordered items.
- $J_t$, the root of the tree of depth $`\lceil\log_2n_{\max}\rceil-4`$ whose leaves are chunks of 16 consecutive records, in sorted order. An *opening* under $J_t$ is a path to a chunk, together with one record of that chunk.
- $E_t=\mathsf{H}(3\Vert\text{evidence})$.
- The root and count of the overflow tree of epoch $e(t)$, after the block.

A *body* is the ledger's body, the items and the evidence. It *matches* a header if it reproduces the ledger's commitment, $R_t$ and $E_t$. Two bodies that match one header are equal or give a collision, by Lemma 1 and because the ledger's commitment hashes an injective encoding.

**The state of the tables.** The *occupants* of a cell $(z,l,y,x)$ on a chain are the items in blocks of epoch $z$ with $\pi=l$, $y_l=y$ and $x_l=x$. The *overflow set* $O_z$ holds the values of the items in those blocks with $\pi=\mathrm{ov}$. When block $t$ is judged, occupants and overflow sets are those of the chain before $t$.

Whenever a probe of group $\gamma$ in row $X$ meets an occupant in its cell, that occupant's payload, at the probe's level, is a *term*. The integer $`D_{\gamma,X}`$ is the sum of these terms. It will be the coefficient of the double pole at $X$.

A probe *looks busy* if its class is receipt, or if the sum $`D_{\gamma,X}`$ for its group and row lies in $[T,2T)$ and has the probe's tag. An empty cell can look busy, when another probe in the same group and row meets an occupant with the same tag. The tag is there to make that rare.

**The overflow tree.** A value whose two cells are both taken goes into an indexed Merkle tree, the structure of [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263). Its leaves are the gaps between consecutive members, so one path shows that a value is absent.

Each epoch has such a tree, of depth $\delta_O$ with $`2^{\delta_O}>Ln_{\max}`$, and a count $n_O$. At the start, $n_O=0$ and position 0 holds the pair $(-\infty,+\infty)$. A *gap path* for $\sigma$ is a path to a pair $(lo,hi)$ with $`lo<\sigma<hi`$. An *insertion* of $\sigma$ splits that gap in two steps. A gap path is shown against the running root, and its leaf is replaced by $(lo,\sigma)$. Then a path to the unused position $n_O+1$ is shown against the new root, and that position is set to $(\sigma,hi)$. The count rises by one.

For uniform values, these fallbacks see little use. At the lower load, 0.4% of values go to level 1, and about 70 per epoch overflow.

### 2.2 Validity

A block is a header with a matching body. It is *valid* if it meets the eight rules below, and a chain is valid if all its blocks are.

The *direct rules* are checked without the sketch or a hint. The ledger's own rules, as far as they depend on the chain alone, count as part of N1, and are taken to hold in Theorem 1(b).

- **N1 (form).** The items match the ledger's requests and are in order, $J_t$ is correct, and the block's weight (Section 2.5) is within the limit.
- **N2 (no clash within the block).** Stored items have distinct values. Items with $`\pi\in\{0,1\}`$ have distinct cells $`(e(t),\pi,y_{\pi},x_{\pi})`$. We say that these cells are *taken in the block*.
- **N3 (receipts).** Each probe $(\sigma,z,l)$ of class receipt has a receipt from some block $`t'<t`$ of the chain with $e(t')=z$, which shows that another value occupies its cell. A *record receipt* is an opening under $`J_{t'}`$ of a record $(l,y_l,x_l,u')$ with $u'\ne u$. A *value receipt* is a path under $`R_{t'}`$ to an item with $\pi=l$, the same $(x_l,y_l)$ and a value $\sigma'\ne\sigma$.
- **N4 (overflow).** Each item flagged at epoch $z$ has a gap path for $\sigma$ against the overflow root of $z$ before the block. For an item with $\pi=\mathrm{ov}$ and each level $l$, the probe $(e(t),l)$ has class receipt or its cell is taken in the block. These items are inserted in item order, and the result is the root and count in the header.

The *group rules* depend on the sums $`D_{\gamma,X}`$.

- **G1 (one term per row).** Every $`D_{\gamma,X}`$ is 0 or lies in $[T,2T)$.
- **G2 (no match).** No probe of group $\gamma$ in row $X$ has payload $`D_{\gamma,X}`$.
- **G3 (placement in a free cell).** If an item has $`\pi=l\in\{0,1\}`$, its probe $(e(t),l)$ does not look busy.
- **G4 (overflow is consulted).** If both probes of an item at epoch $z$ look busy, the item is flagged at $z$.

### 2.3 Hints

Divide each probed column's function by $Z-X$, as in the small example, and add the results over a group $\gamma$. This gives

```math
\Phi_{\gamma}(Z)=\sum_{\text{probes of }\gamma}\ \sum_{\text{occupants in its column}}\frac{P'}{(Z-X)(Z-X')}\in\mathbb{F}_p(Z),
```

where $X$ is the probe's row, and $X'$ and $P'$ are the occupant's row and payload. A *vector hint* is a pair $`c,D\in\mathbb{F}_p^{h'}`$, with $D$ sent sparsely, as its nonzero entries in strictly increasing order of rows. Entries are integers in $[0,p)$, so a hint has one encoding. (If a row could be listed twice, the test below could add two entries of which the group rules read one.) The hint is *canonical* if it is the true expansion:

```math
\Phi_{\gamma}(Z)=\sum_X\frac{c_X}{Z-X}+\sum_X\frac{D_X}{(Z-X)^2}.
```

When a group has few probes, it is shorter to send their columns outright. A *list hint* for a column is a list of pairs $(X',u')$ with $`0\le X'<h'`$ and $`0\le u'<2^{b_u}`$, in strictly increasing order of rows. Together with the column, these fix the payloads $P'$. A list hint is canonical if it is the list of the column's occupants.

A group is covered by one vector hint, or by list hints for all the columns that it probes, and peers send whichever form is shorter. A *hint set* names a block and covers each of its groups. It is canonical if all its hints are. The block does not commit to its hints, for a reason given in Section 5.

**Computing a hint.** A holder keeps the list of occupants of every column, and takes each pair of a probe and an occupant of its column in turn. If $X=X'$, it adds $P'$ to $D_X$. Otherwise it computes $s=P'/(X-X')$ from a table of inverses, adds $s$ to $c_X$ and subtracts it from $`c_{X'}`$. The result is additive over probes and over columns, so holders can divide the columns among themselves and add their vectors. A holder needs no hint for its own validation, since one lookup per probe gives it $D$.

**Dated columns.** To produce a record receipt, a holder must rebuild part of an old tree $J_t$. So it also keeps the height at which each occupant was placed. These *dated columns* are just the records of all kept blocks, in another order. For each block, the holder keeps the nodes of $J_t$ that cover 256 records or more, and the first cell of each run of 256. To open a record, it collects the occupants of that height from the columns that the run spans, and rehashes four levels. A run that spans over 16 times the $`256\,v_0/n_{\max}`$ columns usual in a full block is stored explicitly. Record receipts therefore need no raw values.

### 2.4 The validator

**State.** A validator draws $r$ uniformly from $`K\setminus\mathbb{F}_p`$, so that $r$ is never a row, and keeps it secret. It has a *final* block, at a height $f$ that only moves up, and its highest tip so far is at most $f+\phi$. The blocks that it currently accepts form one chain, which passes through the final block and ends at its tip. It stores the table $W[X]=1/(r-X)$. For every column of every epoch $z\ge\kappa(f)$, it stores the *sketch entry*

```math
S_{z,l}[y]=\sum_{\text{occupants}}P'\,W[X'].
```

It also stores the roots $`R_{t'}`$ and $`J_{t'}`$ and the overflow roots for those epochs, and the records of its blocks above $f$, which we call *undo records*. Accepting a block adds $`P\,W[X]`$ to one sketch entry for each record, and undoing the block subtracts it. Since $\kappa$ never decreases, every epoch that a descendant of the final block can probe is kept.

**The test.** A vector hint *passes* if

```math
\sum_{\text{probes of }\gamma}S_{z,l}[y]\,W[X]=\sum_Xc_XW[X]+\sum_XD_XW[X]^2.
```

A list hint passes if $`S_{z,l}[y]=\sum P'W[X']`$, summed over the list. All $d$ coordinates are compared at once and in constant time.

**Judging a block.** The validator takes four steps.

1. It checks that the body matches the header. If not, it discards the body and blames only the peer.
2. It moves its state to the parent block, undoing accepted blocks if the parent is below its tip, and checks N1 to N4. A block that is undone counts as unjudged again, and so does any block that had passed or been suspended on an earlier tip.
3. It tests the hints of one hint set at a time, and drops any peer whose hint fails.
4. If all hints of a set pass, it reads $D$ from them, as integers in $[0,p)$, and checks G1 to G4. If they hold, the block has *passed*. If they fail, the block is *suspended*.

Until the block has passed, the validator keeps testing other hint sets. It *rejects* a block for good only if a matching body fails a direct rule, or on a fraud proof (Section 5). Suspension is deliberately weaker, so that someone who has learned $r$ cannot turn the validator against a valid block permanently.

**The fork rule.** Without a hint, a validator cannot tell whether a block is valid. Suppose that it simply followed the best chain that it had accepted. Then while one hint was withheld, a miner with any share of the work could lead it down a minority fork, supplying hints along the way. So the validator also counts the work of chains that it has not been able to judge.

A known chain of headers is *open* if none of its blocks is rejected. It may contain unjudged and suspended blocks, and it may fork below $f$. A block is *uncontested* if it lies on every open chain of most work.

- The validator judges exactly those headers that have an accepted parent, descend from the final block, have height at most $f+\phi+1$, and lie on an open chain of most work.
- It *accepts* a passed, unrejected block whose parent is its current tip, if the block has height at most $f+\phi$. It accepts one of height $f+\phi+1$ only when that block's ancestor at $f+1$ is uncontested, and that ancestor becomes final.
- It *reports* a block $B$ as confirmed at depth $\omega_B$ only if $B$ is uncontested and lies under work $\omega_B$ in an accepted open chain.
- It relays, and builds on, accepted blocks only.

The first clause keeps it from judging lighter chains. Since it drops side branches, it could otherwise be moved back and forth between two chains without making progress.

**Randomness.** The point $r$, like the key $\mu$ and the shares of Section 6, comes from the system's random source and never from a recoverable seed. If these values are derived pseudorandomly, Theorems 2, 3(a) and 4 become computational, and each use needs its own label (chain, parameter set, field, role, holder and attempt). A system's source usually works this way, by expanding a short internal key. For an ideal expansion of a secret 256-bit key, the bounds of Theorems 2 and 4 gain $`q_H\,2^{-256}`$ against $q_H$ classical queries. Against quantum queries they at most double and gain $`8q_H^2\,2^{-256}`$, by Lemma K1 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md). Theorem 3(a) multiplies these terms by $2^{\omega}$ too.

A point shared with a test network is not fresh. A faulty generator deserves special care: honest hints pass for every $r$, so the fault shows no symptom, and every validator running that software shares it.

### 2.5 Weight

Exceptions cost everyone bytes and time, so they count toward the block's size limit, or *weight*. We call the weight that the ledger assigns per value a *unit*. The check adds fixed amounts, which depend only on the items.

- A group weighs as much as a dense hint, $h'(62+b_g+b_u)$ bits.
- A receipt or a path flag weighs as much as the longest encoding of its path.
- A placement at level 1 weighs two extra units, and one in the overflow tree weighs two extra units and two paths.
- Each probed epoch beyond the second has a fixed weight.

A transaction's minimum fee does not depend on these amounts, so a signed transaction never turns invalid because its cells were taken. The miner bears the weight, and may delay the transaction. These constants are a first choice, not an optimum. Weight is also free in a block that is not full, unless the fee rules burn something for it, and such a rule is an open problem.

In the worst case, the evidence of Theorem 1(b) takes 6.3 kB per value at the lower load. A limit of 7.2 MB therefore admits any single transaction of up to 1,000 values. (At the higher load, 8.6 kB and 3.6 GB admit 400,000.) The limit of 7.2 MB does not always leave room for an aggregate, or for [the largest bundle](../../conventions.md#working-values), a single transaction of 8,191 values. About 8,000 values, as in that bundle or in an aggregate of some 900 transactions, can need about 50 MB, and then cannot be mined while the occupied cells lie in their range.

## 3. The rules refuse exactly the repeats

A repeated value would have to get past its earlier copy, which sits either in a cell or in the overflow tree. If the copy is in a cell, the repeat probes that cell and meets its own payload. If the copy overflowed, then both of its cells are occupied, so G4 sends the repeat to the overflow tree, where it has no gap path. Three lemmas make this precise.

**Lemma 2 (decoding).** Suppose that the items of block $t$ match the ledger's requests, and that every cell has at most one occupant before the block. Then each probe gives at most one term, and $`D_{\gamma,X}<p`$. Moreover, $`D_{\gamma,X}=0`$ exactly when there is no term, and $`D_{\gamma,X}\in[T,2T)`$ exactly when there is one term, which then equals $`D_{\gamma,X}`$.

*Proof.* The first claim follows from single occupancy. A range has at most 256 epochs, so the probes of one request at one level have distinct rows. A row thus has at most $`2n_{\max}`$ probes, and its sum is at most $`2n_{\max}(2T-1)<p`$. A sum of $k\ge 1$ terms lies in $[kT,2kT)$, so it is nonzero, and it is below $2T$ only for $k=1$. ∎

**Lemma 3 (occupied cells look busy; single occupancy).** (a) Under the hypotheses of Lemma 2 and G1, a probe whose cell is occupied looks busy. If the probe is in a group, $`D_{\gamma,X}`$ is its occupant's payload. (b) On a valid chain, every cell has at most one occupant.

*Proof.* (a) A probe of class receipt looks busy by definition. A probe in a group gives a term. By G1 and Lemma 2, that is the only term of its group and row, so $`D_{\gamma,X}`$ is the occupant's payload. The occupant has the probe's $y_l$, and hence its tag.

(b) Induct on blocks. An item with $\pi=l$ is stored, so it has a probe at $(e(t),l)$. By G3 and (a), that cell was empty before the block, and by N2 no other item of the block takes it. ∎

**Lemma 4 (overflow).** On a valid collision-free chain, the following hold after every block and for every epoch $z$.

- (a) The committed root is that of an array whose positions $0,\ldots,n_O$ hold exactly the pairs of consecutive elements of $`\{-\infty\}\cup O_z\cup\{+\infty\}`$. The other positions are unused.
- (b) If $\sigma\notin O_z$, a gap path for $\sigma$ exists. If $\sigma\in O_z$, none verifies without a collision.
- (c) If $\sigma\in O_z$, both cells of $\sigma$ at epoch $z$ are occupied.

*Proof.* (a) Induct on insertions. By Lemma 1, the gap path shows a true pair with $`lo<\sigma<hi`$, and the two updates give the root of the array in which that pair is replaced by $(lo,\sigma)$ and $(\sigma,hi)$.

(b) A value outside $O_z$ lies strictly between two consecutive elements. No element of $O_z$ does, and by Lemma 1 a path that verifies shows a true pair.

(c) Consider the block that inserted $\sigma$. By N4, at each level either the cell is taken in that block or there is a receipt. By N3, N1 and Lemma 1, a receipt shows a true occupant or its record. Occupants are never removed along a chain. ∎

**Theorem 1 (exactness).** (a) Every block of a valid collision-free chain is repeat-free.

(b) Take a valid collision-free chain, and a ledger's body for the next height whose requests are repeat-free. Then, whatever was stored before, there are items, receipts and paths that, with a header that commits to them, satisfy all the rules except possibly the weight limit. They use at most one group, with $D=0$, at most two receipts and one gap path per request and probed epoch, and at most one insertion per stored request. A value receipt is needed only where the occupant has the same fingerprint $u$.

*Proof.* (a) N2 makes the stored values distinct. Suppose that block $t$ has a request $(\sigma,a,b)$, and that a block $`t'<t`$ with $z=e(t')\in[a,b]$ has a stored item $\iota$ with value $\sigma$.

First let $\iota$ have $`\pi=l\in\{0,1\}`$. The request's probe $(z,l)$ has the cell of $\iota$, and $\iota$ is that cell's only occupant by Lemma 3(b). If the probe has a receipt, then by N1 and Lemma 1 the receipt shows $\iota$ or its record. So $\sigma'=\sigma$ or $u'=u$, which contradicts N3. If the probe is in a group, Lemma 3(a) gives $`D_{\gamma,X}=P_l(\sigma)`$, which contradicts G2.

Now let $\iota$ have $\pi=\mathrm{ov}$, so that $\sigma\in O_z$. Both cells are occupied by Lemma 4(c), so both probes look busy by Lemma 3(a), and the item is flagged at $z$ by G4. The gap path required by N4 then contradicts Lemma 4(b).

(b) Give class receipt to each probe whose cell is occupied. The occupant was stored at an epoch in the request's range, so its value differs from $\sigma$. Thus N3 can be met, by a record receipt if $u'\ne u$ and by a value receipt otherwise. Put all other probes in group 1. There is no term, so $D=0$, G1 and G2 hold, and a probe looks busy exactly when it has a receipt. Flag an item at each epoch $z$ where it has two receipts, which meets G4. Since $\sigma\notin O_z$, Lemma 4(b) gives the gap path.

Now go through the stored requests in order. Place each at the first level whose probe at $e(t)$ is in the group and whose cell no earlier request took, and at $\mathrm{ov}$ if there is no such level. Then N2 and G3 hold, and each level of an overflow item has a receipt or a taken cell. An overflow item's value is neither in $`O_{e(t)}`$ nor among those inserted earlier in the block. The array has room, since an epoch has at most $`Ln_{\max}`$ insertions. So the insertion exists, by the argument of Lemma 4. ∎

An honest miner usually needs far fewer receipts than this proof uses. One term per row is allowed, so it leaves occupied cells in the group. It gives a record receipt to each further term of a row, or opens another group when that weighs less. It cannot count on deferring an awkward request, because it includes an aggregate of many transactions whole or not at all.

A term that stays in the group can make an empty cell look busy. Usually this at most moves a value to level 1. But if both of an item's probes at some epoch would then look busy, the miner gives that term a receipt too. This weighs less than the gap path that G4 would demand, and in the current epoch it frees the cell for the value. The miner frees a cell in the same way when the value's other cell is taken in the block.

## 4. A false hint is almost always caught

It remains to show that the validator learns the true sums $`D_{\gamma,X}`$. A rational function has only one expansion in partial fractions, so each group has exactly one right vector hint. Any other differs from it by a nonzero rational function, which has few roots, and it passes only if $r$ is one of them.

**Lemma 5 (canonical hints).** Let the parent chain be valid, and let the block's items match the ledger's requests.

- (a) The functions $1/(Z-X)$ and $1/(Z-X)^2$, for $`0\le X<h'`$, are linearly independent over $`\mathbb{F}_p`$.
- (b) Each group has exactly one canonical vector hint. The holder's procedure computes it, and its $D_X$ is the integer $`D_{\gamma,X}`$.
- (c) Canonical hints pass for every $r$.
- (d) A non-canonical hint passes for at most $2h'-1$ values of $r$.
- (e) Fix a group and a column. Let $a_X$ count the group's probes in row $X$ of that column, and let $b_X$ be the payload there, or 0 if the cell is empty. Put $k(\delta)=1/\delta$, with $k(0)=0$, and $`(k*b)_X=\sum_Yk(X-Y)b_Y`$. Then the column adds $`a_X(k*b)_X+b_X(k*a)_X`$ to $c_X$. If a pair of a probe and an occupant costs $\tau_1$, and a column done by convolution costs $\tau_2$, then $m$ probes in $g$ groups against $\Lambda$ occupants cost at most $`\sqrt{\tau_1\tau_2\,g\,m\,\Lambda}`$.

Part (e) protects the holder. Users who grind many values into one column can make the number of pairs grow quadratically, and the holder then handles that column by convolution.

*Proof.* (a) Let $\sum\alpha_X/(Z-X)+\sum\beta_X/(Z-X)^2=0$. Multiply by $(Z-X)^2$ and set $Z=X$ to get $\beta_X=0$. Then multiply by $Z-X$ and set $Z=X$ to get $\alpha_X=0$.

(b) For $X\ne X'$,

```math
\frac{P'}{(Z-X)(Z-X')}=\frac{P'}{X-X'}\Big(\frac{1}{Z-X}-\frac{1}{Z-X'}\Big).
```

A pair with $X=X'$ is a probe with an occupant of its own cell, which gives a term. So the procedure yields a canonical hint with $`D_X\equiv D_{\gamma,X}`$ modulo $p$. The two are equal because $`D_{\gamma,X}<p`$, by Lemmas 2 and 3(b), and (a) gives uniqueness.

(c) No denominator vanishes at $`r\notin\mathbb{F}_p`$. The left side of the vector test is $`\Phi_{\gamma}(r)`$, and the list test is the definition of $S$.

(d) Let $\Pi=\prod_X(Z-X)$. A vector hint passes exactly when the difference between its expansion and the canonical one vanishes at $r$. That difference is nonzero by (a), and $\Pi^2$ times it is a nonzero polynomial of degree at most $2h'-1$. A list has at most one payload per row, and payloads are distinct nonzero residues. So two different lists differ in the coefficient of some $1/(Z-X)$, and $\Pi$ times their difference is a nonzero polynomial of degree below $h'$.

(e) A probe in row $X$ adds $b_Y/(X-Y)$ to $c_X$ for each $Y\ne X$. For each probe in a row $Y\ne X$, an occupant in row $X$ subtracts $b_X/(Y-X)$ from $c_X$, which is to add $b_Xk(X-Y)$. A group and column with $m_i$ probes and $\ell_i$ occupants cost $\min(\tau_1m_i\ell_i,\tau_2)\le\sqrt{\tau_1\tau_2m_i\ell_i}$. Cauchy–Schwarz, with $\sum m_i=m$ and $\sum\ell_i\le g\Lambda$, gives the bound. ∎

The convolutions are fast in this field. Since $p+1=2^{61}$ and $h$ is a power of two, $`\mathbb{F}_{p^2}=\mathbb{F}_p(i)`$ has roots of unity of order $2h$. As $k$ takes values in $`\mathbb{F}_p`$, one forward and one inverse Fourier transform, applied to $a+ib$, give both convolutions.

**Many tests with one secret.** The validator keeps the same $r$ from block to block, and everyone sees which hints pass. One might fear that these answers slowly give $r$ away. But until a wrong hint first passes, each answer is one that the sender could have predicted from public data.

In the *soundness game*, an adversary interacts with one validator, which starts from the empty chain. (Section 6 treats a later start.) The adversary plays all miners, holders, peers and other validators, and may know their secrets. It adaptively sends blocks, hints and fraud proofs, and also batches of unmined transactions, which are tested like blocks. It sees every decision to pass, accept, suspend or reject. The validator runs at most $q$ tests, counting every hint, including those for valid blocks. A *false pass* is a non-canonical hint that passes. Let

```math
\varepsilon_0=\frac{2h'-1}{p^d-p}.
```

**Theorem 2 (soundness).** For any adversary, even an unbounded or quantum one, a false pass has probability at most $q\varepsilon_0$. Without a false pass, the validator accepts only valid chains and suspends only invalid blocks. Hence it accepts a block that is not repeat-free with probability at most $q\varepsilon_0+\mathrm{Adv}^{cr}$. For several validators, the bounds add.

*Proof.* Consider an ideal validator that keeps the occupants, has no $r$, and lets a hint pass exactly when it is canonical. On a valid parent, it reads the true $`D_{\gamma,X}`$, by Lemma 5(b) or from exact lists, so it evaluates G1 to G4 as defined. A block is accepted, or stays suspended, only on the tip on which it was judged. So by induction, this validator accepts only valid chains and suspends only invalid blocks.

Run the game with the ideal validator, and draw $r$ independently. As long as $r$ is not a passing value for any non-canonical hint tested so far, the real validator gives the same answers, by Lemma 5(c), and its sketch matches the ideal state. So the probability of a false pass in the real game is the probability that, in the ideal game, $r$ is a passing value for one of at most $q$ non-canonical hints. These hints are classical messages, independent of $r$. Lemma 5(d) and a union bound give $q\varepsilon_0$.

The bound on repeats follows from Theorem 1(a), with a collision finder that runs the game and builds the trees from the blocks. ∎

The adversary cannot try a hint offline, so $q$ counts only what the validator actually processes. The term $\mathrm{Adv}^{cr}$ comes from receipts and overflow paths, and is small only for bounded adversaries. For an ideal hash with 256-bit output and $q_H$ queries, the collision finder's included, it is at most $q_H^2/2^{257}$ classically and [of order $q_H^3/2^{256}$](../quantum-proofs/quantum-oracle-kit.md) for quantum ones, that is, 128 and about 85 bits of security. So the hash sets the level against repeats, since even for $q=2^{40}$ the term $q\varepsilon_0$ is only about $2^{-128}$ at the lower load and $2^{-122}$ at the higher.

The game has no side channels. In an implementation, the indices into $S$ and $W$ are public, but the arithmetic on their contents must be free of branches.

## 5. When the secret leaks

Whoever knows $r$ can forge hints for our check. The test is only $d$ linear equations over $`\mathbb{F}_p`$, and the sender chooses $h'$ coefficients $c_X$. So the sender can claim any $D$ and solve for a $c$ that fits. By claiming $D=0$, a miner can hide one block's double spend from every validator whose point it knows, serving each its own hint. A copy of a validator's data directory, whether a backup, a clone or a snapshot, is enough. This risk is new, since reading a full validator's store of raw values gains an attacker nothing.

Two things limit the harm. The fork rule keeps the validator from confirming a block that is off the heaviest chains. And validity is a public property, so a violation can be shown to everyone with a few Merkle paths.

**Fraud proofs.** The building block is a *hit*, which exhibits one term. A hit for block $t$ consists of a path under $R_t$ to an item, a choice of one of the item's probes $(z,l)$ that is in a group, and an opening of a record $(l,y_l,x_l,u')$ under $`J_{t'}`$, where $`t'<t`$ is on the chain and $e(t')=z$. The hit's group and row are the probe's, and its payload $P'$ is that of the record. A probe is *shown busy* if its class is receipt, or if a hit is given with its group, row and tag.

A *fraud proof* against block $t$ has one of five types. The first four match the group rules, and the fifth shows a repeat outright. We count size in *leaves*, each an item with its path or an opened record.

| Type | Shows a violation of | Contents | Leaves, at most |
|-|-|-|-|
| 1 | G1 | Two hits on different probes with the same group and row | 4 |
| 2 | G2 | A hit, and a probe with the hit's group, row and payload | 3 |
| 3 | G3 | An item with $`\pi=l\in\{0,1\}`$ whose probe $(e(t),l)$ is shown busy | 3 |
| 4 | G4 | An item, and an unflagged epoch of its range at which both probes are shown busy | 5 |
| 5 | Repeat-freeness | An item $(\sigma,a,b)$ of block $t$, and a stored item with value $\sigma$ in a block $`t'<t`$ of the chain with $a\le e(t')\le b$ | 2 |

Types 1 to 4 can be built from block $t$ and dated columns alone, and we call a holder that looks for them a *watcher*. A validator that verifies a fraud proof rejects block $t$ and its descendants. A fraud proof takes a few kilobytes (Section 9.1).

The next theorem has three strands. Parts (a) to (c) say what a leak gives the attacker, (d) and (e) say that fraud proofs work, and (f) and (g) say what a validator can rely on even when its point is public. A sketch is *exact* if its entries are the sums of Section 2.4 over the chain's true occupants.

**Theorem 3 (leakage).**

- (a) *Partial leak.* If the adversary of Section 4 also learns, adaptively, a total of $\omega$ bits computed from the validator's state, a false pass has probability at most $2^{\omega}q\varepsilon_0$.
- (b) *Full leak.* Take $k$ points $`r_1,\ldots,r_k\in K\setminus\mathbb{F}_p`$ with $dk\le h'$, a group with canonical hint $(c,D)$, and any $D'$. Linear algebra gives a single $c'$ such that $(c',D')$ passes at all $k$ points. If $`dk<h'`$, there is also a passing $(c',D)$ with $c'\ne c$.
- (c) *One entry.* One entry of $W$ determines $r$. On a valid chain, the sketch entry of a column with $\ell\ge 1$ occupants confines $r$ to at most $\ell$ known values. From it, for any chosen $D'$, one can compute at most $d$ hints of which at least one passes.
- (d) *Fraud proofs are sound.* If the chain up to and including block $t$ is valid, no fraud proof against $t$ verifies without a collision.
- (e) *Fraud proofs are complete.* If the chain before $t$ is valid, and block $t$ meets N1 to N4 but is invalid, then a proof of type 1 to 4 exists. On any chain whose blocks meet N1 and N2, a block that is not repeat-free has a proof of type 5.
- (f) *Valid blocks pass.* Let $r$ be arbitrary, leaked or not, let the validator start from an exact sketch, and let there be no collision. Then the validator never rejects a header of a valid chain. While it is judging such a header, the block passes once its body and a canonical hint set arrive. Two different passing vector hints for one group, or lists for one column, show the validator that a false pass has occurred.
- (g) *Forks.* In the setting of (f), let $C'$ be a valid chain whose headers the validator knows. Suppose that it reports a block $B\notin C'$ at depth $\omega_B$, or makes $B$ final under $\phi$ passed blocks of work $\omega_B$. Then it knows a chain of headers that is strictly heavier than $C'$ and has work at least $\omega_B$ above $B$. Also, if $C'$ contains the final block and stays the only open chain of most work, the validator accepts all of $C'$ once its bodies and canonical hint sets arrive.

*Proof.* (a) Let a second adversary guess a uniform $\omega$-bit string, and run the first with that string in place of the leak. For every outcome of the leaking run, the guess equals the leaked string with probability $2^{-\omega}$, independently, and then the two runs coincide. So the second adversary causes a false pass with at least $2^{-\omega}$ times the probability of the first, and Theorem 2 applies to it.

(b) We imitate the missing double poles by simple ones. Let $`M\in\mathbb{F}_p[Z]`$ be the least common multiple of the minimal polynomials of the $r_i$. Its degree is at most $dk\le h'$, and it has no root in $`\mathbb{F}_p`$, so it is coprime to $\Pi=\prod_X(Z-X)$. Write $`\sum_X(D_X-D'_X)/(Z-X)^2=U/\Pi^2`$, and let $`V\equiv U\,\Pi^{-1}\pmod{M}`$ with $`\deg V<\deg M\le h'`$. By Lagrange interpolation, $V/\Pi=\sum_X\alpha_X/(Z-X)$ with $\alpha_X=V(X)/\Pi'(X)$. At each $r_i$ we have $V/\Pi=U/\Pi^2$, so with $c'=c+\alpha$ the right side of the test is the same for $(c',D')$ as for $(c,D)$. For the last claim take $V=M$, which is nonzero, has degree below $h'$, and vanishes at every $r_i$.

(c) First, $r=X+1/W[X]$. Now let the column have rows $`X_1,\ldots,X_{\ell}`$ and payloads $P_i$, which are public, and let $s$ be its sketch entry. Then $r$ is a root of

```math
s\prod_i(Z-X_i)-\sum_iP_i\prod_{j\ne i}(Z-X_j)\in K[Z].
```

This polynomial has degree at most $\ell$, and it is nonzero because its value at $X_1$ is $`-P_1\prod_{j\ne 1}(X_1-X_j)`$. Split its roots outside $`\mathbb{F}_p`$ into sets of at most $\lfloor h'/d\rfloor$, and apply (b) to each set. Since $d\le 257$, we have $\ell\le h\le h'-d+1\le d\lfloor h'/d\rfloor$, so $d$ sets suffice.

(d) By Lemma 1 and N1, all the items, indices and records shown are true, so a hit is a term. By Lemma 3(a), a hit has $`P'=D_{\gamma,X}`$, so a probe that is shown busy looks busy. Type 1 gives two terms in one group and row, which contradicts G1 and Lemma 2. Types 2, 3 and 4 contradict G2, G3 and G4, and type 5 contradicts Theorem 1(a).

(e) Every term has a hit, since $R_t$ and the earlier roots are correct. If G1 fails, Lemma 2 gives two terms on different probes, and so a proof of type 1. If G1 holds, each nonzero $`D_{\gamma,X}`$ is one term, so a probe that looks busy can be shown busy with at most two more leaves. A failure of G2, G3 or G4 then gives a proof of type 2, 3 or 4. (In G2, the sum $`D_{\gamma,X}`$ is nonzero because payloads are.) Type 5 restates the definition of a repeat, since N2 excludes a repeat within one block.

(f) For this header and its ancestors, a matching body is the valid one (Section 2.1). Rules N1 to N4 depend only on these bodies and headers, so they hold, and by (d) no fraud proof verifies. The sketch at the parent depends only on the records of the parent chain, so it is exact. By Lemma 5(b) and (c), the canonical hints pass and show the true $D$, and an earlier suspension is not final. Last, the canonical hint is unique, so one of two different passing hints is not canonical.

(g) The chain $C'$ is open, by (f). Let $C$ be the open chain of passed blocks with work $\omega_B$ above $B$, and let $C''$ be an open chain of most work. Since $B$ is uncontested, $C''$ contains $B$, and $C'$, which does not, is strictly lighter. And $C''$ has at least the work of $C$ and shares its prefix up to $B$, so it has work at least $\omega_B$ above $B$.

For the last claim, only blocks of $C'$ are uncontested, so the final block stays on $C'$. Only blocks of $C'$ are judged, so none of them is dropped as a side branch. Take the lowest block of $C'$ above the final block that is not yet accepted. Its parent is accepted and has height between $f$ and $f+\phi$, so the block is judged, and it passes by (f). If it has height $f+\phi+1$, its ancestor at $f+1$ is uncontested. So it is accepted. ∎

**What is left after a leak.** The event in (g), a heavier chain of headers that buries $B$, is the same event that defeats a header-only client at that depth. So against repeats, a validator with a leaked point has the security of such a client. If it does accept an invalid block, a fraud proof against the first such block can bring it back to the chain that full validators follow, because undoing is exact. The proof must arrive while the validator's final block is still on that chain. This allows 128 blocks from the fork point, and an attacker can use them up by starting its branch with valid blocks. The watcher that builds the proof needs the items of the attacker's branch. If the attacker serves them to its victims alone, they reach a watcher only because a validator relays the blocks that it accepts. So recovery needs a watcher with the data, timely delivery and a fork that is not too deep. The fraud proofs of [Al-Bassam, Sonnino and Buterin](https://arxiv.org/abs/1809.09044) ("Fraud and data availability proofs", 2018), for light clients, likewise need an honest full node, timely delivery and available data.

Validators with intact secrets keep the guarantee of Theorem 2 throughout. But if most mining power relies on leaked sketches and no fraud proof arrives, the invalid chain grows. A validator that learns of a leak stays exposed until it rejoins or rotates under a fresh point (Section 6).

**What the fork rule costs.** It buys safety by waiting. Miners that hold the columns will accept and extend a valid block whose hint is withheld, and every sketch validator then stops until someone computes the hint. A heaviest chain that is invalid, or whose bodies are withheld, can also stop it until that chain is rejected or outweighed, where a full validator would go on. Part (g) suggests that false or withheld hints can harm only liveness, provided that honest miners have most of the work and stay on valid chains, and that headers arrive on time. Whether the usual common-prefix bound for proof of work carries over in a formal model of consensus is open.

**Why hints are not committed.** The last claim of (b) is the reason. Suppose that a block committed to $c$, and consider a block with no repeat, the true $D$, and a false $c$ fitted to some leaked points. Those validators would accept it, the others would refuse it, and none of the five fraud proofs would apply. Evidence is the opposite case. If it were not committed, a peer could alter one sibling and make a validator reject a valid block.

Type 5 explains two more choices. If an item did not include its range, type 5 would convict a value that was legally stored again outside that range. If probe-only items were left out of $R_t$, it would miss repeats. [An enumeration over tiny tables](../../code/sets/pole-check/repeat_proof.py) shows both failures.

## 6. Joining, rotation and repair

A sketch depends on its owner's secret, so a new validator cannot copy one from a peer. It must build its own, at a tip that it takes to be valid, as in any start from a snapshot. It gets the roots from the headers, and the undo records from the last $\phi$ blocks. It checks these records against the roots $`J_{t'}`$, and counts the blocks as accepted. There are two ways to get the sketch itself.

**Streaming join.** The validator downloads the records of all kept blocks, checks them against the roots $`J_{t'}`$, and adds $`P\,W[X]`$ for each. Without a collision, the records are true by Lemma 1, so the sketch is exact. If the tip's chain is valid, Theorem 2 holds from there on, with $\mathrm{Adv}^{cr}$ added to the bound on a false pass. No holder is trusted, and $r$ is not exposed.

A holder can serve these records straight from its dated columns. In the order $(z,l,y,x)$, each block's records arrive sorted, so the validator keeps one running tree per block, under 1 kB each, and compares roots at the end. It downloads 3.1 GB at the lower load, against 18 GB of raw values, and 1.6 TB at the higher, against 9 TB. In [a benchmark](../../code/sets/pole-check/bench/src/bin/join.rs), a record takes 26 ns at the lower load and 32 ns at the higher, about four fifths of it for the trees. So we estimate 14 and 9,000 core-seconds for the join.

**Shared join.** The validator can download much less if it lets holders compute the sketch on secret shares. This works because the sketch is linear in the table $W$. We have $S=AW$, where $A$ is the public matrix over $`\mathbb{F}_p`$, indexed by kept columns and by rows, whose entries are the occupants' payloads at the chosen tip. To catch wrong answers, the validator also asks for a secret multiple of the sketch. This is the message authentication code of [Damgård, Pastro, Smart and Zakarias](https://eprint.iacr.org/2011/535).

1. The validator draws $r$ and a uniform $\mu\in K$. It splits $W$ and $\mu W$ into uniform additive shares $`(W_i,W'_i)`$ for $k$ holders, and sends them over private authenticated channels.
2. Holder $i$ returns $`(AW_i,AW'_i)`$.
3. The validator sums the answers to get $(S',S'')$, and aborts unless $S''=\mu S'$. Each new attempt draws everything afresh.

**Theorem 4 (shared join).** Let the chain of the chosen tip be valid, and let the validator check its undo records against the roots $`J_{t'}`$. Suppose that in every attempt one holder answers correctly, and that the shares it receives and the answer it sends stay hidden from the adversary. The adversary controls the other holders, and otherwise plays the game of Section 4. Then the validator accepts $S'\ne S$ with probability at most $p^{-d}$ per attempt. Theorem 2 holds afterward, with $\mathrm{Adv}^{cr}$ and $p^{-d}$ per attempt added to the bound on a false pass. The bound on repeats grows only by $p^{-d}$ per attempt.

*Proof.* The $k-1$ shares that the adversary sees are uniform and independent of $(r,\mu)$. Let $E$ and $E'$ be the sums of its deviations from $AW_i$ and $`AW'_i`$. They are functions of its view, so they too are independent of $(r,\mu)$. The check passes exactly when $E'=\mu E$. If $E\ne 0$, this fixes $\mu$, so it has probability at most $p^{-d}$. Outside that event, the validator accepts exactly when $E=E'=0$, and then $S'=S$. That decision is independent of $r$, so it can be added to the ideal game of Theorem 2. Without a collision, the undo records and the honest holder's matrix $A$ are those of the tip's chain, by Lemma 1, so the ideal validator starts from that valid chain. ∎

Both hypotheses on the holder matter. If all $k$ holders collude, or if one party reads all the channels while $r$ is still in use, the shares sum to $W$, which is a full leak. With $k-1$ holders corrupt, one more channel is enough, and so is the last holder's memory, unless it has erased its shares and answer. Where encryption keeps the channels private, the bounds of Theorem 4 hold for bounded adversaries and gain the advantage against the encryption, so a quantum attacker calls for a post-quantum channel.

The shares must also be fresh. Suppose that our protocol is run with two holders, and that one is sent the same uniform share for both $W$ and $\mu W$, or in two attempts. The other can then subtract its own two shares and [solve for the point](../../code/sets/pole-check/groups_reuse.py). Likewise, encrypting two snapshots of a changing sketch entry with the same additive pad reveals it.

The validator uploads $2h'$ elements of $K$ per holder, and downloads $2k$ vectors the size of its sketch. With two holders, that download is 0.5–0.8 GB at the lower load and 29–43 GB at the higher, against the streaming join's 3.1 GB and 1.6 TB. Each holder makes an unpaid pass over all its columns. With the columns in memory, [the same benchmark](../../code/sets/pole-check/bench/src/bin/join.rs) takes 7.4 ns per occupant at the lower load and 11.4 ns at the higher for the two vectors together, which comes to 4 and 3,200 core-seconds.

**Catching up.** A validator that was offline needs the hints and evidence of the blocks that it missed. Keeping these for a two-epoch window costs a server 1.2 GB at the lower load and 77 GB at the higher. Keeping them for a replay from genesis costs 61 GB and 4.0 TB per year, and nobody is paid to do either. Dated columns can recompute the hints for any block whose window they still hold, at a holder's full cost. When neither source has them, the validator rejoins and takes the tip to be valid. A replay with raw values and no evidence can check that blocks are repeat-free, but cannot check N3 and N4.

**Rotation.** A validator can replace its point without downloading anything, because old epochs leave the window. It starts a second sketch under a fresh point at the first block of an epoch $z_0$, and switches to it once $\kappa(f)\ge z_0$. The new sketch is unused until then and covers all kept epochs afterward. So Theorem 2 applies to it afresh, provided that the chain accepted in the meantime is valid. Insertions double while both sketches are kept. With the two-epoch window, the validator holds up to five epochs' sketches where it otherwise holds up to three: 315 MB at the lower load and 18.1 GB at the higher. Counting the wait for an epoch to begin, the old point stays in use for up to 7.2 days.

**Repair.** A corrupted sketch entry makes the validator fail canonical hints. A column list from a peer cannot repair it, because the damaged entry is the only check on that list. So the validator keeps a private parity entry for every 64 columns, the sum of their sketch entries. This restores an entry that a checksum has located, for 1.6% more state and one more addition per insertion.

## 7. Lower bounds

Doubling the number of columns doubles the sketch and roughly halves a list hint. Must the two always trade against each other? For a statistical check of a single value, by a hint that serves every validator alike, they must, and at our parameters column lists come within a small factor of the best possible trade.

The argument starts from filters. A structure like a Bloom filter, which recognizes $N$ stored values and mistakes a fresh one with probability $\epsilon$, needs about $\log_2(1/\epsilon)$ bits per value. A full epoch's sketch has under 2 bits per value at the lower load, which is possible only because the validator has help. But enough independent validators, taken together, need no help. They can try every possible hint, since a false one is unlikely to fool them all. So their states together form a filter, and must be as large as one.

Below, $H$ is entropy, $I$ is mutual information and $h_2$ is the binary entropy function, all in bits. The first lemma is a form of the filter bound of [Carter et al.](https://doi.org/10.1145/800133.804332) ("Exact and approximate membership testers", 1978).

**Lemma 6 (filter bound).** Let $\Gamma$ be any random variable. Given $\Gamma$, let $`a_1,\ldots,a_N,a^{*}`$ be independent and identically distributed. Let $s$ be a string of $M$ bits, jointly distributed with $(\Gamma,a_1,\ldots,a_N)$, and let $`a^{*}`$ be independent of $s$ given $\Gamma$. Suppose that a procedure on $(\Gamma,s,a)$, possibly randomized, says *present* on $`a^{*}`$ with probability at most $\epsilon$, and *absent* on each $a_i$ with probability at most $\theta\le 1/2$. Then

```math
M\ge N\big((1-\theta)\log_2(1/\epsilon)-h_2(\theta)\big).
```

*Proof.* We have $M\ge I(a_1,\ldots,a_N;s\mid\Gamma)\ge\sum_iI(a_i;s\mid\Gamma)$, by the chain rule and because the $a_i$ are independent given $\Gamma$. Each $I(a_i;s\mid\Gamma)$ is the divergence of the distribution of $(\Gamma,s,a_i)$ from that of $`(\Gamma,s,a^{*})`$. By data processing, this is at least the divergence between the procedure's answers in the two cases, which are *present* with probabilities $\alpha\ge 1-\theta$ and $\beta\le\epsilon$. That divergence is

```math
-h_2(\alpha)+\alpha\log_2\frac{1}{\beta}+(1-\alpha)\log_2\frac{1}{1-\beta}\ \ge\ (1-\theta)\log_2(1/\epsilon)-h_2(\theta),
```

since $h_2$ decreases on $[1/2,1]$. ∎

**The model.** The stored values $A=(a_1,\ldots,a_N)$ are independent and uniform in a finite set. A validator has randomness $\rho$ of any length, independent of $A$, and keeps $M$ further bits $s(A,\rho)$. As a function of $(\rho,s)$, it accepts or rejects a value that comes with a *witness* of at most $w$ bits. We ask for two properties.

- *Completeness.* With probability at least $1-\epsilon$ over $A$ and a fresh uniform value $`a^{*}`$, some witness for $`a^{*}`$ is accepted for all $\rho$.
- *Statistical soundness.* For every $A$, every $i$ and every witness, $a_i$ is accepted with probability at most $2^{-\lambda}$ over $\rho$.

**Theorem 5 (state against witness).** In this model, for every integer $\tau\ge 1$,

```math
M\,\lceil(w+1+\tau)/\lambda\rceil\ge N\big((1-2^{-\tau})\log_2(1/\epsilon)-h_2(2^{-\tau})\big).
```

When the witness is much longer than $\lambda$ bits, this says roughly that $Mw\ge\lambda N\log_2(1/\epsilon)$.

*Proof.* Let $k=\lceil(w+1+\tau)/\lambda\rceil$, and take $k$ independent validators. Let $\Gamma$ be their randomness, and let $s$ be their states, $kM$ bits in all. Say *absent* if some one witness is accepted by all $k$. There are fewer than $2^{w+1}$ witnesses, so for $a_i$ this has probability at most $2^{w+1-\lambda k}\le 2^{-\tau}$. For $`a^{*}`$ it has probability at least $1-\epsilon$. Now apply Lemma 6. ∎

**How close the hints come.** To fit the model, take one epoch with its values placed greedily, and let the witness for a value be its two column lists. Refuse the value if a list shows its fingerprint in its cell. Keep up to 4,096 overflow values in the state and refuse these, or refuse everything if there are more. Last, cap the columns of each level at a length $`\ell_{\max}`$ that is exceeded with probability below $\epsilon/8$. One more bit per column marks those that are too long. Refuse any value with a marked column, and any list longer than $`\ell_{\max}`$. The check is then sound for every $A$.

Two lists of at most $`\ell_{\max}`$ rows differ by a fraction whose numerator has degree below $`2\ell_{\max}`$, so $`\lambda\approx 61d-\log_2(2\ell_{\max})`$. For comparison, the witness can be a vector hint for one group with the value's two probes. The value is refused if $D$ at a probed row is the probe's payload or is at least $2T$, and then $w\approx 61h'$ and $\lambda\approx 61d-\log_2(2h')$. For the first parameter set of Section 9, with $d=3$, [we compute](../../code/sets/pole-check/sizes.py) the following.

| | Lower load | Higher load |
|-|-|-|
| $`\ell_{\max}`$ at levels 0 and 1 | 219 and 19 | 1,262 and 25 |
| $w$ | 7,621 | 42,823 |
| $\lambda$ | 174.2 | 171.7 |
| $\log_2(1/\epsilon)$ | 30.6 | 31.7 |
| Left side of Theorem 5 over its right side | 2.5 | 1.6 |
| The same ratio, with a vector hint as the witness | 340 | 2,500 |

So lists are nearly optimal for one value, and a vector hint is far from it. But a vector hint serves a whole block, and the best trade for a batch of values is an open problem.

Theorem 5 concerns soundness against unlimited computation, and hashing escapes it. With 32 bytes of state, a Merkle path checks one value in 1.0 kB at the lower load and 1.3 kB at the higher, where the lists take up to 1.0 kB and 5.4 kB.

The theorem also uses that one witness serves all $\rho$, so a message from the validator escapes it too. In the polynomial evaluation protocol of [Chakrabarti, Cormode, McGregor, Thaler and Venkatasubramanian](https://doi.org/10.4230/LIPIcs.CCC.2015.217) ("Verifiable stream computation and Arthur–Merlin communication", 2015), the validator keeps the multilinear extension of the stored set at one secret point of $K^{256}$. It sends the line through that point and the value, and checks the restriction that comes back, a polynomial of degree 256. But two such lines meet at the point, so each check uses up a secret.

The filter bound itself still has something to say about all such schemes.

**Corollary 6 (someone must remember).** Let $N$ transactions be drawn independently from one distribution on a pool and submitted, a repeated draw being mined once. Let $`a^{*}`$ be one more draw, on which no state depends. Let $\Gamma$ be everything fixed before the draws, including the pool and the randomness of validators and helpers, but not the coins of the draws. All tests below are made against the states after the $N$ draws. For $\theta\le 1/2$, write $\beta_0=(1-\theta)\log_2(1/\epsilon)-h_2(\theta)$.

- (a) *Static witnesses.* Let a validator keep $M$ bits of later state, and be given only a transaction as it was handed out. If it refuses $`a^{*}`$ with probability at most $\epsilon$, and accepts a replay of each drawn transaction with probability at most $\theta$, then $M\ge N\beta_0$.
- (b) *Retries.* The same holds if a transaction offers any number of alternative values against one state. Here $\epsilon$ bounds the probability that all those of $`a^{*}`$ fail, and $\theta$ the probability that one of a replay's passes.
- (c) *All parties.* Let helpers build the witnesses, and let the two error bounds hold when they are honest. Then the later states of the validator and the helpers together have at least $N\beta_0$ bits.

*Proof.* Apply Lemma 6, saying *absent* when the validator accepts: the transaction in (a), some alternative in (b), and in (c) the transaction with the witness that honest helpers build from their states. ∎

A replay costs an attacker nothing, so the corollary also binds schemes that are only computationally sound. Its hypotheses need a pool of about $N/\epsilon$ candidates or more, since otherwise $`a^{*}`$ too often repeats a mined draw. For a pool of $\xi$ candidates, the bound is therefore at most about $\log_2(\xi/N)$ bits per value.

By (a), if validators keep little state and a transaction is to stay valid for many blocks, someone must update its witness. This is close to a result of [Christ and Bonneau](https://eprint.iacr.org/2022/1478) on stateless blockchains. By (c), the cost of remembering can be moved but not removed. Take a check that treats values as arbitrary strings, as ours does, so that the pool is all 256-bit strings. If it refuses a fresh value only when it equals an old one, then $\epsilon\approx N2^{-256}$. The parties must then hold about 228 bits per value at the lower load and 219 at the higher, which is nearly the raw values. In the pole check, the archive that serves value receipts bears this cost. A closed epoch's columns, without heights, are themselves a filter for the values placed in them, with $\epsilon$ of $2^{-31}$ to $2^{-32}$. They take about 2 bits per value more than (c) requires.

## 8. Ledgers and variants

### 8.1 A two-epoch window

Let the ledger check every published value against the current and the previous epoch, as Tachyon does. Take $\kappa(t)=\max(0,e(t)-1)$, and one stored request $(\sigma,\kappa(t),e(t))$ per value. By Theorems 1 and 2, a validator accepts only blocks that meet the ledger's rule, except with probability $q\varepsilon_0+\mathrm{Adv}^{cr}$, and every block that meets it can be made valid, up to weight. The validator keeps two epochs' sketches, and three for the first $\phi$ blocks of an epoch. It must also sort each block and build two trees over it.

Wallets hardly notice. Their proofs and published values do not change, and they keep no new state. Items, evidence and hints are computed from published values by parties who hold no wallet secret, so they reveal nothing further. Wallets need just one new rule: never fetch a value's column before handing the value out, since the column number is part of the value.

As the load grows, a ledger will want larger tables. It can change them between epochs.

**Lemma 7 (changing parameters).** Keep $p$ and $d$. Let the chain before each epoch $z$ fix, by a rule that validators compute directly, a bound $`n_{\max}`$ for the blocks of $z$ and a parameter set, consisting of $h,v_0,v_1,b_g,b_u$ and the positions of the bit fields. Let the probes and records of epoch $z$ take their cells, fingerprints, payloads and tags from that set, and let its overflow tree and the trees of its blocks have the depths of Section 2.1 for that bound. Let N1 also require that the probes of a group all have epochs of one set, whose $h'$ is the length of the group's vector hints. Let each set meet the conditions of Section 1, with the wrap condition for the $`n_{\max}`$ of every block that can probe it. Then Sections 3 to 6 hold, with the largest $h'$ in use in $W$, $A$ and $\varepsilon_0$, and the group's own $h'$ in Theorem 3(b). The $d$ hints of Theorem 3(c) become $\lceil\ell/\lfloor h'/d\rfloor\rceil$, and Theorem 1(b) uses one group per set.

*Proof.* A probe and the occupants of its column share an epoch, and hence a set. All the terms and probes of a group share $T$, the definition of the tag and the fields $x_l$, so Lemma 2 and G1 to G4 read as before, group by group. Lemmas 3 to 5 and Theorems 1 to 4 otherwise use the parameters in three ways only. They compare a probe with an occupant of its cell, under one set. They count rows. And they need room in the trees, each of which belongs to one block or one epoch and has the depth for it. In Theorem 1(b), put each probe of an empty cell in the group of its set. ∎

The conditions on groups and on wrapping both matter in a move between our two loads, where the first set of Section 9 goes from $T=2^{35}$ to $T=2^{33}$. Four of the smaller payloads always sum into $[2^{35},2^{36})$. A group that mixed the two sizes would read them as one large payload, and could miss a repeat among them. And $T=2^{35}$ breaks the wrap condition at the $`n_{\max}`$ of the higher load. So the set changes first, and $`n_{\max}`$ stays at most $2^{24}$ until no block can probe an epoch of the old set, which with a two-epoch window takes one epoch.

### 8.2 Era identifiers behind a frontier

[Routed nullifiers](routed-nullifiers.md) are our hash-based way to prove that a note was not spent long ago. Each spend publishes an *entry*. This holds an *identifier*, which stays the same for a long run of epochs called an *era*, and a short *label* for each of a few overlapping intervals of epochs. When an interval is over, its entries are sorted into a Merkle tree, a *tile*. The tiles reach up to an epoch called the *frontier*. A spender proves absence from the tiles, and validators check the later epochs against a window of raw entries.

Here we replace that window by sketches, and each spend asks about the epochs that its proof leaves open. Suppose that era 1 begins at epoch 126, and that a spend in epoch 127 has proved absence below epoch 124. It then asks that its value for era 1 be absent from epochs 126 and 127. It also asks, in a probe-only request, that its value for era 0 be absent from epochs 124 and 125.

There is one complication. The pole check stores a value in the epoch of the block that includes it, and a wallet does not know that epoch when it proves. So a proof commits to $m$ *versions* of its entry, one for each epoch in which it might be mined. This variant therefore changes wallets and circuits.

**The requests.** An era has $Q\le 128$ epochs, and $\mathrm{era}(e)=\lfloor e/Q\rfloor$. A note has a birth epoch $s_0$ and a key. The key determines the note's labels and, for each era $j$, an identifier $(\eta_j,\sigma_j)$ of $64+192$ bits. Wallets use $\eta_j$ to look up tiles, and $\sigma_j$ goes to the pole check.

The frontier $F(t)\le e(t+1)$ never decreases along a chain, and is 0 at negative heights. A spend in block $t$ is proved against an *anchor*, a snapshot of the chain at a height $t_a$ with $`\alpha(t)\le t_a<t`$. The oldest height allowed, $`\alpha(t)<t`$, never decreases either. The spend also has a signed expiry epoch $e_x\ge e(t)$. With $j=\mathrm{era}(e(t))$ and a delay of $\Delta\ge 0$ blocks, the spend's *target* and the window start are

```math
f^{*}=\max\big(F(t_a-\Delta),\,Q(\mathrm{era}(e_x)-1)\big),\qquad\kappa(t)=\max\big(F(\alpha(t)-\Delta),\,Q(j-1)\big).
```

The ledger refuses a spend with $`f^{*}>e(t)`$. Any other spend makes the stored request $`(\sigma_j,\max(f^{*},Qj),e(t))`$ and, if $`f^{*}<Qj`$, the probe-only request $`(\sigma_{j-1},f^{*},Qj-1)`$. This fits Section 1, because $\kappa$ is monotone, $`\kappa(t)\le e(t)<\kappa(t)+2Q`$, and $`f^{*}\ge\kappa(t)`$.

The spend's own proof is responsible for the epochs below its target.

**Assumption (ledger).** Except with probability $`\varepsilon_{\mathrm{ledger}}`$, every accepted spend has an extracted note whose key gives its values, with $s_0\le e(t)$, and no spend of that note lies in a block of an epoch in $`[s_0,f^{*})`$.

The pole check covers all the epochs from the target on.

**Theorem 7 (no double spend).** Under the assumption on the ledger, a validator accepts two spends of one note on a chain with probability at most $`\varepsilon_{\mathrm{ledger}}+\mathrm{Adv}^{cr}+q\varepsilon_0`$.

*Proof.* Outside these events, all blocks are repeat-free. Let the spends lie in blocks $t_1\le t_2$ of epochs $e_1\le e_2$, and let $j$ and $`f^{*}`$ be those of the second. If $t_1=t_2$, the two stored values are equal. Otherwise, $e_1\ge s_0$ and $`e_1\notin[s_0,f^{*})`$ give $`e_1\ge f^{*}\ge Q(j-1)`$. If $e_1\ge Qj$, the first spend stored $\sigma_j$, and $e_1$ is in the range of the second's stored request. If not, it stored $`\sigma_{j-1}`$, and $e_1$ is in the range $`[f^{*},Qj-1]`$ of the probe-only request. Each case is a repeat. ∎

Conversely, by Theorem 1(b), the window refuses an unspent note only if another key gave the same 192-bit value. (If nobody keeps the raw values, a spend that needs a value receipt must also wait until that epoch leaves its range.) For an ideal hash, a rough count puts the probability of such a match at $`q_H\xi\,2^{-192}`$, for $q_H$ classical queries against $\xi$ exposed values. This counts fixed targets only. A ledger that lets an attacker vary both keys freely faces the birthday bound of $2^{96}$, or about $2^{64}$ quantum queries, and needs longer values.

In the ledger below, a miner who knows a wallet's nullifier key can vary both keys, though the note's key only by mining blocks. So $\xi$ counts the outputs of all mined blocks (Section 6 of [the page on routed nullifiers](routed-nullifiers.md)). For $2^{24}$ full blocks, or 40 years, at the higher load, $\xi=2^{46.8}$, and the count reaches 1 at $2^{145}$ classical queries. The search bound used there is about $`8q_H^2\xi\,2^{-192}`$ here, and suggests $2^{71}$ quantum ones. The tiles can also block a note, on the 184 bits of a tile key, and for them that section's counts are lower, $2^{129.7}$ and $2^{63.3}$.

**A ledger that meets the assumption.** This passage and Lemma 8 rely on Section 2 of [the page on routed nullifiers](routed-nullifiers.md), and use its notation. Take its notes, schedule, tiles, covers, note tree, relation and certificates (proofs that a tile is correct), with its rules C2 and C6. Set $`n_{id}=256`$ and $`n_{\max}=2n_b`$, and put the anchor at height $t_a$. The symbols $e(t)$, $F$, $`f^{*}`$, $\eta_j$, $\sigma_j$, $m$ and $`n_{\max}`$ keep our meanings below. That page's number of slots in a part and its bound on the keys of a tile, at most $QLn_b$ here, are separate quantities. We make four changes.

1. *Entries.* The identifier is $p_j=\eta_j\Vert\sigma_j$. The version $`\mathrm{Ver}(mk,x,f^{*})`$ for epoch $x$ is the entry $\mathrm{Pub}(mk,x)$ without its bridge to the next era, followed by $`\sigma_{\mathrm{era}(x)-1}`$ if $`f^{*}<Q\,\mathrm{era}(x)`$. Tile keys and $\mathrm{Ext}$ read the same fields as before, so $`\mathrm{Ext}(\mathrm{Ver}(mk,x,f^{*}),x,v)=\mathrm{Key}(mk,v)`$ for every interval $v$ (a *node* there) that contains $x$.
2. *The statement.* It holds $e_x$ in place of the filing epoch and, for each input slot, $m\ge 1$ digests in place of the entry. A digest $\mathrm{dg}(x,E)$ is computed with that page's compression function, so that two pairs $(x,E)$ with one digest give a collision. In place of $E=\mathrm{Pub}(\cdot,e)$, the relation asks that each digest of a slot be $`\mathrm{dg}(x,\mathrm{Ver}(k,x,f^{*}))`$ for some epoch $x$ in the witness. Here $k$ is $mk$ in a spend slot, and the dummy key otherwise. A spend slot still proves that its pointer reaches $`z\ge f^{*}`$.
3. *Filing.* The parts of a transaction share $`(t_a,e_x,f^{*},sd)`$, and $e_x$ is among the signed data. In place of C1, every transaction has its anchor on the chain and meets the conditions above on $t_a$, $e_x$ and $`f^{*}`$, with $`f^{*}`$ computed outside the circuit. Block $t$ shows one entry $E$ per input slot, and consensus checks that $\mathrm{dg}(e(t),E)$ is among the slot's digests. The entry is filed at $e(t)$. Its requests, read from $E$ whatever the slot's mode, replace C3.
4. *Admission.* The record of a tile $(v,J)$ enters a cover in block $t$ only if $J\subseteq I_v$ and all epochs of $J$ are below $e(t+1)$. It must also be certified or directly recomputed, for the entries of all blocks of these epochs. Such epochs count as closed for tiles and certificates. This replaces C4, and a longer wait is allowed. In place of C5, any directly checked rule may fix the listed covers and a frontier $F\ge 0$ as above.

A *spend* is a slot whose extracted mode is spend, and its note is the slot's note leaf. Let $`\varepsilon_{ext}`$, $`\varepsilon_{cert}`$ and $`\mathrm{Adv}^{cr}_{\mathrm{ledger}}`$ be the extraction, certificate and collision errors of that page (its Section 1 and Lemma 6). We take them for the changed relation, and for an adversary that also runs the validator and outputs all the chains that it accepts. As there, extraction through recursive certificates and through aggregates is an assumption, and the bounds on these errors are for classical attackers.

**Lemma 8 (ledger).** For any frontier $F$, this ledger meets the assumption on every accepted chain, with $`\varepsilon_{\mathrm{ledger}}\le\varepsilon_{ext}+\mathrm{Adv}^{cr}_{\mathrm{ledger}}+\varepsilon_{cert}`$.

*Proof.* We follow Steps 1 and 2 in the proof of Theorem 1 for routed nullifiers, and all the lemmas named in this proof, its Lemma 8 included, are that page's. The ledger's rules are checked directly, so every accepted chain obeys them. Outside the three events, all proofs have valid witnesses, the records of admitted tiles are canonical, and no evaluations collide.

Fix an accepted chain. The proofs of Lemmas 4, 6, 7 and 8(a) to (d), and of the first claim of Lemma 5, do not use the form of entries, C3, C5 or the wait in C4. Of C1, they use only that the anchor lies on the chain below the block. So they hold here. By that page's Lemma 8(a), a note has one key $mk$ and one birth $s_0$. Take a spend of it in block $t$, with entry $E$. The digest $\mathrm{dg}(e(t),E)$ equals some $`\mathrm{dg}(x,\mathrm{Ver}(mk,x,f^{*}))`$, so $`E=\mathrm{Ver}(mk,e(t),f^{*})`$ and the key gives the requested values. By its Lemma 8(c), the note's height is at most $`t_a<t`$, so $s_0\le e(t)$.

Now let a real slot of the note move its pointer from $s$ to $z$. We show, by induction on the order of slots, that no spend of the note lies in a block of an epoch $x\in[s_0,z)$. If $`x<s`$, the pointer did not start at the note's birth. That page's Lemma 8(b) then gives an earlier checkpoint slot of the note whose pointer reached at least $s$, and the induction hypothesis applies.

If $x\ge s$, Lemma 7 gives a checked tile $(v,J)$ with $x\in J$. By that page's Lemma 8(d), it was admitted in some block $t'$, and $\mathrm{Key}(mk,v)$ is not in it. Since $`x<e(t'+1)`$, every block of epoch $x$ has height at most $t'$, and the tile covers all its entries. A spend in such a block has the entry $\mathrm{Ver}(mk,x,\cdot)$, filed at $x\in I_v$, and so would have put $\mathrm{Key}(mk,v)$ in the tile. Finally, a spend slot has $`z\ge f^{*}`$, which gives the last clause of the assumption. ∎

**What the versions show.** Wallets look up tiles in the clear, so a server could recognize a spend that showed a value from an earlier lookup. Version $x$ shows $`\eta_{\mathrm{era}(x)}`$, $`\sigma_{\mathrm{era}(x)}`$, the labels of the intervals that contain $x$, padding used only at $x$, and $`\sigma_{\mathrm{era}(x)-1}`$ if $`f^{*}<Q\,\mathrm{era}(x)`$. Wallets follow two rules.

- Query servers only on prefixes of labels and, for the interval $[Qj,Q(j+1))$ of era $j$, of $\eta_j$. Query an interval $[a_v,b_v)$ only on a chain whose tip is at least $b_vL+\phi$.
- When handing out a transaction at tip $t_0$, show only versions $x\in[e(t_0),e(t_0)+m-1]$, whatever expiry was signed. The statement still has $m$ digests per slot, and any that would have belonged to an epoch before $e(t_0)$ repeats the digest of version $e(t_0)$.

The next lemma tells values apart by how they are derived, and so ignores chance coincidences between them.

**Lemma 9 (versions).** Let wallets follow these rules, and let every chain extend every earlier one, less at most $\phi$ blocks.

- (a) No version that is handed out shows a value that was queried before.
- (b) Let $\beta\ge 0$, and suppose that, for all $j$, every hand-out at a tip $t_0\ge(Qj+\beta)L$ has $`f^{*}\ge Qj`$. Then two hand-outs whose tips differ by at least $(Q+\beta+m-1)L$ show no common identifier, label or padding.
- (c) If a wallet's hand-outs were all at epochs at most $\rho$, it has shown no value of an interval with $a_v\ge\rho+m$.

*Proof.* (a) The values $\sigma_j$ and the padding are never queried. After a query for $[a_v,b_v)$, every tip is at least $b_vL$. So the versions shown have $x\ge b_v$, and the interval does not contain $x$. If it is the interval of era $j$, then $\mathrm{era}(x)>j$, and the version does not show $\eta_j$.

(b) Each value shown belongs to one era $j$. It is shown by a version $x$ of era $j$, or by one of era $j+1$ with $`f^{*}<Q(j+1)`$. In both cases $e(t_0)+m-1\ge x\ge Qj$. In the first case $`t_0<Q(j+1)L`$, and in the second $`t_0<(Q(j+1)+\beta)L`$. So $t_0/L$ lies in a half-open interval of length $Q+\beta+m-1$.

(c) The versions shown have $x\le\rho+m-1$, and they show values only of intervals that start at or before $x$. ∎

Part (b) bounds how long a dropped spend can share a value with its retry. Part (c) tells a restored wallet to fetch privately the intervals that start before $\rho+m$. Part (a) needs the second rule. Suppose instead that versions start at $e_x-m+1$, that proving follows signing by one epoch, and that a tile is admitted 1,024 blocks after its last epoch. Then at $m=2$, [75% of cases](../../code/sets/pole-check/versions.py) show the label of an admitted tile, which the wallet may have queried.

Lemma 9 is less than a proof of privacy. Whether the privacy theorem for routed nullifiers (Theorem 4 there) carries over is open, as is the behavior of a wallet that is rolled back or cloned.

**What the versions cost.** We count seven hash calls in the circuit for each version: two for identifiers, four for labels and one for the digest. The versions replace an entry and its bridge, which take six. So at $m=2$ they add 8 calls to each input slot, which otherwise takes 221 at the lower load and 269 at the higher (Section 9 of [the page on routed nullifiers](routed-nullifiers.md)).

**Dependence on builders.** A validator that keeps only sketches cannot sort an epoch into a tile. So every tile needs a certificate from a third party, a *builder*, and the frontier waits for the builders. The slower they are, the more sketches a validator keeps.

[We simulate this](../../code/sets/pole-check/sizes.py) for $Q=126$, with a delay $\Delta$ of half an epoch, admission at least 1,024 blocks after an epoch ends, and a margin for reorganizations. The builders' capacity is their peak rate of proving, in hash calls per transaction on chain. A transaction's *life* is how long it stays valid.

| Builders' capacity | 14 | 25 | 40 | 85 | 190 | 925 |
|-|-|-|-|-|-|-|
| Most sketches kept, at a life of 512 blocks | 25 | 15 | 10 | 6 | 4 | 3 |
| Most sketches kept, at a life of 1 to 2 epochs | 27 | 17 | 12 | 8 | 6 | 4 |
| Most epochs at a holder, at a life of 512 blocks | 24.8 | 14.4 | 9.6 | 5.4 | 3.3 | 2.0 |
| $\beta$ of Lemma 9(b), for anchors at the tip | 23.6 | 13.2 | 8.5 | 4.3 | 2.2 | 0.9 |

Section 9 takes a capacity of 85 and the shorter life. A validator then keeps 2.0 sketches on average, and entries grow from 48 bytes to 72 in 4.3 of an era's 126 epochs. By Lemma 9(b) with $m=2$, a dropped spend can share a value with its retry for at most 131.3 epochs, against 129 with the raw window of [routed nullifiers](routed-nullifiers.md), an era and its three epochs of bridges.

The real loss appears if the builders stop. The raw window keeps working, because validators can make tiles from it. Here, older notes become unspendable within two eras. A validator's state grows to two eras' worth, 252 sketches, which at $d=3$ take 7.9 GB at the lower load and 228 GB at the higher, and a holder's dated columns grow to 90 GB and 49 TB. A spend then probes up to 252 epochs. For a full block of such spends against full epochs, [we estimate](../../code/sets/pole-check/evidence.py) that the cheapest mix of groups and receipts weighs 1.2 MB at the lower load and 70 MB at the higher, besides the weight of the extra epochs (Section 2.5). At the rates of Section 9.2, with all the columns in memory, the block's hints [take](../../code/sets/pole-check/costs.py) 1.3–1.7 and 12,000–19,000 core-seconds.

### 8.3 A counting variant for closed sets

For a set that is already complete, and has been sorted into a Merkle tree, there is a much simpler check. Enter every value at both levels, with no payload, so that a cell just counts its values. As in a Bloom filter, a value is absent if either of its cells is empty. The sender points to an empty cell, and the test confirms that there is no double pole. The few values whose cells are both occupied get a Merkle path.

In detail, a *closed set* $V_z$ has at most $B$ values, and is fixed before any batch that probes it is announced. We assume that the ledger supplies the correct root $Y_z$ of a tree over the pairs of consecutive elements of $`\{-\infty\}\cup V_z\cup\{+\infty\}`$. The validator holds $`S_{z,l}[y]=\sum W[X']`$, summed over the values of $V_z$ with $y_l=y$.

A *batch* commits to pairs $(\sigma,z)$, some of which are marked *slow*. It is *valid* if $\sigma\notin V_z$ for each slow pair, and every other pair has an empty cell at some level. Its evidence is not committed. This consists of a gap path under $Y_z$ for each slow pair, a level to probe for each other pair, and a split of these probes into tests, with one vector $c$ each. A test is that of Section 2.4 with $D=0$. It has at most $A$ probes in any one row, over all sets and levels, where $A\ge 1$ and $`AB<p`$. The validator accepts a batch if every slow pair $(\sigma,z)$ has a gap path for $\sigma$ that verifies under $Y_z$, every other pair has its probe in one of the tests, and all the tests meet the cap $A$ and pass.

**Theorem 8 (counting).**

- (a) A valid batch has no pair with $\sigma\in V_z$, and has evidence that passes for every $r$. Pairs with $\sigma\notin V_z$ form a valid batch if those with two occupied cells are marked slow.
- (b) If the validator runs $q$ tests in all, it accepts an invalid batch with probability at most $q\varepsilon_0+\mathrm{Adv}^{cr}$.
- (c) Without a collision, a batch is invalid exactly when one of its pairs has a fraud proof. For a slow pair, this is a path under $Y_z$ with $lo=\sigma$. For another pair, it is at most two paths whose values $lo$ occupy both of the pair's cells.

*Proof.* As in Lemma 5(b) with $P'=1$, the left side of a test is $\sum c_X^0/(r-X)+\sum D_X^0/(r-X)^2$. Here $`D_X^0\le AB<p`$ counts the ways to choose a probe in row $X$ and a value in its cell.

(a) A member of $V_z$ occupies both of its cells. For a valid batch, probe the empty cells. Then $D^0=0$, so $c=c^0$ passes, and the gap paths exist as in Lemma 4(b).

(b) Call a test good if $D^0=0$ and $c=c^0$. Otherwise $(c,0)\ne(c^0,D^0)$ modulo $p$, and the test passes for at most $2h'-1$ points, by the argument of Lemma 5(d). Now argue as for Theorem 2, with an ideal validator that passes exactly the good tests. In a batch that it accepts, all the chosen cells are empty, and the gap paths are true by Lemma 1.

(c) Each element of $V_z$ is the $lo$ of one leaf, and paths show true leaves. ∎

This does away with $D$, groups, receipts, placement, overflow and the offset $T$, and evidence never goes stale. A value that is ground into an occupied level-0 cell can usually just be probed at level 1. For the first set of Section 9, holders keep 16 bits per value at the lower load and 21 at the higher, against 33 and 34 with payloads. [A run](../../code/sets/pole-check/bench/src/bin/counting.rs) on a full epoch of the lower load stores 16.2 bits per value, and takes 4.4 ns, in a single pass, for a pair of a probe and a value in its column.

As a check for the window, it has three limits. It does not cover the open epoch. A sketch validator cannot build $Y_z$, so it needs a certificate or a second pass over the raw values, as well as a second sketch while the epoch is open. And slow pairs need the raw tree all the time. A full block has about 17 of them per closed epoch at the lower load and 260 at the higher, and a user can force one in $2^{12}$ or $2^{17}$ trials, respectively.

## 9. Parameters and costs

We give two parameter sets. The *first set* is for the two-epoch window, where we assume nine values per transaction. The *second set* is for the era identifiers of Section 8.2, with builders at a capacity of 85. A full block stores $n$ values, and a full epoch $N=Ln$. The scripts [sizes.py](../../code/sets/pole-check/sizes.py) and [evidence.py](../../code/sets/pole-check/evidence.py) compute the sizes, for uniform values and full blocks. In this table, a range runs from a window with one full epoch to the window at its peak.

| | First set, lower load | First set, higher load | Second set, lower load | Second set, higher load |
|-|-|-|-|-|
| Values per transaction | 9 | 9 | 2 | 2 |
| Bits per value, $`n_{\sigma}`$ | 256 | 256 | 192 | 192 |
| $n$ | 67,500 | 33,750,000 | 15,000 | 7,500,000 |
| $`n_{\max}`$ | $n$ | $n$ | $2n$ | $2n$ |
| Cells per column, $h$ | $2^{14}$ | $2^{20}$ | $2^{12}$ | $2^{20}$ |
| Columns, $v_0$ and $v_1$ | $2^{21}$, $2^{19}$ | $2^{27}$, $2^{24}$ | $2^{20}$, $2^{18}$ | $2^{25}$, $2^{22}$ |
| Tag and fingerprint bits, $b_g$ and $b_u$ | 11, 24 | 11, 22 | 11, 24 | 11, 24 |
| Occupants per column, $N/v_0$ | 132 | 1,030 | 59 | 916 |
| Density, $N/(hv_0)$ | $2^{-7.0}$ | $2^{-10.0}$ | $2^{-6.1}$ | $2^{-10.2}$ |
| Most epochs that a validator keeps | 3 | 3 | 6 | 6 |
| Sketch and $\varepsilon_0$ at $d=2$ | 126 MB, $2^{-107}$ | 7.2 GB, $2^{-101}$ | 126 MB, $2^{-109}$ | 3.6 GB, $2^{-101}$ |
| Sketch and $\varepsilon_0$ at $d=3$ | 189 MB, $2^{-168}$ | 10.9 GB, $2^{-162}$ | 189 MB, $2^{-170}$ | 5.4 GB, $2^{-162}$ |
| Sketch and $\varepsilon_0$ at $d=5$ | 315 MB, $2^{-290}$ | 18.1 GB, $2^{-284}$ | 315 MB, $2^{-292}$ | 9.1 GB, $2^{-284}$ |
| Undo records for 128 blocks | 86 MB | 43 GB | 19 MB | 9.6 GB |
| The vector $c$ of a hint | 127 kB | 8.0 MB | 33 kB | 8.0 MB |
| A block's $c$, $D$ and receipts, with one group | 136–155 kB | 8.7–10.2 MB | 38–118 kB | 8.1–8.7 MB |
| A holder's columns, at the peak | 2.5 GB | 1.3 TB | 1.4 GB | 780 GB |
| The same, dated | 3.3 GB | 1.7 TB | 1.9 GB | 1.05 TB |
| Records for a streaming join | 3.1 GB | 1.6 TB | 1.8 GB | 1.0 TB |
| Raw values of the window, at the peak | 18 GB | 9 TB | 8.0 GB | 4.0 TB |

**The field.** These notes use two [security profiles](../../conventions.md#security-bounds). P1 asks for an error of $2^{-128}$ with 256-bit digests, and P2 for $2^{-256}$ with 384-bit digests. The quadratic extension misses P1's error per test, although an attacker can try hints only online. So P1 takes $d=3$, and P2 takes $d=5$. Matching P2's longer digests also widens values and paths by half.

Since $p-1$ is divisible by 2, 3 and 5, each extension can be defined by $Z^d-\zeta$, for a $`\zeta\in\mathbb{F}_p`$ that is not a $d$-th power. An epoch's sketch takes $8d(v_0+v_1)$ bytes, while hints and holders do not depend on $d$. With $b_g+b_u=35$, the wrap condition allows $`n_{\max}\le 2^{24}`$ and no more, so the first set has a shorter fingerprint at the higher load.

The rest of this section is about the first set, with $d=3$.

### 9.1 State and bytes

At the lower load, the sketch is 94 times smaller than the raw values, or 64 times with the undo records, which can lie on disk. At the higher load, the factors are 810 and 164. An undo record takes 10 bytes. The table $W$ adds at most 25 MB, and the two roots of each block, 64 bytes, add 262 kB per epoch. No choice of values can enlarge this state, since overflow is held under a root. But the sketch is sized for full blocks, so it is larger than the raw values on a chain that runs below 1.1% of the lower load, or 0.12% of the higher.

The shape of the table shares out the costs. A validator's state grows with $v_0$, a hint with $h$, and a holder's work per probe with $N/v_0$. With $k$ full epochs probed, a row has about $knN/(h^2v_0)$ terms on average. We keep this below 0.07, since each term beyond the first of its row takes a record receipt. Gap paths and value receipts are much rarer. We count for the honest miner of Section 3, which needs a gap path only where both cells are truly taken. Empty cells that look busy cost it about two record receipts per block at the higher load, at an epoch's end.

| Expected exceptions | Lower load | Higher load |
|-|-|-|
| Share of an epoch's values placed at level 1 | 0.4% | 0.05% |
| Overflow values per epoch | 70 | 140 |
| Record receipts per block, from an epoch's start to its end | 9–36 | 520–2,070 |
| Gap paths per block, at an epoch's end | 0.14 | 0.27 |
| Value receipts per block, at an epoch's end | $6.5\cdot 10^{-5}$ | 0.016 |

| Sizes | Lower load | Higher load |
|-|-|-|
| A record receipt | 0.55 kB | 0.85 kB |
| A value receipt | 0.6 kB | 0.9 kB |
| A gap path, at most | 1.0 kB | 1.3 kB |
| A fraud proof that shows a repeat by one hit | 1.1 kB | 1.7 kB |
| The largest fraud proof | 2.9 kB | 4.3 kB |
| A group's weight, as a share of the block | 2.8% | 0.35% |
| Hint and receipts, per 960-byte transaction | 18–21 bytes | 2.3–2.7 bytes |

On a quieter chain, fewer values share the vector, but column lists get shorter. [The cheaper of the two forms](../../code/sets/pole-check/evidence.py) peaks at about 50 bytes per value, at 4% of the lower load or 0.5% of the higher. Hints and evidence can be pruned. What stays on chain is the encoded exceptions and about 130 bytes per block, for three roots, the hash $E_t$ and a count.

### 9.2 Time

The times on this page are for one core of an Intel Xeon Platinum 8488C, with all data in memory, and each is the fastest of three passes unless we say otherwise. [The saved output](../../code/sets/pole-check/bench/times.out) has them all, and [costs.py](../../code/sets/pole-check/costs.py) scales them to full blocks and a window of two full epochs.

**Validators.** On [random sketch entries](../../code/sets/pole-check/bench/validator.c), a value's four probes and its insertion take 58 ns at the lower load and 120 ns at the higher. The right side of a test takes at most 3.5 ms per group. [The rest of a block's work](../../code/sets/pole-check/bench/src/bin/block.rs) costs more. Sorting the values and the records, building $R_t$ and $J_t$ with BLAKE3, and comparing the probes with $D$ take 144 and 267 ns per value. The totals are about 200 and 390 ns per value, or 0.014 and 13 core-seconds per block. They leave out receipts and gap paths, which are few.

For comparison, [two hash tables of raw values](../../code/sets/pole-check/bench/hash_table.c) take 77 ns per value on average while the second fills to $2.3\cdot 10^8$ values, most of an epoch at the lower load. At that load, the pole check is 2.6 times slower than these tables, which need 18 GB of memory.

**Holders.** A closed epoch's columns take $b_u+\log_2(hv_0/N)+2$ bits per value, which is 33 or 34, and heights add 12. [A prototype](../../code/sets/pole-check/bench/src/bin/pole.rs) keeps a full epoch's level-0 columns for the lower load, and one column in 512 for the higher. Taking the probes one at a time and unsorted, a pair of a probe and an occupant costs 7.8 ns at the lower load and 11.1 ns at the higher. Decoding a batch of columns first, and then sweeping the rows in segments, lowers this to 5.8 and 7.0 ns, at the best of five sizes of batch and segment. So we estimate that a block's hint takes 0.10–0.14 core-seconds at the lower load. At the higher load it takes 490–770, which would keep 7 to 10 cores busy.

This estimate assumes that all the columns are in memory, and at the higher load a block reads about 290 GB of them. It also leaves out record receipts, each of which scans about $2^{20}$ heights. At the lower load that comes to as many as $4\cdot 10^7$ heights per block, against the $2\cdot 10^7$ pairs that we count. At the higher load it is $2\cdot 10^9$ heights against $7\cdot 10^{10}$ pairs.

### 9.3 Grinding

A user can aim at chosen cells of our tables by *grinding*: trying fresh randomness until a value has the wanted bits. Theorem 1 holds however the values are chosen. So barring hash collisions, grinding puts no repeat in a valid block, and it shuts out no fresh value whose evidence is available and fits in a block. But it can cost others time and units of weight (Section 2.5), for no extra fee. We count trials for an ideal hash, with [evidence.py](../../code/sets/pole-check/evidence.py) and [grinding_forks.py](../../code/sets/pole-check/grinding_forks.py).

| Trials to find a value that | Lower load | Higher load |
|-|-|-|
| Meets an occupied cell of the previous epoch | $2^{7}$ | $2^{10}$ |
| Does so in one of a few chosen rows, and needs a receipt | $2^{13}$, adding 6 units | $2^{16}$, adding 8 units |
| Overflows | $2^{20}$, adding 41 units | $2^{28}$, adding 54 units |
| Meets an occupant with its fingerprint, and needs a value receipt | $2^{30}$ | $2^{31}$ |

**Filling blocks.** Groups absorb the first kind fairly well. Even if all of a block's values are ground in this way, the cheapest mix of groups and receipts weighs 27% of the block at the lower load, and 16.5% at the higher.

The second kind gets around groups, by confining its terms to so few rows that another group is never worth its weight. At the lower load that means 340 rows, and an attacker fills a block with $2^{26}$ trials while paying the fees of 15% of it. Overflowing values fill a block with $2^{31}$ trials and 2% of the fees. At the higher load, with 14,000 rows, the two attacks take $2^{38}$ trials and 11% of the fees, or $2^{47}$ trials and 2%.

The work that these attacks cause is bounded. A holder can serve any number of record receipts in one pass over all its heights, of which there are $6\cdot 10^8$ at the lower load and $3\cdot 10^{11}$ at the higher. And the weights cap overflow, so that a block's insertions take under three times the hashes of $R_t$, and about as much of a holder's state as an ordinary full block.

**Screening.** A miner includes an aggregate whole or not at all, so aggregators must look up the cells of values before they merge them. They cannot just refuse every transaction that meets an occupied cell, since up to 14% of honest ones do at the lower load, and 1.8% at the higher. A screen would have to count such cells, and its design is open. Nor does screening stop a user who plants the occupant afterward. Finding two values with the same cell and fingerprint takes $2^{30}$ trials at the lower load and $2^{35}$ at the higher. The miner must then fetch a value receipt or drop the aggregate.

**Aiming at a victim.** An attacker who sees an unmined value can take its level-0 cell, in $2^{35}$ trials at the lower load and $2^{47}$ at the higher. That only moves the value to level 1. Matching the fingerprint as well as the cell forces a value receipt, and takes $2^{59}$ or $2^{69}$ trials, respectively. If any of several exposed values will do, these counts are divided by their number. Taking both cells of one chosen value needs about as many trials as taking its level-0 cell, and forces two receipts and an insertion. While receipts are available, the harm is only weight and delay.

The bit fields are public, so where the ledger lets values be made in advance, the trials can come before the victim. At the lower load, a stock of $2^{35}$ values covers 63% of the level-0 cells and serves many victims. The counts in this section are classical. For a fixed target, quantum search takes about the square root, which is $2^{30}$ or $2^{35}$ queries to force a value receipt.

**Crowding columns.** Values ground into a few columns make work for holders. At the higher load, two full blocks can be ground into distinct cells of 102 columns with $2^{47}$ trials. They give $2^{18.3}n$ pairs, which would take $8\cdot 10^4$ core-seconds pair by pair, at the better rate of Section 9.2. [By convolution](../../code/sets/pole-check/bench/convolution.c), at 0.36 s per column, they take 36. After $\nu$ ground blocks, Lemma 5(e) bounds the extra work for $n$ probes in $g$ groups by $\sqrt{g\nu}$ times 0.3–0.4 core-seconds at the lower load, or 1,700–2,100 at the higher. For all $4n$ probes of a block, the bound doubles. At $g=\nu=1$, an attacker reaches the bound for $n$ probes in about $2^{32}$ or $2^{41}$ trials, respectively.

### 9.4 Who keeps what

As Corollary 6 requires, what the validators forget is kept by others.

| Party | Keeps | Lower load | Higher load | Needed for |
|-|-|-|-|-|
| Sketch validator | A sketch and undo records | 275 MB | 54 GB | Its own validation |
| Miner | Dated columns and overflow trees, unless it trusts a holder | 3.3 GB | 1.7 TB | Items, record receipts and overflow paths |
| Hint server | Columns, and old hint sets with their evidence | Columns and 1.2 GB | Columns and 77 GB | Letting validators advance and catch up |
| Watcher | Dated columns | 3.3 GB | 1.7 TB | Fraud proofs and joins |
| Archive | Each block's sorted items and the top of their tree | About 18 GB | About 9 TB | Value receipts and fraud proofs of type 5 |

The height in a dated column names the block, so the archive needs no global index. Aggregators and mempool relays screen values by asking a holder, or from column lists, which take 9.8 kB per transaction at the lower load and 79 kB at the higher.

A miner's state falls only by a factor of about 5.3. After each block, the miner updates the hint for its own template, at a holder's cost for every value on which the two differ. If the columns are sharded, each shard returns a dense vector, so 100 shards send 0.8 GB per template at the higher load. If all holders vanish, nothing can be mined until the columns are rebuilt from the archive.

Only the miner is paid, and how to pay or audit the others is open. Even for a miner, a hint is work that earns nothing, as in the verifier's dilemma of [Luu, Teutsch, Kulkarni and Saxena](https://eprint.iacr.org/2015/702). If the miner skips it, a volunteer must do the same work after the block appears, while sketch validators wait.

### 9.5 Two alternatives

**Raw values on disk.** A validator can keep the raw values on disk, behind a private filter of 12 bits per value in memory. This needs no new rule and no holder, and its safety rests on no secret. At the lower load the filter takes 0.8 GB, and this is the simpler choice. At the higher load it takes 415 GB, against the sketch's 10.9 GB, though any validator must then also handle blocks of 3.6 GB.

**A proved Merkle tree.** Each epoch's values can go into an indexed Merkle tree, like our overflow tree, with a succinct proof of each block's lookups and insertions, following [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263). Validators keep two roots. They have no secret, need no fraud proofs, and can join from the headers alone.

The cost falls on whoever builds the block. Inside the proof, a value needs three passes up a tree of depth $\delta_O$: one for its gap in the previous epoch, and two to check and replace its gap in the current one. Four more hash calls make the leaves, and about one appends the block's new leaves as a subtree. That is $3\delta_O+5$ calls, which is 92 at the lower load and 119 at the higher. If the paths of a block share their common nodes, a pass costs about 12 calls, and a value 41.

We price a call in two ways. [Our prover for BLAKE3](../short-proofs/blake3-leaf-proof.md), at 128 bits of security, [takes 40 µs](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) per call on the processor of Section 9.2, in proofs of $2^{15}$ calls at code rate 1/4, without hiding. [Setty](https://eprint.iacr.org/2026/1656) measures 872,000 BLAKE3 hashes per second for BinarySpartan, 8.6% more than for Flock, the prover of [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329). That rate is for 12 cores of an M4 Max and 100 bits of security, which is below P1, and comes to 14 µs per call and core.

[The estimates](../../code/sets/pole-check/costs.py) below span both counts of calls. They leave out the merging of partial proofs, latency, and access to the tree on disk. For the proof's size we go by hash-based proofs of other statements. Ours takes 200 kB for $2^{15}$ calls. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) measure one of 161 kB and a hiding one of 716 kB, and shrink each by about a tenth.

| | Proved tree, lower load | Pole check, lower load | Proved tree, higher load | Pole check, higher load |
|-|-|-|-|-|
| A validator's roots or sketch | 64 bytes | 189 MB | 64 bytes | 10.9 GB |
| Download to join, besides headers | None | 3.1 GB, streaming | None | 1.6 TB, streaming |
| Relayed with each block | Hundreds of kB | 136–155 kB | Hundreds of kB | 8.7–10.2 MB |
| Core-seconds for the proof, with our prover, or for the hint | 110–250 | 0.10–0.14 | 55,000–160,000 | 490–770 |
| Core-seconds for the proof, at BinarySpartan's rate | 38–85 | | 19,000–55,000 | |

Taking our prover, on the same processor, as the baseline, the hint comes out 800 to 2,400 times cheaper than the proof at the lower load, and 72 to 330 times cheaper at the higher. With BinarySpartan's rate, which was measured on another machine, the factors are 280 to 830 and 25 to 110. [Our wide batch prover](../recursion/verifier-trace-batch-prover.md) takes [about 5 µs per call](../../code/recursion/verifier-trace-batch-prover/tree.out) on our processor, with a proof of 2 MB for $2^{17}$ calls, and at that rate the factors fall to 100 to 300 and 9 to 41.

These factors compare work done once per block. At the higher load each sketch validator also spends 13 core-seconds per block (Section 9.2), where a validator of the tree hashes the block's values and checks one proof. Leaving that smaller cost aside, [4,000 to 12,000](../../code/sets/pole-check/costs.py) sketch validators use up the saving at the baseline rate, or 500 to 1,500 at the wide prover's.

The pole check's advantages are this saving and the fact that it needs no proof system. Its drawbacks are more state, a slower join, a secret that can leak and, at the higher load, more bytes to relay and more work for each validator.

## 10. Related work, Lean and code

**Checking at a private point.** Blum et al. introduced online memory checking (FOCS 1991), and the closest work to ours is that of [Naor and Rothblum](https://eprint.iacr.org/2006/091) on this problem. Their Section 3.1 keeps a secret hash of each chunk of memory, and rereads the chunk on each access, which is our list hint in another form. They prove that state times queries must be $\Omega(n)$ for $n$ bits of memory, and that beating this bound needs one-way functions. Theorem 5 has the same shape. Its proof joins the amplification of [Klauck](https://arxiv.org/abs/cs/0208006) ("Rectangle size bounds and threshold covers in communication complexity", 2003) to the filter bound. [Boneh et al.](https://eprint.iacr.org/2019/188) and [Bhadauria, Block, Ghosh and Thaler](https://eprint.iacr.org/2025/1698) use related bounds from communication complexity for proof systems, and [Naor and Yogev](https://eprint.iacr.org/2015/543) study filters under attack.

The vector hint descends from Aaronson and Wigderson's protocol and its streaming form, in which a prover annotates a stream for a verifier with little memory. [Chakrabarti, Cormode, Goyal and Thaler](https://arxiv.org/abs/1304.3816) ("Annotations for sparse data streams", 2014) treat sparse streams, which bears on our two levels. For a point query on $m$ items from a universe of size $n$, they map the universe to a smaller one, and get $O(x\log n)$ bits of annotation with $O(y\log n)$ bits of memory whenever $xy\ge m$. They also prove that the product of the two must be $\Omega(m\log(n/m))$, if the prover does not foresee the query and sends at least $\log n$ bits. Theorem 5 has this form, with $\epsilon$ near $m/n$. For a witness that serves all $\rho$, it gives the constants and the dependence on the soundness error. We take up their model in [the page on sparse annotated streams](sparse-annotated-streams.md).

[Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273) delegate memory or a data stream while keeping a short certificate. For a stream, it is the value of the data's low-degree extension at a secret point, computed as the data goes by, and the scheme stays sound when the server sees every verdict. There the verifier's encrypted queries also depend on the point, whereas in our test only the verdict does. Offline memory checking, as used by [Setty, Angel, Gupta and Lee](https://eprint.iacr.org/2018/907), detects errors at a full scan, whereas a validator must decide at every block. Sums of fractions like ours also appear in [Haböck's](https://eprint.iacr.org/2022/1530) lookup arguments.

**Validators with little state.** Zerocash, Sapling and Orchard keep their nullifier sets in full. [Dryja](https://eprint.iacr.org/2019/611) and [Boneh, Bünz and Fisch](https://eprint.iacr.org/2018/1188) replace a validator's set by an accumulator, with helpers who supply the witnesses, and [Ozdemir, Wahby, Whitehat and Boneh](https://eprint.iacr.org/2019/1494) prove batches of updates to one. [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) record spends in a Bloom filter with a sliding window. [Yu et al.](https://eprint.iacr.org/2019/1139) help light clients check that the data behind fraud proofs is available.

**Lean.** [The Lean file](../../lean/sets/pole-check/) checks the algebra and counting at the core of Theorems 2 and 8. The algebra holds over any field, for distinct rows and for points that avoid them.

- Among $q$ adaptive tests of vector hints, a hint that is not canonical passes at no more than $q(2h'-1)$ points (`false_pass_count`, for Theorem 2). This joins Lemma 5(d) (`pf_unique`) with the identity of Lemma 5(b) and (c) (`lhs_pf`). Lemma 5(d) for list hints is `list_hint_unique`.
- Under the wrap condition, a sum of at most $`2n_{\max}`$ payloads, read modulo $p$, shows whether it has no term, exactly one, or several (`decode_mod`, for Lemma 2). The condition holds at the parameters of Section 9 (`wrap_params`).
- The test of Theorem 8 passes with the canonical $c$ when the probed cells are empty, and, for $`AB<p`$, $q$ adaptive tests allow a false pass at no more than $q(2h'-1)$ points (`cp_complete` and `cp_adaptive`).

Everything about blocks and trees is proved only on this page.

**Code.** [The programs](../../code/sets/pole-check/) exercise the pieces one at a time. [A model checker](../../code/sets/pole-check/block_rules.py) enumerates small blocks over tiny tables, with ideal hashes, trees and tests. On a sample of configurations it confirms Theorem 1, Lemmas 3(b) and 4(c), and that a block that meets the direct rules is invalid exactly when it has a fraud proof of type 1 to 4. It also tries dropping ten clauses of the rules in turn, and each omission admits a repeat or breaks one of those lemmas. In [a simulation of a withheld hint](../../code/sets/pole-check/columns_forks.py), a miner with 5% or 20% of the work often misleads a validator that follows its best accepted chain, and never one that follows the fork rule.

[The largest simulation](../../code/sets/pole-check/bench/src/bin/pole.rs) runs 10,000 blocks and $1.5\cdot 10^8$ values through the sketch, with the second set's tables for the lower load and $d=2$. It [refuses](../../code/sets/pole-check/bench/times.out) all 625 double spends that it tries, and both forged vectors $D$ that it tries with each. Its rules are simpler than those of Section 2: hints are part of the block, placement is forced, overflow is an explicit set, and a value that would add a second term to a row waits for the next block. It has no receipts, list hints, probe-only items or second group. The overflow tree, the weights and the versions of Section 8.2 are designs on paper, whose costs we count.
