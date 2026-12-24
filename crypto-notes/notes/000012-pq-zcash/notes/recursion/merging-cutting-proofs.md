# Merging and cutting proofs at any depth with no random oracle in any circuit

In [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, [anyone can merge proofs of payments and take them apart again](../../goals.md#r26). It does this by recursion, in which one proof verifies others. Hash-based proofs can recurse too, but a circuit then computes the very hash that the security proof treats as a random oracle, so [extraction is usually assumed](../../07-recursion.md). Can such proofs be merged again and again without leaving the random-oracle model?

They can, if the verifier does a little work for each merge. Every merge leaves six digests in a public log, and the verifier derives all Fiat–Shamir challenges from that log. The circuits need only a collision-resistant hash. The log also lets anyone *cut* a part out of a merge, leaving a digest in its place, with no new proof.

The difficulty is extraction, for which we now rewind the attacker. Our main result is an extractor for all uncut parts whose rewinding nests only two deep, however tall the tree of merges is (Theorem 1). We also give a six-round merge proof that meets its hypotheses and can check proofs of its own kind (Theorems 2 and 3). The price is a log and a verifier linear in the number of merges, 62-byte digests, a visible tree and a very slow extractor.

For up to 4,096 payments and 64 levels, our bound gives 114 bits: it reaches 1/2 at $2^{114}$ work, and $2^{-20}$ at $2^{98}$. These figures are for ideal oracles, and assume that a collision of digests has the birthday cost. They use the proofs of [a complete instance](merging-cutting-proofs-instance.md), with an assumption on the constraints of its spend proof (Assumption P in Section 6). Theorem 1 is proved in Lean, and so is the case of one type of merge proof on Keccak over a small leaf, down to its figure of 116 bits under the same assumptions on oracles and collisions (Section 7). The attackers here are classical. [A bound for quantum attackers](../quantum-proofs/logged-pcd-quantum-bound.md) extracts one payment, with a different merge proof.

## 1. Introduction

### Leaving the challenges to the verifier

A hash-based proof uses hashing for two jobs. It commits to long strings with Merkle trees, and it derives the verifier's challenges from a random oracle. The second job is the obstacle to recursion. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for general computations that query the oracle. So we give the two jobs to two different hashes, and keep the oracle out of every circuit.

Split each proof in two. Its *stub* is short: it holds a digest of the prover's messages for each round, from which the oracle gives the challenges. Its *body* is long: it holds the messages themselves and the Merkle openings. Once the challenges are known, checking a body takes no oracle.

Now take proofs 1 and 2, made by two wallets. Anyone can make a merge proof 3, with one *slot* for each. The witness of a slot is the child's body, and the claim is that this body passes its check under the child's challenges. The merger hands on the three stubs and body 3, and discards the other two bodies.

The verifier works upward. From stubs 1 and 2 it derives their challenges, and for each slot a *name*, a hash that identifies the child. The names go into the challenges of proof 3. It then computes a *native value* for each slot. This is a random fingerprint of the child's stub and challenges, taken at the challenges of proof 3. It is a single field element, computed outside the circuit, and it is the only way in which the child enters the parent's check. With the two native values, it checks body 3.

Suppose that a rival block takes payment 2. Anyone can delete stub 2 and write down its slot's name and native value instead. Nothing that proof 3 sees has changed, so it still verifies, and the next merge can take it as a child. The cut slot now proves nothing, since an attacker could write any native value there. So a merge proof must be sound slot by slot: a made-up value in one slot must not help in another.

### Reading a witness without opening it

When a Merkle tree is built from the random oracle, a *straight-line* extractor reads the committed string off the attacker's queries, with no rewinding. Our trees use a fixed hash, so the usual method is to rerun the attacker on fresh challenges until it has opened enough columns. But a child's openings lie inside its parent's witness. Each rerun of the child needs a whole extraction of the parent, and each rerun of the parent needs one of the grandparent. The costs multiply at every level.

We break this chain with one more field element per slot in the stub. Lay out the slot's witness as a matrix $\Omega$ over a field $K$, which we call its *word*. After the prover has committed, the oracle picks a row vector $a$ and a column vector $a'$. The prover shows $\omega=a\Omega a'$, and the merge proof proves this too. Each rerun now puts a new linear equation on $\Omega$ in the log, however deep the slot lies, and nothing has to be opened.

The attacker may lie about $\omega$, and checking a rerun's answer would mean opening the proofs above it. So the extractor uses its first run, the *main run*, as a reference. Hold $a'$ fixed and move $a$ along a line through the main run's vector. If the main run told the truth, all true answers lie on a straight line through its answer, and the slope is a linear combination of the entries of $\Omega$. The extractor takes a slope on which two reruns agree.

A rerun cannot tell where on the line the main run sits, so two lies almost never line up with a true main answer. Lies can only crowd out the true answers. With many reruns that takes far more lies than truths, and then the main run was itself far more likely to lie. Call it a *miss* when the main run tells the truth and yet the word is not read. Up to a tiny error, misses are at most a share $\alpha$ of lies, for a number of reruns that grows as $1/\alpha$ (Lemma 4).

Why should lies be rare? If the extractor holds a proof's body, a lie in that proof is *caught*: it takes an unlucky challenge or a collision. Any other lie hides below a parent that lied or was missed. So lies cause misses and misses hide lies, but we can make this circle shrink. Suppose that at most $\Delta$ slots sit at or below any one. Then, on average and apart from the tiny error,

```math
\text{lies}\le\Delta\cdot(\text{caught}+\text{misses}),\qquad\text{misses}\le\alpha\cdot\text{lies}.
```

With $\alpha=1/(2\Delta)$, misses are no more frequent than caught lies. To enforce such a bound, each merge declares the size of each slot, and the verifier checks that the sizes add up. The extractor's time is then linear in the cap on sizes, where nested rewinding is exponential in the depth.

### The theorem in its simplest case

The wallet proofs are the *leaves* of the tree, and the merge proofs are its *nodes*. Section 2 states a hypothesis on each. Roughly, (L) says that a leaf's witness can be decoded from $v$ opened columns, even if $e$ of them are wrong, and (N) says that a node is sound slot by slot, with its evaluation $\omega$. The hash has *work factor* $W$ if the collision finders that we build succeed with probability at most their expected time over $W$. To *explain* a run is to give a valid witness for each uncut slot and each remaining leaf, apart from leaves that a simulator made for honest wallets.

**Main theorem (Theorem 1, simplest case).** Let the leaves satisfy (L), and let the nodes satisfy (N) with words in $K^{k_1\times k_2}$, where $|K|\ge 2k_1k_2$. Let declared sizes add up along uncut slots and be at most $\bar{N}\ge 6$. Let every run of the experiment (Definition 4), with one decoding, take time at most $T$ and make at most $Q\ge 1$ queries. Let digests be full outputs of the fixed hash $h$, whose collisions have work factor $W$. Then an extractor of expected time $`12\bar{c}\bar{N}(k_1+1)(k_2+1)(F+2)\ell\,QT`$ explains all uncut slots and unsimulated leaves (Definition 5), except with probability

```math
\kappa+\frac{1.5\,QT}{2^{\mu}}+\bar{c}Q\Big(3\varepsilon+\frac{324\bar{N}^2}{|K|}\Big)+12\,\bar{c}\bar{w}\big(\ell+\bar{N}(k_1+1)(k_2+1)(F+3)(r+t+3)\big)\frac{QT}{W}.
```

The first term is the error of the *final proof*, a straight-line proof that ends the merging. The second pays for collisions among the $\mu$-bit strings that chain oracle queries together. The third pays for unlucky challenges, with $\varepsilon$ bounding the error of each round, and for lies that agree by accident. The last pays for collisions of $h$.

The other letters are constants of the proofs. A node has at most $\bar{c}$ slots, and the children in one slot have at most $F$ slots together, a leaf counting as one. A proof has at most $r$ rounds, and opens at most $t$ of at most $\ell$ columns. The number $\bar{w}\ge 3$ bounds $1+v/(e+1)$. Depth enters only through $\bar{N}$.

### What it costs

Rewinding leaves $QT/W$ in the last term, where a single run would leave $T/W$. With $Q=T$ and birthday collisions, our bound needs digests of about $4\log_2T$ bits, twice the usual length.

Theorem 1 is sharper than its simplest case. It uses declared heights as well as sizes, and it gives credit for *grinding*, a small proof of work on each challenge. With one type of merge proof, also used for the leaves, and no final proof (setting 1 of Section 6), it gives 116 bits, where the display above [gives 91](../../code/recursion/merging-cutting-proofs/simple_form.py).

Here is how the figure for payments arises, with 8,190 slots (4,096 payments) and 64 levels. A merge has two slots, reading one takes $2^{27.1}$ reruns, and the bound charges for that read 19.5 times (Appendix A). Grinding 18 bits makes only one query in $2^{18}$ usable. So the main collision term is $2\cdot 2^{27.1}\cdot 19.5\cdot 2^{-18}=2^{14.4}$ times $QT/W'$. Here $W'=2^{247.5}$ is the work factor that we assume for a 62-byte digest: the birthday cost $2^{248}$, less half a bit for passing to expected time. At $Q=T=2^{115.9}$ the term is 0.41, out of a total error of 0.475.

The payments' own relations use the same 62-byte hash, so a reduction must also search the extracted witnesses for its collisions. With that search and the final proof (setting 4 of Section 6), [we compute](../../code/recursion/merging-cutting-proofs/bit_table.py) 114.0 bits, or 98 if the error is to be $2^{-20}$. The count $Q$ includes the queries of honest parties. With no declared sizes and no cap, a variant of the bound gives only 45 bits. [A better extractor](uncapped-merge-ladder.md) needs no sizes and only a generous cap (Section 5).

The table gives the practical costs. They are [measured](../../code/recursion/oracle-free-merging/tests/bench.out) on the prototype of Section 6, for 910 payments merged in pairs. Mixed merges, and those above them, commit to 16–23% more data.

| Item | Cost |
| --- | --- |
| A wallet's three proofs | 231 ms, and an upload of 149 kB, of which 148 are bodies |
| Verifying | 0.77 ms per payment, plus 1.3 ms for the top's body or 4 ms for a final proof |
| Merging two proofs | 52 ms, after verifying both, which takes 0.7 s at 910 payments |
| What a merger hands on | a body of 176–181 kB (191 for a mixed merge) and all on-chain bytes, 1.7 MB in all at 910 payments |
| Cutting a slot | 51 bytes and no proof |
| Final proof | 28 kB in 67 ms, or 24 kB in 113 ms with one more merge |
| On-chain bytes per payment (910 per block, no memo) | 1,720, including 744 of leaf stubs and 421 for one merge |

For Tachyon [we estimate](../../code/shared/tachyon-sizes) 775 bytes on chain for a payment of the same shape, and its proof of a merged block takes 17.7 kB. Tachyon also hides its tree, rerandomizes the merges that it hands on and accepts notes (coins) of any age. Our merges do not hide their witnesses, and the prototype's notes [expire within days](#the-prototypes-ledger).

Our route lies between two others. [The cell design](../systems/cell-design.md) computes its challenge hash in circuits, and so leaves the random-oracle model, but it checks a block of 1,024 cells in about 24 ms ([the end-to-end analysis](../systems/end-to-end-theorem.md#cost)), against our 0.7 s for 910 payments. At the other extreme, the verifier can check every merge in full. On a fully validated chain, extraction is then straight-line at any depth, with ordinary digests, no caps and a quantum bound (Theorem 1 of [ledger-registered claims](ledger-registered-claims.md)), but each merge leaves its Merkle paths on chain in place of our 421 bytes. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that straight-line extractors compose with essentially no loss when circuits may call the oracle, and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) use such an extractor for hash-based accumulation at unbounded depth.

## 2. Logged proof-carrying data

Proof-carrying data, due to [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html), is recursion on a graph: each proof vouches for its own step and for the proofs that it consumed. We define a version with a log, in which the verifier reads the whole log and a proof vouches only for its uncut parts. The case of one level is [the ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md). Appendix B lists the notation.

### Hashes and finders

There are two independent random oracles, $G$ for the proofs in the log and $G'$ for the final proof. No relation calls either. The hash $h$ is a fixed function with $\sigma$ output bits. Tuples are encoded injectively, with a tag for each use.

Let $\mathsf{C}$ be the problem of finding a collision of $h$, and $\mathsf{C}'$ the same for $h$ truncated to $\sigma'\le\sigma$ bits. Some program simply prints a collision, so we follow [Rogaway](https://eprint.iacr.org/2006/281) and build explicit programs, *finders*, from the attacker. The problem $\mathsf{C}$ has *work factor* $W$ for a finder if the finder's success probability is at most its expected time divided by $W$. The work factor of $\mathsf{C}'$ is $W'$. A bound on strict time gives a work factor, by Lemma 4(ii) of [the ledger theorem](../systems/ledger-theorem-no-oracle.md): if $j$ steps of repeating the finder, restarted once at a uniform step, succeed with probability at most $1/2$, then $j/\sqrt{2}$ is one.

### Proofs and logs

Every leaf and node is compiled from an interactive oracle proof (IOP) in which the prover commits to one long string and sends its other messages whole. A *port* is a value that a proof shares with its parent, off chain, and that the parent may constrain.

**Definition 1 (types).** There are finitely many *leaf* and *node* types, and id names the type and all its parameters. A type fixes a public-coin IOP of $r\ge 2$ rounds.

- The prover first sends ports $y$ and an oracle $f\in\Sigma^{\ell}$, a string of $\ell$ *columns*. It then sends messages $m_2,\ldots,m_r$. Each round's message also has a short *clear part* $`\mathsf{cl}_i`$.
- Challenge $\rho_i$ is uniform in a finite set. The last one names a nonempty set $\mathrm{pos}(\rho_r)$ of at most $t$ positions, the only ones at which the verifier reads $f$.
- A leaf has a statement $x$, which is its *header* $\mathsf{hd}$, and one formal slot.
- A node has slots $c=1,\ldots,\bar{c}$. Its header holds declared integers and, for each slot, a $\mu$-bit name $`\mathsf{nm}_c`$ and a list of types that id allows, perhaps empty.

A slot takes a list of children, since one payment may have several proofs. Its *content* $R_c$ is a list of records (Definition 2), which is *admitted* if it has the types that the header lists. The verifier reads $R_c$ only through a short native value $`\mathsf{nv}_c`$. That value is *correct* if $`\mathsf{nv}_c=\mathrm{Nat}_c(\mathsf{hd},R_c,\rho_1,\ldots,\rho_r)`$, for a function $`\mathrm{Nat}_c`$ that the type fixes.

The compiler is Fiat–Shamir, except that the random oracle sees only digests of the messages. Each answer also carries a *link*, which the next query must quote. That forces the queries into order.

**Definition 2 (compiled proof).** Let $\mathsf{rt}$ be the root, or an upper layer, of a Merkle tree of fixed shape under $h$, over the columns and any salts. Put $\tau_1=(y,\mathsf{rt})$ and $`\tau_i=(\tau_{i-1},m_i)`$. The *digest* $d_i$ is $h(\tau_i)$ truncated to $\sigma'$ bits, or the image of $\tau_i$ under any map whose collisions solve $\mathsf{C}'$. The queries and their answers are

```math
q_1=(\mathrm{id},1,\mathsf{hd},d_1,\mathsf{cl}_1),\qquad q_i=(\mathrm{id},i,\mathsf{lk}_{i-1},d_i,\mathsf{cl}_i),\qquad G(q_i)=(g_i,\mathsf{lk}_i,\rho_i),
```

where $g_i$ holds $b_i$ grinding bits and the link $`\mathsf{lk}_i`$ has $\mu$ bits. The prover changes a nonce, in $`\mathsf{cl}_i`$ or $\tau_i$, until $g_i=0$.

- The *stub* is $`(d_i,\mathsf{cl}_i)_{i\le r}`$. The *body* is $\tau_r$ and the opened columns with their paths.
- The *record* is $`(\mathrm{id},\mathsf{hd},\text{stub},\rho_1,\ldots,\rho_r,\mathsf{lk}_r,(\mathsf{nv}_c)_c)`$. The *name* of a list of records is $G$ of their last links and native values.
- Check(record, body) tests the digests and the paths, and runs the IOP's verifier with the record's native values. It calls no random oracle.

**Definition 3 (objects).** A *log* is a list of trees, whose roots are its *tops*. Each vertex is an *occurrence* of a proof. It holds id, the stub and the header without its names, and it marks each slot of a node *live* or *dead*. A live slot has a list of children, and a dead one holds only $`(\mathsf{nm}_c,\mathsf{nv}_c)`$. An *object* is a log, public values, and either the bodies of the tops or a final proof.

The verifier V rebuilds all records from the leaves up. At a live slot it refuses a list that is not admitted, and computes the name and the correct native value. For each occurrence it asks $q_1,\ldots,q_r$ and tests $g_i=0$. It also tests *native rules*, conditions on the log that it checks outside any circuit, such as caps and the types of the tops. A header is *allowed* if it meets the rules that read only id and the header. Last, it tests Check on the tops, and a predicate $`\varphi_{\top}`$ of the public values and of their records and bodies, or it verifies the final proof instead.

A final proof is any argument over $G'$ for these last tests that has a deterministic algorithm Unseal, which returns the bodies from the list of oracle queries without rewinding. Part 9 of [the instance page](merging-cutting-proofs-instance.md) specifies one, compiled as by [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), and bounds its error.

There are four operations, and only the first holds a secret.

- Leaf proves knowledge of a witness for $(x,y)$.
- Merge puts the tops of objects with bodies into slots. It proves that those bodies pass Check and a predicate $\varphi_c$, and then drops them. The predicate reads ports and *local data*, which the merger supplies.
- Seal replaces the bodies of the tops by a final proof.
- Cut deletes everything below a slot. It changes no record and no body, so it needs no proof, and it works even after Seal if the native rules still hold.

If the IOPs are complete, Merge succeeds on accepted objects of admitted types that meet $\varphi_c$ and leave room below the caps, provided that some nonce passes the grinding.

### What we ask of leaves and nodes

Both hypotheses are round by round: a prover can cheat only if some challenge falls in a small set that was fixed before it was drawn. A *prefix* $`\mathsf{pre}_i`$ for slot $c$ holds $\mathsf{hd}$, $y$, $f$, the content $R_c$ if there is one, the messages and clear parts up to round $i$, and $`\rho_1,\ldots,\rho_{i-1}`$. A *bad set* depends on $`\mathsf{pre}_i`$ alone, and holds at most a fraction $\varepsilon_i$ of the challenges $\rho_i$. Neither the bad sets nor the map $\Omega_c$ below need be efficient.

**(L) Leaves decode from columns, with errors.** Call a pair $(p,f(p))$ *clean* for $`\mathsf{pre}_r`$ if $p\in\mathrm{pos}(\rho)$ for some accepted last challenge $\rho$. There are $v>e\ge 0$ such that $\mathrm{pos}(\rho_r)$ lies inside any fixed set of fewer than $v$ positions with probability at most $\varepsilon_r$. There are also bad sets for $`i<r`$ and an algorithm Dec, which reads $`\mathsf{pre}_r`$ without $f$, with this property. If no $\rho_i$ is bad and the accepted $\rho_r$ have density above $\varepsilon_r$, then Dec returns a witness for $(x,y)$ from any $v$ pairs at distinct positions, all but $e$ of them clean.

**(N) Nodes are sound slot by slot.** Let $K$ be a finite field of characteristic 2. In some round $`i^{\circ}<r`$, the challenge holds a uniform *point* $(a,a')\in K^{k_1}\times K^{k_2}$, a row and a column vector, independent of the rest of it. The next clear part $`\mathsf{cl}_{i^{\circ}+1}`$ holds an *evaluation* $\omega_c\in K$ for each slot.

A *word* $\Omega\in K^{k_1\times k_2}$ is parsed into local data and one *slice*, a would-be body, for each record of $R_c$. It is *valid* for $(\mathsf{hd},c,R_c,y)$ if each slice passes Check with its record and if $\varphi_c$, which may read all of these, holds.

For each $c$ there are a map $`\Omega_c(\mathsf{pre}_{i^{\circ}})`$ and bad sets for all rounds, with this property for admitted $R_c$. If the verifier accepts with the correct $`\mathsf{nv}_c`$ and *any* native values in the other slots, and no $\rho_i$ is bad, then $\Omega_c$ is valid and $\omega_c=a\Omega_ca'$.

### Weights

The count in Section 1 charged every slot for the largest subtree. Weights charge each slot only for what it can hide. They exist only in the analysis, which reads them from the header alone.

Each slot of a node gets rational numbers $\alpha_c>0$ and $\Psi_c\ge 0$, and the *weight* $w_c=(1+\alpha_c)(1+\Psi_c)$. A leaf has $w=1$. Here $\alpha_c$ is the share of misses that we allow at the slot, and $\Psi_c$ weighs what lies below it. The native rules must imply $w_c\le\bar{w}$ and the following condition.

**(Wt)** On a live slot, $\Psi_c\ge\sum(w'-1)$, where the sum is over the weights $w'$ of all slots, live or dead, of the records in $R_c$.

The simplest way to meet it is for headers to declare *sizes*, integers $`0\le\mathsf{sz}_c\le\bar{N}`$. On a live slot V requires $`\mathsf{sz}_c\ge\sum(1+\mathsf{sz}')`$, over all slots of the node records in $R_c$. Thus a slot over a payment can have size 0, and a slot over a merge of two payments size 2. Cuts cannot change sizes or types, because $q_1$ holds the header. Since $(1+\alpha)^j-1$ is superadditive in $j$, (Wt) holds with a single $\alpha$ and $`w_c=(1+\alpha)^{\mathsf{sz}_c+1}`$.

These weights grow exponentially with size, so we take $\alpha$ of order $1/\bar{N}$. Shallow trees allow a larger share, and so fewer reruns. Let headers also declare a *height* $0\le\mathsf{ht}\le\bar{h}$ that falls along live slots. For any $\alpha_0>0$ and $\delta\ge 0$, put $`\Psi_c=\alpha_0\mathsf{sz}_c(1+\delta)^{\mathsf{ht}}`$ and $w_c=1+\alpha_0+(1+\delta)\Psi_c$. Then (Wt) holds, because each slot of a child has $w'-1\le\alpha_0(1+\mathsf{sz}')(1+\delta)^{\mathsf{ht}}$.

### The experiment

We rewind the whole experiment, honest parties included, so we treat it as one program. It may simulate leaves by programming the oracle, as a larger security proof would do for honest wallets.

**Definition 4 (experiment).** M is a probabilistic program without input. It runs the attacker, the honest parties, a simulator, V and Unseal, stores $G$ and $G'$, and tests the bodies of the tops. It ends with a list of accepted objects, which puts all occurrences in an order.

The oracle $G$ gets at most $Q$ distinct queries. For each new one, M first decides whether to *sample* the answer, drawing $g$ and then the rest uniformly, or to *program* an answer of the same form. It programs only queries of leaf types, with links that are uniform given the past and the rest of the answer, and it programs $q_i$ only if it programmed $`\mathsf{lk}_{i-1}`$. For each programmed $q_1$ that V accepts, M holds a record with that query and a body that together pass Check. An occurrence is *fresh* if its $q_1$ was sampled.

A *clash* is a new link or name that equals an earlier one, or equals a field parsed as a link or name in this or an earlier query. Queries to $G'$ count too, since final proofs hold names. M stops at the first clash. A run is *good* if it has no clash and the bodies of all tops, whether shown or returned by Unseal, pass their tests. Let $\kappa$ be the probability that a run has no clash and is not good.

**Definition 5 (explanation).** An *item* is a pair $u=(q_1,c)$, one slot of one proof. It is *needed* if the run is good and $c$ is live in some fresh occurrence with first query $q_1$. The slot of a leaf is always live. An *explanation* of a good run gives ports $y(q_1)$ to the first query of every occurrence. To every needed item it gives a valid word for $(\mathsf{hd},c,R_c,y(q_1))$ or, at a leaf, a witness for $(x,y(q_1))$. Every slice, body of a top and simulated body must show the ports of its first query.

A proof may have many parents and be shown with many different cuts, so the proofs form a directed acyclic graph. An explanation satisfies the predicates of all live slots, in all objects, with one assignment of ports, and a simulated leaf keeps its statement and ports. So ports can pass a constraint down the live slots, such as "every leaf used a ledger state no later than this one". A dead slot backs nothing.

Only $q_1$ decides freshness. An attacker may follow a programmed $q_1$ with digests of its own in later rounds, and that occurrence gets no witness, like the simulated leaf itself. Our bounds are for M, so a proof that passes from real leaves to simulated ones must add the error of that step.

**Machine model.** The bound $T$ covers any run of M, plus either one decoding with its calls of Check or one call of Dec. It includes the bookkeeping: lookups, stored randomness, a clock, storing one result, and computing $w_c,l_j,\nu_j$ (Section 3) for any one slot of an allowed header that the run asks. So a decoding costs nothing beyond the last replay that feeds it, and we count time in replays. Both $Q$ and the number of fields parsed are at most $T$. Random choices may have any finite range. A program can be *replayed*, on randomness that begins with a stored string, at the cost of its running time, as on a RAM that takes fresh memory. A long answer of $G$ is an array filled on demand, and shared by all replays that start after it was drawn. In the analysis it counts as drawn whole. Memory is not counted.

## 3. Extraction at any depth

Our bound charges each oracle query for everything that can go wrong because of it. The charge uses a few constants.

- The number $`N^{*}\le\min(T,\bar{c}Q)`$ bounds the needed items of every run.
- Put $\hat{w}=1+v/(e+1)$ for a leaf and $\hat{w}=w$ for a slot of a node. The rational number $\bar{w}$ bounds $\hat{w}$ as well as $w$.
- Three constants describe the list of types in a node's slot: $F_c$ counts their slots, $v_c$ sums $v$ over the leaves among them, and $\Xi_c\ge 0$ is their largest $(r+1)/W'+(t+2)(\hat{w}/w)/W$.
- For each header and slot, fix parameters $l_j,\nu_j$ that meet Lemma 4 for the share $\alpha_c$. That lemma gives the number $n_c$ of reruns that read the word, and a small error $\zeta_c$. With our choices these are roughly $6k_1k_2/\alpha_c$ and $40/(\alpha_c^2|K|)$.

Write $`[\cdot]\in\{0,1\}`$ for the truth of a condition; a leaf has no round $i^{\circ}$. The *charge* $\Lambda$ of a query of round $i$ is the sum, over the slots of its proof, of

```math
w_c\Big(\varepsilon_i+\frac{T}{W'}\Big)+[i=1]\frac{\hat{w}_c\ell T}{W}+[i=i^{\circ}]\Big((1+\Psi_c)\zeta_c+n_cT\Big(\frac{1}{W'}+(F_c+\Psi_c)\Xi_c\Big)\Big).
```

Every round pays for a bad challenge, and for a rerun that compares the messages behind its digest. Round 1 also pays for $\ell$ reruns that compare columns (Lemma 5). Round $i^{\circ}$ pays for a wrong read (Lemma 4), and for the reads that compare ports and open the slot's children.

**Theorem 1 (extraction at any depth).** Assume (L), (N) and (Wt). Assume the work factors for the two finders of Lemma 5, and for the extractor of words, which serves as a third finder. There is an extractor that runs M once and outputs that run. By replaying M it also outputs an explanation of the run, except with probability

```math
\kappa+\frac{1.5\,QT}{2^{\mu}}+\frac{T}{W'}+N^{*}\bar{w}T\Big(\frac{1}{W'}+\frac{1}{W}\Big)+Q\max 2^{-b_i}\Lambda,
```

where the maximum is over types, rounds and allowed headers. The words and ports take expected time $T+T_N$, and the leaves' witnesses take $T_L$ more, where

```math
T_N\le QT\max 2^{-b_{i^{\circ}}}\sum_cn_c,\qquad T_L\le QT\max\Big(2^{-b_{i^{\circ}}}\sum_cn_cv_c,\ 2^{-b_r}v\Big).
```

In the collision terms, the shape of the tree enters mainly through $n_c(F_c+\Psi_c)$. With $F=\max F_c$, that is a loss of $(F+\Psi_c)/\alpha_c$. With sizes alone and $\alpha=1/\bar{N}$, the loss is below $(F+2)\bar{N}$. The simplest case of Section 1 makes this choice, with $l_j=2k_j$ and $\nu_j=6\bar{N}$ in Lemma 4. Its time uses $v\le\ell$, which holds unless $\varepsilon_r=1$.

With heights, $\alpha_c=(\alpha_0+\delta\Psi_c)/(1+\Psi_c)$. Taking $\delta=1/\bar{h}$, and balancing $F/\alpha_0$ against $3\alpha_0\bar{N}\bar{h}$, gives a loss of about $F\bar{h}+(3F\bar{N}\bar{h})^{1/2}$. So under a fixed cap on height, this loss grows only as the square root of $\bar{N}$. A smaller $\alpha_c$ also raises $\zeta_c$, as $1/\alpha_c^2$, and over our 128-bit field that is what limits large trees.

### Order, forks and exchange

To rerun a proof from one of its challenges, we need everything that the challenge should depend on to be fixed already. Links and names ensure this.

**Lemma 1 (order).** A clash has probability at most $`1.5\,QT2^{-\mu}`$. Without one, each link or name that V computes has one preimage, which was answered before any query that holds it as a link or name. So $q_1$ fixes the content of each live slot, the records in that content are complete before $q_1$ is asked, and the queries of a fresh occurrence were all sampled, in order.

*Proof.* The $j$-th link or name is uniform given the past, and it can meet fewer than $j$ earlier ones and at most $T$ fields. Summing over $j\le Q\le T$ gives the probability. The second claim restates the absence of a clash. For the rest, a name leads back to last links, and $`\mathsf{lk}_i`$ leads back to $q_i$, which holds $`\mathsf{lk}_{i-1}`$. If $q_i$ was programmed, so was $`q_{i-1}`$. ∎

For a needed item $u=(q_1,c)$, let $\mathrm{rec}(u)$ be the record of the first occurrence that makes it needed. The *parent* of $u$ is $\top$ if that occurrence is a top, and otherwise the item $u'$ in whose live slot it stands. By Lemma 1, $u'$ is needed too, $\mathrm{rec}(u)$ lies in its one possible content, and its first query is later. So every chain of parents ends at $\top$.

Picture the runs of M as the paths of a finite probability tree. We rewind to the moment when a query has passed the grinding but has not yet received its challenge.

- A *fork point* of round $i$ is a vertex $s$ at which $g=0$ has just been drawn for a new sampled query $q_i$. The query's links must lead back, through fork points of rounds $i-1,\ldots,1$ of its type, to a $q_1$ with an allowed header. We write $\Pr[s]$ for the probability that a run goes through $s$.
- A *draw* from $s$ is a random run through $s$. A replay makes one in time $T$.
- A *site* is a pair $(s,c)$. A run *occupies* it if $u=(q_1,c)$ is needed and $\mathrm{rec}(u)$ has its $i$-th query at $s$.

A needed item occupies one site $(s_i,c)$ in each round. We will bound errors and costs site by site, and then add them up. For a function $z\ge 0$ of $(\mathrm{id},\mathsf{hd},c)$, let $N_i[z]=\sum\Pr[s]z$, summed over the sites of round $i$.

**Lemma 2 (budget).** For one such function $z^{(i)}$ in each round, $\sum_iN_i[z^{(i)}]\le Q\max 2^{-b_i}\sum_cz^{(i)}$, with the maximum as in Theorem 1.

*Proof.* A sampled query becomes a fork point with probability at most $2^{-b_i}$, and the past fixes its id, $\mathsf{hd}$ and $i$. Sum over the at most $Q$ queries. ∎

The next lemma counts reruns. Its familiar case is this: if the main run succeeds with probability $p$, and only then do we rerun until a second success, we expect $p\cdot(1/p)=1$ rerun. More generally, we may keep rerunning for as long as the main run would add something new to the reruns so far. If only $`j^{*}`$ reruns can ever add something new, we pay for only $`j^{*}`$.

**Lemma 3 (exchange).** Let $E$ be an event for a random $H$. Let the *tape* $H_1,H_2,\ldots$ have entries that are independent of each other and of $H$, each with the distribution of $H$ given $E$. Let New be a predicate such that every tape has at most $`j^{*}`$ indices $j$ with $`\mathrm{New}(H_{<j},H_j)`$. Suppose that a program pays $\mathrm{cost}(H_j)\ge 0$ at most once for each $j$, and only if $E$ and $`\mathrm{New}(H_{<j},H)`$ hold. Then it pays at most $`j^{*}\mathbb{E}[1_E\,\mathrm{cost}(H)]`$ in expectation.

*Proof.* Given $E$ and $`H_{<j}`$, the runs $H$ and $H_j$ are independent and identically distributed, so we may exchange them, after which the cost reads only $H$ and New only the tape. The mean payment for index $j$ is therefore at most $`\Pr[E]\Pr[\mathrm{New}(H_{<j},H_j)]\,\mathbb{E}[\mathrm{cost}(H_j)]`$. Sum over $j$. ∎

### Reading a word from one evaluation

Fix a site $(s,c)$ of round $i^{\circ}$. The algorithm Read starts from a run that occupies it, and takes the point $`(a_0,a'_0)`$ and the evaluation $\omega_0$ from $\mathrm{rec}(u)$. If $`\omega_0=a_0\Omega a'_0`$, then the true evaluations along the line with direction $(\dot{a},\dot{a}')$ are

```math
(a_0+\eta\dot{a})\,\Omega\,(a'_0+\eta\dot{a}')=\omega_0+\eta\,(\dot{a}\Omega a'_0+a_0\Omega\dot{a}')+\eta^2\,\dot{a}\Omega\dot{a}'.
```

Read has three stages. The first moves only $a$, and learns the vector $`o_1=\Omega a'_0`$ from the slopes. The second moves only $a'$, and learns $o_2=a_0\Omega$. The third moves both. By then the linear term is known, so again a single coefficient is unknown, and it is a combination of all entries of $\Omega$.

We choose the directions so that the unknown coefficients form a Reed–Solomon codeword, which lets some lines fail. Put $k_3=k_1k_2$ and $\mathrm{pw}(z)=(1,z,z^2,\ldots)$. Stage $j$ takes $l_j\ge k_j$ distinct values $z\in K$, and one line for each.

| Stage | Direction $(\dot{a},\dot{a}')$ | Vote of a draw at $\eta\ne 0$ with evaluation $\omega$ | Output |
| --- | --- | --- | --- |
| 1 | $(\mathrm{pw}(z),0)$ | $(\omega-\omega_0)/\eta$ | $o_1$ |
| 2 | $(0,\mathrm{pw}(z))$ | $(\omega-\omega_0)/\eta$ | $o_2$ |
| 3 | $(\mathrm{pw}(z^{k_2}),\mathrm{pw}(z))$ | $(\omega-\omega_0-\eta(\dot{a}o_1+o_2\dot{a}'))/\eta^2$ | $\Omega$ |

On each line, Read draws from $s$ with the point set to $`(a_0+\eta\dot{a},a'_0+\eta\dot{a}')`$ for a fresh uniform $\eta\in K$, until $\nu_j\ge 6$ draws have occupied the site. Those with $\eta\ne 0$ *vote* as in the table. If exactly one element is voted at two distinct $\eta$, it is the line's *result*, and otherwise the line is erased. Read decodes the results to a polynomial in $z$ of degree below $k_j$, whose coefficients are the stage's output, or outputs 0 if decoding fails. It opens no body.

**Lemma 4 (reading a word).** Let $`\Omega^{*}`$ be a word or $\bot$, independent of the run after $s$ and of Read's draws. Call an occupying run *true* if $`\Omega^{*}\ne\bot`$ and its evaluation is $`a\Omega^{*}a'`$, and *false* otherwise. Put

```math
\varpi_j=\frac{l_j}{l_j-k_j+1},\qquad n=\sum_jl_j\nu_j,\qquad\zeta=\sum_j\frac{\varpi_j\nu_j^2}{2|K|},
```

and let $`\alpha\ge\sum_j0.84\,\varpi_j/(\nu_j-3)`$. Given $s$, the probability that the run is true and Read misses $`\Omega^{*}`$ is at most $\alpha\Pr[\text{false}]+\zeta$. Read makes at most $n$ draws on average, counting 0 if the run does not occupy the site.

*Proof.* The lines of one direction partition the points, and given its line, the run is distributed as one of Read's draws. Apply Lemma 3, where $E$ is going through $s$ with a point on that line, and a draw is new if it occupies the site after fewer than $\nu_j$ others. This gives at most $\nu_j$ draws per direction.

For a true run, a true draw votes the value at $z$ of the polynomial whose coefficients are the entries of $`\Omega^{*}a'_0`$, of $`a_0\Omega^{*}`$ or of $`\Omega^{*}`$. In stage 3 this needs $o_1$ and $o_2$ to be right. So it is enough to bound each stage separately, giving stage 3 the right $o_1$ and $o_2$.

Fix a line and a coordinate in $K$ on it. Given this line, let a run be true with probability $\vartheta_1$ and false with probability $\vartheta_0$, and put $\vartheta=\vartheta_1/(\vartheta_0+\vartheta_1)$. The run is independent of the $\nu$ occupying draws, and its position $\eta_0$ is uniform. If it is true, a draw at $\eta_1\ne\eta_0$ whose evaluation is off by $`\omega'_1`$ votes the right result plus $`\omega'_1/(\eta_1-\eta_0)^{\iota}`$, where $\iota=2$ in stage 3 and $\iota=1$ otherwise.

Count 1 for an erasure and 2 for a wrong result. The count is at most 1 if a wrong element is voted twice, plus 1 if the right one is not. We bound the probability that the run is true and each of these happens.

A wrong element is voted twice only if two false draws at $\eta_1\ne\eta_2$ have $`\omega'_1(\eta_2-\eta_0)^{\iota}=\omega'_2(\eta_1-\eta_0)^{\iota}`$. In characteristic 2 this is a nontrivial linear equation in $\eta_0^{\iota}$, so at most one $\eta_0$ solves it. Over all pairs, the probability is at most $\binom{\nu}{2}/|K|$.

The right element can fail in two ways. Two of the run and the first two true draws may share a position. Given that the run is true, these three are independent with one law, which puts at most $1/(\vartheta_1|K|)$ on any position, since $\eta_0$ is uniform. So each of the three pairs costs at most $1/|K|$. Or fewer than two draws may be true, which has probability

```math
\vartheta_1\Pr[\mathrm{Bin}(\nu,\vartheta)\le 1]=\vartheta_0\cdot\vartheta(1-\vartheta)^{\nu-2}\big(1+(\nu-1)\vartheta\big).
```

This is the step that charges misses to lies. With $\vartheta'=(\nu-2)\vartheta$, the factor after $\vartheta_0$ is at most $(\vartheta'+\vartheta^{\prime 2}+\vartheta^{\prime 2}/(\nu-2))\exp(-\vartheta')/(\nu-2)$. Since $(x+x^2)\exp(-x)\le 0.84$ and $x^2\exp(-x)\le 0.55$ for $x\ge 0$, that is at most $0.84/(\nu-2)+0.55/(\nu-2)^2\le 0.84/(\nu-3)$.

Now average over lines. Counting only true runs, a direction has mean count at most $0.84\Pr[\text{false}]/(\nu-3)+\nu^2/(2|K|)$, as $\nu\ge 6$. Decoding is right if the $l_j$ counts sum to at most $l_j-k_j$, and Markov's inequality gives the factor $\varpi_j$. ∎

### Tapes, finders and leaves

Hypotheses (L) and (N) speak of messages that are fixed before a challenge, but the log holds only their digests. So we define the messages by reruns: what the attacker committed to at a site is what the first successful rerun from there shows. The main run's challenge is independent of that. If the main run shows other messages, we have a collision. If it shows the same ones, the hypotheses apply.

To see a proof's messages, we read its parent's word. An *extended run* is a run with independent randomness for one Read at each needed item of a node. If the parent of $u$ is $\top$, then $\mathrm{Open}(u)$ is the body of the top, at no cost. Otherwise Open runs Read at the parent and takes the slice where $\mathrm{rec}(u)$ stands. It returns that slice if it passes Check with $\mathrm{rec}(u)$, and $\bot$ if not. The item is *opened* if $\mathrm{Open}(u)\ne\bot$. Let $`\mathrm{Op}[z]=\mathbb{E}\sum_uz(u)\,\mathrm{time}(\mathrm{Open}(u))`$, summed over needed items.

The *value* of an extended run at a site of round $i$ is the $\tau_i$ of $\mathrm{Open}(u)$, if the run occupies the site and $u$ is opened, and $\bot$ otherwise. A *probe* is an extended draw. Its value needs one Read, and Read makes only plain draws. This is why replays nest just two deep.

Let $H$ be the main extended run. Give every site, on $H$ or not, an independent infinite tape of probes. Most tapes serve only the analysis and the finders, since the extractor reads just those at the last sites of leaves. Claims about tapes hold almost surely.

- The first value other than $\bot$ on a tape is its *listed* value.
- At a site of round 1, each value $\tau_1$ has a *table*, which stands in for $f$. At position $p$ it holds the column of the first probe with that value that opens $p$, or a fixed column if there is none.
- The *candidate* at a site $(s,c)$ of round $i$ is the prefix made of the listed $\tau_i$, the table of its $\tau_1$ at $(s_1,c)$, and the data that $s$ fixes by Lemma 1.

The algorithm Fill recovers the witness of an opened leaf from the tape at its last site. It keeps a set $A$ of positions with their columns, which starts empty. Call an extended run *new* if $`|A|<v`$, it opens a position outside $A$, and its value is the listed one or the first to appear. A new probe adds its least such position to $A$. Fill reads the tape for as long as $H$ itself is new, the stopping rule that Lemma 3 needs, and then runs Dec.

The successive sets $A$ form a chain that the tape fixes. Let $A^{\circ}$ be its largest set of size below $v$. We can now define the last bad set of a leaf. If the accepted $\rho_r$ have density at most $\varepsilon_r$, it holds all of them. Otherwise it holds those with $\mathrm{pos}(\rho_r)\subseteq A^{\circ}$, on which Fill would stop early.

An opened item of an extended run is *caught* if it is in one of three sets.

- It is in Dev if its value at one of its sites deviates from the listed one.
- It is in Col if its $\tau_1$ is listed but one of its columns differs from the table.
- It is in Bad if some $\rho_i$ is bad for the candidate at $(s_i,c)$.

If an opened item is not caught, its candidates are the prefixes of one accepted transcript with no bad challenge. That transcript has the correct $`\mathsf{nv}_c`$, because $c$ is live in the occurrence that gave $\mathrm{rec}(u)$. Caught items are rare, even when counted with their weights. The sums in the next two lemmas are over the items of $H$.

**Lemma 5 (caught items).** The weights of the caught items satisfy

```math
\mathbb{E}\sum_{\mathrm{Bad}}w\le\sum_iN_i[w\varepsilon_i],
```

```math
\mathbb{E}\sum_{\mathrm{Dev}}w\le\frac{N^{*}\bar{w}T+T\sum_iN_i[w]+\mathrm{Op}[(r+1)w]}{W'},\qquad\mathbb{E}\sum_{\mathrm{Col}}\hat{w}\le\frac{N^{*}\bar{w}T+TN_1[\ell\hat{w}]+\mathrm{Op}[(t+2)\hat{w}]}{W}.
```

*Proof.* A bad set depends on $s$ and the tapes alone, and $\rho_i$ is uniform given these. That gives the first bound.

Each of the other two has a finder. It runs M and picks one of $`N^{*}`$ indices into the needed items. It goes on with probability $w(u)/\bar{w}$ for Dev, or $\hat{w}(u)/\bar{w}$ for Col, and stops unless $u$ is opened. Its success probability, and its time beyond $T$, are then weighted sums over items, divided by $`N^{*}\bar{w}`$. The work factor bounds success by time, so it remains to bound the time. Opening $u$ itself costs one Op. From here on, the event $E$ of Lemma 3 is going through $s$.

*Dev.* The finder reads each tape of $u$ up to its first value. That value and the main run's both hash to $d_i$, so a difference solves $\mathsf{C}'$. A probe costs $T$, plus Open if it occupies the site. In Lemma 3, call a probe new if it has the first value. Then the sites of one round cost at most $TN_i[w]+\mathrm{Op}[w]$.

*Col.* The finder reads the tape at $(s_1,c)$ up to its first value, for one more Op, and stops if that differs from the main run's. It reads on until probes with that value cover $\mathrm{pos}(\rho_r)$, and runs Open only on probes whose record names a position that it still wants. Two different columns at one position under one root solve $\mathsf{C}$. Lemma 3 bounds the draws by $\ell$, where a probe is new if it enlarges the covered set. To bound Open on the later probes, apply the lemma for each $p$ to its cost on those that name $p$, where a probe is new if it is the first to cover $p$. Each probe names at most $t$ positions, so the sum over $p$ is at most $\mathrm{Op}[t\hat{w}]$. ∎

Fill can still fail on a leaf that is not caught, if too many of its probes show wrong columns. But a probe is distributed as the main run, so this too can be charged to Col.

**Lemma 6 (leaves).** The expected number of opened leaves that are not caught and get no witness is at most $`\mathbb{E}\sum_{\mathrm{Col}}(\hat{w}-1)`$, summed over leaves. All Fills together take expected time at most $TN_r[v]+\mathrm{Op}[v]$, where $N_r$ runs over the last sites of leaves.

*Proof.* A tape has at most $v$ new probes, so Lemma 3 gives the time. Fill reads at least one probe, whose $T$ covers the call of Dec. If the leaf is not caught, its $\rho_r$ is accepted and not bad. So the accepted challenges have density above $\varepsilon_r$, and $H$ opens a position outside $A^{\circ}$, which keeps Fill reading until $|A|=v$.

A probe that has the value of $H$ and is not in Col is accepted for the candidate, so the pair that it adds is clean. Fix the tapes of round 1 and apply Lemma 3 with cost $`1_{\mathrm{Col}}`$. The mean number of other pairs is at most $v$ times the probability that $H$ is in Col at this site. By Markov's inequality, more than $e$ of them occur with at most $v/(e+1)=\hat{w}-1$ times that probability. Otherwise (L) applies, and Dec returns a witness. ∎

### Proof of Theorem 1

The extractor makes the extended run $H$, reading a word at each needed item of a node, and runs Fill on each opened leaf.

At a site of round $i^{\circ}$, let $`\Omega^{*}`$ be the word $\Omega_c$ of the candidate, if that exists and is valid for the candidate's ports, and $\bot$ otherwise. It depends only on $s$ and the tapes, so Lemma 4 applies. A needed item of a node is true or false as in that lemma, and it is *missed* if it is true and Read does not return $`\Omega^{*}`$. We use two facts.

1. By (N), an opened item of a node that is not caught is true, and its $`\Omega^{*}`$ is valid for the ports of its body.
2. An item is opened if its parent is $\top$, or is true and not missed, since every slice of a valid word passes Check.

*Misses are rare.* We repeat the count of Section 1, with weights. By the two facts, a false item is caught, or its parent is false or missed. The items with parent $u'$ are slots of the records in its content, so by (Wt) their $w-1$ sum to at most $\Psi(u')$. Hence, in every run,

```math
\sum_{\mathrm{false}}(w-1)\le\sum_{\mathrm{caught}}(w-1)+\sum_{\mathrm{false}}\Psi+\sum_{\mathrm{missed}}\Psi.
```

In the other direction, multiply the bound of Lemma 4 by $1+\Psi$ and sum over sites. The weights were chosen so that $\alpha(1+\Psi)=w-1-\Psi$, which gives

```math
\mathbb{E}\sum_{\mathrm{missed}}(1+\Psi)\le\mathbb{E}\sum_{\mathrm{false}}(w-1-\Psi)+N_{i^{\circ}}[(1+\Psi)\zeta].
```

All these sums are bounded, so we may add the two inequalities in expectation, and the false items cancel. The mean number of missed items is at most $`\mathbb{E}\sum_{\mathrm{caught}}(w-1)+N_{i^{\circ}}[(1+\Psi)\zeta]`$. In effect, the weight of a caught item pays 1 for the item itself and $w-1$ for misses.

*The explanation.* Suppose that the run is good, nothing is caught or missed, and all Fills succeed. From the tops down, the two facts show that every needed item is opened and that every word read is valid. Every occurrence then has a body. If all bodies under each $q_1$ show the same ports, we have an explanation. Otherwise two of them collide on $d_1$. The extractor of words sees this in expected time $T+T_N$, where $`T_N\le TN_{i^{\circ}}[n]`$ by Lemma 4 (each stage of Read makes draws, and the last one covers its decoding), so it happens with probability at most $(T+T_N)/W'$.

*Adding up.* The runs that are not good are covered by $\kappa$ and Lemma 1. With Lemma 6, the mean number of caught items, misses and failed Fills is at most

```math
\mathbb{E}\sum_{\mathrm{Bad}}w+\mathbb{E}\sum_{\mathrm{Dev}}w+\mathbb{E}\sum_{\mathrm{Col}}\hat{w}+N_{i^{\circ}}[(1+\Psi)\zeta],
```

and Lemma 5 bounds the three sums. We charge its terms in Op to the parents. Opening an item costs one Read at its parent, and the items with one parent have $\sum w\le F+\Psi$. So by Lemma 4 those terms total at most $`TN_{i^{\circ}}[n(F+\Psi)\Xi]`$. Likewise $`\mathrm{Op}[v]\le TN_{i^{\circ}}[nv_c]`$ in the time of the Fills. Lemma 2 turns these sums over sites into the maxima of the theorem. ∎

### Two extensions

**Using witnesses.** A larger security proof will turn extracted witnesses into something hard to find. Take a problem that needs no instance, such as finding a collision of a fixed hash, with work factor $`W^{*}`$. Let an algorithm solve it from each pair of a run and an explanation in a set Win, in time $T$ plus work that is counted with the decodings. With the extractor it forms a finder, so Win has probability at most $`(2T+T_N+T_L)/W^{*}`$. The charges for $T_N$ and $T_L$ can join $\Lambda$ before we take the maximum. A bound on theft needs more than this, because in a replay the attacker may corrupt a key that stays secret in the main run.

**Variant: no declared integers.** The plain count of Section 1 needs no sizes or heights. Suppose that in every run, each item has at most $\Delta$ items of nodes at or below it along parents, and let all slots use one share $`\alpha<1/\Delta`$. A false item has a caught or missed item at or above it, so that count applies. With $w=1/(1-\alpha\Delta)$, Theorem 1 then holds with $w$ in place of both $w_c$ and $1+\Psi_c$ at the slots of nodes, and with $F_cw$ in place of $F_c+\Psi_c$.

We can always take $`\Delta=N^{*}\le T`$. So time and loss are polynomial for any directed acyclic graph and any cuts, with no cap. If M lists no item as live in two objects, $\Delta$ can be the most slots that one object shows.

## 4. A merge proof that can check its own kind

We now need a node that is sound slot by slot, and that reads each slot's content through one field element. To merge again and again, its slots must also be able to express its own Check.

The log makes this easier than in ordinary recursion. A child's challenges are in its record, so whatever is computed from them alone is a constant to the parent. We design the node so that its Check then consists of hash calls, linear equations on the hashed strings, and a single nonlinear test for each slot. That test applies the node's *gates*, the polynomials from which its constraints are built, to one vector that the prover sent. The parent has the same gates, and already applies them to every row of its witness. So it can take the child's vector as one more row.

### Row systems

Let $B\subset K'\subset K$ be the fields with $2^{16}$, $2^{64}$ and $2^{128}$ elements. Fix a basis $`\beta_0,\ldots,\beta_{127}`$ of $K$ over $`\mathbb{F}_2`$, with $`\beta_{16i+j}=\beta_{16i}\beta_j`$ for $`j<16`$, whose first 16 elements span $B$ and whose first 64 span $K'$. To *pack* bits is to sum them against $\beta$, and a *symbol* is an element of $B$, or 16 packed bits. Let $`(\beta_j^{*})_{j<16}`$ be the dual basis of $B$ under the trace $`\mathrm{Tr}:B\to\mathbb{F}_2`$, so that bit $j$ of a symbol $\varsigma$ is $`\mathrm{Tr}(\beta_j^{*}\varsigma)`$.

A slot's witness is laid out in *rows* of a fixed length $k$, one in each cell of a grid. We also read a row as a polynomial in $X$ of degree below $k$. A constraint is a weighted sum of gates and entries, over all cells. For example, to make entry 2 of some row $\mathbf{r}$ the product of entries 0 and 1, we give the gate $r_0r_1+r_2$ weight 1 in that row's cell, and everything else weight 0.

**Definition 6 (row systems).** Fix, for all types, a vector $S$ of *gates* $`S_1=1,S_2,\ldots,S_{\bar{m}}`$, which are polynomials on $K^k$ of degree at most $\bar{d}\ge 1$. A type has a grid $\Pi_1\times\Pi_2\subset K^2$, with $|\Pi_1|=k_1$ and both sides at least 2. The witness of a slot is a list of *bit rows* in $`\mathbb{F}_2^k`$. Each cell $\pi=(\pi_1,\pi_2)$ holds a row $`\mathbf{r}_{\pi}`$, which is zero, one bit row, or a *wide row* $`\sum_j\beta_j\mathbf{b}_j`$ made of 128 bit rows. Rows may repeat. With the ports $y$ read over $K$, as packs of 128 bits, equation $\iota$ is

```math
\sum_{\pi}\Big(\langle\Gamma_{\pi}^{\iota},S(\mathbf{r}_{\pi})\rangle+\langle U_{\pi}^{\iota},\mathbf{r}_{\pi}\rangle\Big)=\langle U_0^{\iota},y\rangle.
```

Row $\pi_1$ of the word $\Omega$ packs fixed bits of the cells $(\pi_1,\cdot)$, so $`(\Omega a')_{\pi_1}=\sum_{\pi_2}\langle U'_{\pi_2},\mathbf{r}_{\pi}\rangle`$ for weights $U'$ that are linear in $a'$. The type fixes the number of bit rows, and the types in the header fix the layout and all $U$. Only the gate weights $\Gamma$ depend on the content.

### Six rounds

The prover commits to the rows as Reed–Solomon codewords, and sends a random combination that tests the commitment (rounds 1 and 2). A sumcheck, with one round for each axis of the grid, reduces a slot's equations and its evaluation $\omega$ to a claim about one combination $\mathbf{v}$ of its rows (rounds 3 and 4). The prover sends $\mathbf{v}$ whole (round 5), and then ties it to the commitment (round 6).

Pack the bit rows $`\phi_{i,j}`$ of all slots by sixteens into polynomials $`f_i=\sum_{j<16}\beta_j\phi_{i,j}\in B[X]`$, indexed by pairs $i=(i_1,i_2)$. The $\ell$ positions are distinct points $z_p\in B$. Fix a degree $\bar{r}\ge 1$ and a threshold $\Theta\ge k+\bar{r}-1+\max(2\bar{r},127)$. Any $\theta\in K\setminus K'$ generates $K$, so each $\gamma\in K$ is the value at $\theta$ of one binary polynomial $\mathrm{bin}(\gamma)$ of degree below 128.

The challenges $\xi_i\in K$ and $\theta\in K\setminus K'$ are uniform. In rounds 3 to 5 the prover sends separate messages for each slot, and we omit the index $c$.

1. The prover sends the ports $y$ and the columns $`f(p)=(f_i(z_p))_i`$. The challenge is the *multipliers* $`\psi_i=\sum_{j\le\bar{r}}\psi'_{j,i_1}\psi''_{j,i_2}X^j`$, with all $\psi',\psi''$ uniform in $K'$.
2. The prover sends $\mathsf{g}=\sum\psi_if_i$. The challenge is the point $(a,a')$ and a weight $`\lambda_{\iota}`$ for each equation. These weights are the values of distinct monomials of degree at most 3, in variables uniform in $K$.
3. Let the bivariate polynomials $\mathbf{r},\Gamma,U,U'$ interpolate $`\mathbf{r}_{\pi}`$, $`\sum\lambda_{\iota}\Gamma_{\pi}^{\iota}`$, $`\sum\lambda_{\iota}U_{\pi}^{\iota}`$ and $`U'_{\pi_2}`$ on the grid. Put $\Phi=\langle\Gamma,S(\mathbf{r})\rangle+\langle U,\mathbf{r}\rangle$ for the equations, and $\Phi'=\langle U',\mathbf{r}\rangle$ for the evaluation. The prover sends $`P_1(Z)=\sum_{\pi_2}\Phi(Z,\pi_2)`$ and $`P'(Z)=\sum_{\pi_2}\Phi'(Z,\pi_2)`$, with $\omega$ in the clear part. The challenge is $\xi_1,\xi_3$.
4. The prover sends $P_2(Z)=(\Phi+\xi_3\Phi')(\xi_1,Z)$. The challenge is $\xi_2$, and we write $\xi=(\xi_1,\xi_2)$.
5. Put $`\hat{\Gamma}(Z)=\sum_j\Gamma(\xi)_jZ^{\bar{m}-j}`$ and $\hat{S}(Z;\mathbf{v})=\sum_jZ^{j-1}S_j(\mathbf{v})$. The prover sends $\mathbf{v}=\mathbf{r}(\xi)$ and $J(Z)=\hat{\Gamma}(Z)\hat{S}(Z;\mathbf{v})$. The challenge is $\xi_4,\xi_5,\theta$.
6. Let $`\gamma_{i,j}`$ be the coefficient of $`\phi_{i,j}`$ in $\sum_c\xi_5^{c-1}\mathbf{r}^c(\xi)$, and put $`\hat{\psi}_i=\sum_j\beta_j^{*}\mathrm{bin}(\gamma_{i,j})`$. The prover sends $`\mathsf{g}'=\sum\hat{\psi}_if_i`$. The challenge is one position in each of $t$ disjoint sets, the *strata*.

The formats of the messages enforce that $\mathsf{g}\in K'[X]$ has degree below $k+\bar{r}$, and $\mathsf{g}'\in B[X]$ degree below $k+127$. They also enforce $\deg P_j\le(\bar{d}+1)(|\Pi_j|-1)$, $\deg P'\le k_1-1$ and $\deg J\le 2\bar{m}-2$. The verifier makes six checks, the first four for each slot.

- (1) $`\sum_{\Pi_1}P_1=\langle\sum\lambda_{\iota}U_0^{\iota},y\rangle`$ and $`\sum a_{\pi_1}P'(\pi_1)=\omega`$.
- (2) $`\sum_{\Pi_2}P_2=(P_1+\xi_3P')(\xi_1)`$.
- (3) The coefficient of $Z^{\bar{m}-1}$ in $J$, plus $\langle(U+\xi_3U')(\xi),\mathbf{v}\rangle$, is $P_2(\xi_2)$.
- (4) $J(\xi_4)=\mathsf{nv}\cdot\hat{S}(\xi_4;\mathbf{v})$.
- (5) $\mathrm{Tr}(\mathsf{g}')(\theta)=\sum_c\xi_5^{c-1}\mathbf{v}^c(\theta)$, with Tr applied to coefficients.
- (6) $\mathsf{g}$ and $\mathsf{g}'$ *fit* the opened columns: at each opened point, they equal the stated combinations of the column's entries.

The polynomial $J$ is what keeps the native value short. An ordinary sumcheck would end with the verifier computing $\langle\Gamma(\xi),S(\mathbf{v})\rangle$, which takes $\bar{m}$ weights from the content (196 in our instance). Here that inner product is the middle coefficient of $J$, and testing $J$ at a random point takes only $\hat{\Gamma}(\xi_4)$. This one element is the correct native value, and nothing else reads the content.

Round 6 is needed because $\mathbf{v}$ weighs single bit rows, while a column shows them only in packs. The dual basis unpacks them: $`\mathrm{Tr}(\mathsf{g}')=\sum\mathrm{bin}(\gamma_{i,j})\phi_{i,j}`$, whose value at $\theta$ is the right side of (5). So an honest prover passes this check, as it does the other five.

### Soundness of one slot

Rounds 1 and 2 are [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). Multiplying by random polynomials, rather than scalars, lets it conclude from agreement on few points: 2,026 of 20,480 in our two-slot nodes, for rows of length 1,621. So few columns need to be opened. In return, it shows only that the committed rows are fractions with a small common denominator.

We use Theorem 1G of that page, with the challenges of its line S3. Let the oracle be arbitrary, and recall that $\Theta\ge k+3\bar{r}-1$. The following holds except with probability

```math
\varepsilon_1=\Big(\frac{2}{|K'|}\Big)^{\bar{r}+1}\binom{\ell}{k+2\bar{r}+1}\Big/\binom{\Theta-\bar{r}}{k+\bar{r}}.
```

On every set of more than $\Theta$ points that some $\mathsf{g}$ of degree below $k+\bar{r}$ fits, $`Df_i=\hat{f}_i`$ for polynomials over $B$ with $D\ne 0$, $\deg D\le\bar{r}$ and $`\deg\hat{f}_i<k+\bar{r}`$. The fractions $`\hat{f}_i/D`$ are unique for that set.

**Theorem 2 (one slot).** Fix the header and a slot $c$, and let the slot's content be fixed before $\rho_2$. There are bad sets with $\varepsilon_1$ as above and with

```math
\varepsilon_2=\frac{3}{|K|},\qquad\varepsilon_3=\frac{(\bar{d}+1)(|\Pi_1|-1)}{|K|},\qquad\varepsilon_4=\frac{(\bar{d}+1)(|\Pi_2|-1)}{|K|},
```

```math
\varepsilon_5=\frac{\max(2\bar{m}-2,\ k+16\bar{r}+\bar{c}-2)}{|K|-|K'|},\qquad\varepsilon_6=\frac{(\Theta/t)^t}{\text{product of the strata's sizes}},
```

that have this property. Suppose that no challenge is bad, and that the verifier accepts with the correct $`\mathsf{nv}_c`$ and any other native values. Then bit rows fixed by $(f,\rho_1,\mathsf{g})$ satisfy the equations of slot $c$, and $\omega_c$ is the evaluation of their word.

*Proof.* Let $\mathcal{G}$ be the set of points that $\mathsf{g}$ fits, and $\mathcal{G}'$ the part of it that $\mathsf{g}'$ fits too. If $|\mathcal{G}'|\le\Theta$, the last bad set holds the challenges inside $\mathcal{G}'$, and the inequality of arithmetic and geometric means gives $\varepsilon_6$. This covers the case $|\mathcal{G}|\le\Theta$, in which the bad sets of rounds 2 to 5 are empty and the rows are zero. Otherwise take $D$ and the $`\hat{f}_i`$ on $\mathcal{G}$. They are fixed by $(f,\rho_1,\mathsf{g})$, and so are the rows below, from which we define those bad sets. It remains to treat $|\mathcal{G}'|>\Theta$.

We first turn the fractions into bit rows. The product $\tilde{D}$ of the 16 conjugates of $D$ is binary, and $`\tilde{D}\hat{f}_i/D`$ is a polynomial of degree below $k+16\bar{r}$. So $`\hat{f}_i/D=\sum_j\beta_j\tilde{\phi}_{i,j}`$ with $`\tilde{\phi}_{i,j}\in\mathbb{F}_2(X)`$. Let pp take the polynomial part of a fraction, modulo $X^k$; this map is $K$-linear. The bit rows are the $`\mathrm{pp}\,\tilde{\phi}_{i,j}`$, which are binary by construction, and stars will mark the honest messages for them. For each slot $c'$, let $\mathbf{u}^{c'}\in K(X)$ combine the $\tilde{\phi}$ as $\mathbf{r}^{c'}(\xi)$ combines rows. Then $`\mathbf{v}^{*}=\mathrm{pp}\,\mathbf{u}`$.

Now suppose that an equation of slot $c$ fails, or that $\omega$ is false. In the first case the errors of the equations, weighed by $\lambda$, form a nonzero polynomial of degree at most 3. So off the second bad set, (1) forces $`(P_1,P')\ne(P_1^{*},P^{\prime*})`$ in either case. The right side of (2) is then off by a nonzero polynomial in $\xi_1,\xi_3$, of total degree at most $(\bar{d}+1)(k_1-1)$. So $`P_2\ne P_2^{*}`$ off the third bad set, and $`P_2(\xi_2)\ne P_2^{*}(\xi_2)`$ off the fourth.

The prover must now lie about $J$ or about $\mathbf{v}$. If $`\mathbf{v}=\mathbf{v}^{*}`$, then $`J\ne J^{*}`$ by (3). But with the correct native value (4) says $`J(\xi_4)=J^{*}(\xi_4)`$, which holds for at most $2\bar{m}-2$ values of $\xi_4$.

Otherwise $\mathbf{v}\ne\mathbf{u}$, since pp fixes $\mathbf{v}$. The $\tilde{D}(\mathbf{v}^{c'}-\mathbf{u}^{c'})$ are polynomials of degree below $k+16\bar{r}$, and the one for slot $c$ is nonzero. So off the fifth bad set, their sum with weights $\xi_5^{c'-1}$ is nonzero at $\theta$. On the other hand $`D\mathsf{g}'=\sum\hat{\psi}_i\hat{f}_i`$, because both sides have degree at most $\Theta$ and agree on $\mathcal{G}'$. Multiply by $\tilde{D}/D$, apply Tr, which is linear over $`\mathbb{F}_2[X]`$, and put $X=\theta$. This gives

```math
\tilde{D}(\theta)\,\mathrm{Tr}(\mathsf{g}')(\theta)=\sum_{c'}\xi_5^{c'-1}(\tilde{D}\mathbf{u}^{c'})(\theta).
```

By (5), the weighted sum vanishes at $\theta$ after all, which is a contradiction. ∎

The last step is Theorem 3 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md). The proof never uses another slot's check (4), which is why a made-up native value there does not help.

With $\Gamma$ computed from a statement $x$, the same six rounds make a leaf, though one that does not hide its witness. It meets (L) for $v=\Theta+1$ and $2e\le v-k-2\bar{r}$, by Lemma S2 of [the instance page](merging-cutting-proofs-instance.md).

### Closure

It remains to write Check as a row system in which the child's record affects only $\Gamma$. We get there by making every symbol of a hashed string a sum of gates. A linear test on a body, with whatever coefficients, is then just a choice of gate weights.

Let $h$ be a sponge over a permutation $\mathsf{p}$, with a rate of at least $2\sigma$ bits. Let $\sigma$ and the capacity be multiples of 128, and the rate a multiple of 16. Tags and padding must share no symbol with bodies or local data. The gates *hold* $\mathsf{p}$ if one call of it can be laid on some bit rows, with equations free of the content, so that:

- the solutions in bits are the runs of $\mathsf{p}$;
- the first row determines the input;
- in both input and output, each symbol of the rate and each 128-bit pack of the capacity is a gate on one of the rows.

A test on strings and their hashes is *hash-linear* if it is a list of conditions of four kinds, with coefficients in $K$ that are computed from a record.

- (a) An affine relation among the symbols of the hashed strings and of their hashes.
- (b) The same, with weights on single bits.
- (c) The same, plus a combination of gates on a vector in $K^k$ whose entries are affine forms as in (a) or (b).
- (d) A relation as in (a) that also reads the packs of either the first or the second $\sigma$ bits of a string, as that string's one free bit selects. It serves for Merkle paths whose turns are not in the record. Such a string starts a sponge, so these bits are in the input of its first call, and its free bit is an entry of that call's first row. For this kind, holding $\mathsf{p}$ includes gates on the first row for the free bit times each pack of the sum of the two halves.

The *shape* of a test is everything but its coefficients, including where each form on bits enters, and the type fixes it. A shape *fits* a grid that has cells for all its calls, with their first rows, free bits included, at the $\pi_2$ that the word packs. The grid must also have a wide cell for each vector, and 2,048 spare bits in cells for each form on bits, in conditions and in entries of vectors alike.

**Theorem 3 (closure).** Let the gates hold $\mathsf{p}$.

(i) Let Check be hash-linear for the types in a list, and let $\varphi_c$ be hash-linear too, with fixed weights on $y$. If the shape fits the grid, there is a layout of the slot such that, for each content, the word of every bit solution is valid, and all passing bodies and local data extend to a solution.

(ii) Let $16\mid\sigma'$, let hashed salts and nonces fill whole symbols, and let digests truncate $h$. Encode each $\tau_i$ so that it extends the padded $`\tau_{i-1}`$, with elements of $K'$ and $K$ as 4 and 8 symbols. Then Check of the compiled node is hash-linear, with one form on bits and $\bar{c}$ vectors.

So for slots laid out by (i), Theorem 2 gives (N) with $i^{\circ}=2$, and a node type whose shape fits its own grid nests to any depth.

*Proof.* (i) Lay out all the calls. On the rate, a block of a string is the input of a call plus the output before it, so its symbols are sums of two gates. Equations in gates chain the capacities from zero, and fix tags and padding. So the bit solutions are runs of $h$. The word packs the first rows, and these give the strings.

A condition of kind (a) is now an equation with $\Gamma$ taken from the record. For kind (b), take a form $`\sum\gamma_{I,j}\mathsf{bit}_{I,j}`$ on the bits of symbols $\varsigma_I$. Single bits need not be gates, but the trace gives $`\mathsf{bit}_{I,j}=\sum_{i<16}(\beta_j^{*}\varsigma_I)^{2^i}`$. Since squaring is additive, the form equals

```math
\sum_{i<16}Y_i^{2^i},\qquad\text{where }Y_i=\sum_{I,j}\gamma_{I,j}^{1/2^i}\beta_j^{*}\varsigma_I.
```

Each $Y_i$ is of kind (a). Put their bits in the spare bits, from which the fixed weights $\beta_j$ and $\beta_j^{2^i}$ read $Y_i$ and $Y_i^{2^i}$.

For kind (c), tie all $k$ entries of a wide row to their forms, picking each entry by a fixed $U$, and weigh the gates of that cell. Kind (d) weighs gates of a first row, which holds the free bit. All these steps are equivalences.

(ii) In this encoding one running sponge gives all the digests, and since $16\mid\sigma'$, testing a digest compares whole symbols with constants. A step of a path ties an output to the left or right half of the next input, by weights 0 and 1. Checks (1), (2), (3) and (6) are of kind (a), with coefficients from the header and the challenges. Check (5) is of kind (b), and check (4) is of kind (c). ∎

**Example: Keccak.** We use the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)), which is Keccak with 12 rounds. Round $i$ maps the state $`\mathbf{a}_i`$ to $`\mathbf{a}_{i+1}=\chi(\mathcal{L}\mathbf{a}_i)+\mathsf{RC}_i`$, where $\mathcal{L}$ is linear, $\chi$ has degree 2 and $\chi^{-1}$ has degree 3. We commit to only every third state, and let the gates work outward from it in both directions.

A call takes the four rows $`\chi(\mathcal{L}\mathbf{a}_{3j})`$, for $`j<4`$. Each has four more bits, which one equation sets to the $j$-th unit vector, so the round constants are linear in the row. Going back by $\mathcal{L}^{-1}\chi^{-1}$ gives $`\mathbf{a}_{3j}`$, and going two rounds forward, with degree 4, gives $`\mathbf{a}_{3j+3}`$. Each of these maps supplies 68 symbols of the rate and 4 packs of the capacity, for 144 gates in all, and 13 packed equations join one row to the next. We add gates that multiply two entries, for leaves whose verifiers multiply field elements, and the gates of kind (d), which have degree 4.

The node does fit in itself: for the type that merges two nodes, Check takes 1,509 calls, and a slot has room for 1,520 (Appendix A). [The instance page](merging-cutting-proofs-instance.md) lists the gates and equations, with a predicate $\varphi_c$ and a leaf, and its Part 8 lays out the slot of a payment.

## 5. Limits

**Verification is linear.** In the prototype V takes 0.77 ms per payment, against 1.8 ms to check that payment's bodies directly. We extrapolate 7 MB and 3 s for an object of 4,096 payments.

**Sums do not survive cuts.** A dead slot backs nothing, so value must balance inside one slot, or else a native rule must keep the slots live together. Only slots can be cut, so a top cannot be removed from a final proof.

**Cuts keep ancestors.** If a random half or tenth of a balanced tree's payments stay, its merges [cost](../../code/recursion/merging-cutting-proofs/bit_table_direct.py) 760 or 1,668 bytes per remaining payment, in place of 421. A lone payment under 64 levels costs 30 kB. Anyone can make a cut, or undo it with the deleted part, so blocks must commit to the log.

**Digests are long.** With 32-byte digests our bound gives only 54 bits, in setting 4 below. With 64 bytes, where a digest is a whole output of $h$ and $W'=W$, it gives 114, no more than with 62, because anchors keep 62 bytes (Part 3 of [the instance page](merging-cutting-proofs-instance.md#3-the-predicate-on-anchors)). To reach 128 it would need a sponge of larger capacity and a larger $K$, among other changes. [We compute](../../code/recursion/merging-cutting-proofs/limits.py) that the term for 256-bit links alone reaches 1/2 at $2^{127.2}$, and our value of $\kappa$ at $2^{119}$. The last rounds of nodes and leaves have errors of 119.6 to 121.8 bits, counting their grinding but no weight, so they would need more opened columns or more grinding.

For one kind of round, a natural class of reductions cannot avoid the doubled length. Call a round *critical* if an efficient prover with no witness always passes when it sees that round's challenge before fixing its message. Idealize the digest of such a round, and reduce by a black-box argument to finding its collisions with probability 1/2 in $2^{\sigma'/2}$ calls. This needs $\sigma'\ge 4\log_2T-2b_i-11$, by Proposition 1 of [the ledger theorem](../systems/ledger-theorem-no-oracle.md). That page has an example of a critical round, a last round that only picks positions. At depth one, it also gets shorter digests from stronger assumptions on $h$, such as on multi-collisions. We leave open which of our rounds are critical, and whether our further factor $n_c$ is needed.

**The extractor is slow.** In setting 4 below, at $T=2^{114}$, our bound on $T_L$ is about $2^{246}$, so extracted witnesses serve only in reductions to harder problems than that. In settings 1 to 3 at 62 bytes, with the $T$ and the parameters of Read that give their figures, [the bound is](../../code/recursion/merging-cutting-proofs/limits.py) $2^{251}$ to $2^{253}$. This is more than the $2^{248}$ of a birthday search on a digest, and within 4 bits of $W$. The bounds are on the mean time. Stopping the extractor at $j$ times its bound adds at most $1/j$ to the error. In setting 6, where the bound is about $2^{222}$, a strict limit of $2^{242}$ thus about doubles the error of $2^{-20}$.

Extraction also comes once, after the run. We do not treat signatures inside witnesses, and we prove no theorem here about theft or about a whole ledger. Section 6 states [a conjecture](#the-prototypes-ledger).

**Sizes are declared.** One caught lie can hide every false item below it, shown under many different cuts, and Read may miss a share $\alpha$ at each. So the count needs a bound that holds across cuts. Theorem L of [merging with no declared size or depth](uncapped-merge-ladder.md) drops the declarations, at the price of 32-byte evaluations. With $2^{46}$ slots shown, up to four per node, $b_2=20$ and 62-byte digests, it gives 110.5 bits, for ideal oracles and assumed errors of the leaves and the final proof.

**Relaying is open.** Each merge spends size and height, and cuts give neither back. A merge with one slot adds 405 bytes to the log, and costs its maker no fee. Anyone can declare the cap outright, after which the object can be closed by a final proof but not merged again. We have no good [rule for relaying merged proofs](../wallets/merged-proof-relay.md).

**The tree shows.** Merge, Cut and Seal hold no secret. So if the leaves can be simulated jointly from their $(x,y)$, an observer learns at most the tree, with the statements, ports and local data of all proofs ever merged. It may learn all of that. The leaves' stubs also stay in the log unchanged, so whoever has seen them knows them again. Corollary 4 of [the barriers to untraceable steps](../zero-knowledge/untraceable-steps-barriers.md) shows, under its hypotheses, why a change of format alone is unlikely to remove this. [Blind logs](blind-log-rewinding.md) explore extraction without seeing the tree.

**Wallets must not reuse randomness.** A wallet that answers different challenges on one oracle gives away the columns that Fill needs. So its randomness must depend on id, on the proving program and on all its inputs.

## 6. Numbers and a prototype

### The bound in six settings

We take $h$ to be TurboSHAKE256, with $\sigma=512$. By Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342), an attack that makes $z$ calls succeeds with probability at most $1-\exp(-z^2/2^{513})$ more than it would on a random oracle. The claim is for single-stage games that make no use of the function's compact description. We take from it only the work factors $W=2^{255}$ and, for $\sigma'\le 496$, $W'=2^{\sigma'/2}/\sqrt{2}$.

A unit of time is one call of the permutation, one query or one parsed field. Doubling the time of replays would cost about half a bit. We cap the list of accepted objects, so V and Unseal are a small part of $T$.

A slot holds a node or a payment. A payment has two inputs, a payee and change, and it comes with three leaves of four rounds each: one *spend proof*, and two *approval proofs* of signers' keys. Its slot has $\Psi_c=0$. The caps are $`\bar{c}+\sum\mathsf{sz}_c\le\bar{N}=8{,}190`$ and $\bar{h}=64$. The table gives $\log_2T$, rounded down, at which Theorem 1 reaches error 1/2 with $`Q=N^{*}=T`$. [We compute it](../../code/recursion/merging-cutting-proofs/bit_table.py) from Appendix A.

| Setting | 56-byte digests (385 bytes per merge) | 62-byte digests (421 bytes per merge) |
| --- | --- | --- |
| 1. One type of node, also used for the leaves, and no final proof | 104.5 | 116.2 |
| 2. Payments, with no final proof | 104.4 | 115.9 |
| 3. As 2, with a final proof, and witnesses searched for collisions of $h$ | 104.4 | 115.7 |
| 4. As 3, with relations that truncate $h$ as the digests do | 102.8 | 114.0 |
| 5. As 4, with sizes only and any height | 100.7 | 112.0 |
| 6. As 4, at error $2^{-20}$ | 93.2 | 98.1 |

At 62 bytes, setting 4 has $T_N\approx 2^8QT$ and $T_L\approx 2^{18.4}QT$. Larger caps cost little: with $\bar{N}=65{,}535$ and $\bar{h}=256$ it still gives 112.8 bits. With no declared integers it gives 111.9, 110.2 and 91.9 bits for $\Delta=2^{11}$, $2^{13}$ and $2^{23}$, and 45.9 for $\Delta=T$. Honest use alone would exhaust that last figure after $2^{25.4}$ payments, since $Q$ counts their grinding, about $2^{20.6}$ queries each.

Setting 1 uses the small leaf of [the instance page](merging-cutting-proofs-instance.md), and assumes nothing about payments. Its witnesses also truncate $h$, and searching them for collisions [leaves 114.3 bits](../../code/recursion/merging-cutting-proofs/simple_form.py) at 62 bytes. Settings 2 to 6 rest on Assumption P below and on three more results of that page, of which setting 2 needs the first two.

- By Corollary S4, spend and approval proofs meet (L), with the parameters and errors of Appendix A.
- By Proposition S8, (N) holds for the slot of a payment, on the grids of Appendix A.
- By Theorem S11 and its table, $\kappa$ is at most its value in Appendix A, and Unseal takes less than $2^{30}$ steps per final proof, counting 16 products as a step. For this, V must admit only nodes as the tops of a final proof, with at most 10,240 calls and eight vectors in all, and $`\varphi_{\top}`$ must be of kind (a).

From a spend proof, Corollary S4 extracts bits that meet its constraints. Assumption P says that constraints of the size we counted can express a real spend, which we take from [the tower design's specification](../systems/tower-specification.md). There an *action* spends or creates a note, an *anchor* names the ledger state that was used, and a shared account needs a quorum of its signers. A *lookup* (a *read* on that page) shows that a note was not spent in a past *epoch* of blocks, by opening a gap in the sorted tree of that epoch's published values.

**Assumption P (constraints of the spend).** Join the value statement and the signature statement of that specification (its Section 10), for one group of three actions, with two lookups and room for two signers (two signature checks in its Section 15), in this form.

- Every hash is $h$ under its own tag, whole or truncated as the setting says. Trees are binary, with paths of 48 steps for a note, 50 for a lookup and 3 for a key. All hashes together take at most 304 calls.
- There are three ports of 64 bytes. One is the anchor, in the form of Part 3 of the instance page. The other two replace the signature checks. They are blinded keys, as in Appendix E of [the end-to-end theorem](../systems/end-to-end-theorem.md), and each opens to a key of the account's policy if its signer counts toward the quorum. If both count, the second key comes later in the account's list of keys than the first, as rule (59) of the specification asks.

We assume that this relation has gates and glue equations in the form of Section D of [batching across provers](cross-prover-batching.md), with $k=512$. In that section's terms, they take at most 1,996 rows in all, 912 lanes (12 rounds of 304 calls, at four calls per lane), 930 slots per quotient, 26 gates in two packs, and glue monomials of degree 542. The ports and the statement enter only the glue equations. These are affine in the bits of rows and ports together, with fixed coefficients and a constant term computed from the statement. Every witness extends to bits that meet all gates and glue equations, and a witness can be read from any such bits within the time of Dec.

### The prototype

[Our prototype](../../code/recursion/oracle-free-merging) implements the merge, payment and final proofs of the instance page, with 62-byte digests. It makes the proofs of payments, merges them, moves them to newer anchors, cuts them and makes final proofs. The times in Section 1 are for one core of a Xeon Platinum 8488C. Those of provers are means, grinding included, and those for verifying a log or a body are the fastest of five runs. An approval proof takes 3 ms there. A signing device is far slower: on an emulated Cortex-M4, a proof with the same table, openings and grinding takes [595 million cycles](../systems/end-to-end-theorem.md#cost) in two passes, or about 10 s at 64 MHz.

Its payment has three actions, with the change in the note that pays the fee, and a fourth would cost a second spend proof. At 910 payments per block, the 1,720 on-chain bytes are 525 for the transaction and its type byte, 744 of leaf stubs, 421 for a merge and 31 for a share of the final proof, each rounded. They omit the memo and ciphertexts. A cut leaves 32 bytes for the name, 16 for the native value and 3 for type and size. The prototype also has an eight-round node with four slots, which takes 141 ms and lowers the merges' share from 421 bytes to 194, and the total to 1,495.

Long digests make most of the gap to Tachyon's 775 bytes. In pairs, the leaf stubs and the merge hold eighteen digests, and at 32 bytes these alone would be 540 bytes shorter, out of a gap of 945. Room for one signer in place of two would save four digests, or 248 bytes, but show the size of the quorum.

The prototype hashes a query's fields before grinding on them, and adds a random offset to each native value (a *mask*, though it hides nothing). Parts 5 and 6 of [the instance page](merging-cutting-proofs-instance.md) extend our results to these formats and to the four-slot node, with which setting 4 gives 113.7 bits. The oracle $G$ is SHA-256 for leaves and [keyed BLAKE3](../systems/hash-modes.md) otherwise, so applying that figure to the prototype assumes that these calls act as a random oracle independent of $h$.

The link between the prototype and the theorems is tested, not proved. Its spend has gates and glue equations within the sizes of Assumption P, and they agree with a direct check of the relation on 13,837 altered cases. Its slot equations and its Check refuse the same altered bodies, and a second verifier, written in Python from Section 4 and Parts 1 to 3, 5 and 6, accepts its merges. That verifier takes the native values of slots over payments from the first.

### The prototype's ledger

Witnesses are not yet a safe ledger. For that we borrow the rules of the tower design, our ledger that stacks four fixed levels of proof.

**Conjecture (ledger).** Let payments prove the relation of Assumption P, and let each block carry a log and a proof that V accepts, within 64 levels and 8,190 slots. Take the rules and safety claims from Sections 5, 12, 15 and 19 of [the tower design's specification](../systems/tower-specification.md), with a history check and a transparent pool (of public coins) that meet its Section 15. Assume the hypotheses of Theorem 1 in setting 4, against a classical attacker, and that nobody finds an input on which the truncated hash is zero, the value of an empty subtree. Then, up to the error of that theorem, no note is spent twice, and the ledger has *balance* (each payment adds up) and *supply integrity* (no value is created). It also has *spend authority* (only approved spends pass), if the corrupted owners are fixed in advance, the pseudorandom function in the owners' signing devices is secure, and the devices have keys of 128 bytes and proofs that can be simulated, under the conditions of Theorem 7 of [the end-to-end theorem](../systems/end-to-end-theorem.md). Simulation needs Merkle leaves that hide their columns and first digests that cannot be predicted (Appendix E there). Here a theft counts only if the stolen note's contents are exhibited.

The evidence is that the tower design's ledger is proved safe once it is handed a witness for each accepted proof, and extraction supplies such witnesses. The logged design [carries such an argument through](../systems/logged-ledger-theorems.md) for its own ledger. Spend authority takes more than extraction, since rerunning an honest signer may reveal its key. The prototype pads signing keys of 64 bytes with zeros to 128, so spend authority there also needs $h$ to resist preimages. Its issuance, transparent pool and delivery of notes are placeholders, and nothing in it runs in constant time.

**Notes expire.** A note has a different *nullifier*, the value that marks it as spent, in each epoch of 4,096 blocks (3.56 days), and validators [keep only recent ones](../../05-sets.md). With recursion, the proof that a note went unspent can grow one step at a time and stay hidden. Here every step would leave digests in the log, and their number would tell [the note's age](../../goals.md#r17). So the spend has a fixed number of lookups, shared among its inputs, and each covers one note for one epoch.

With $j$ lookups of its own, a note born in epoch $i$ can be proved against anchors up to epoch $i+j$, and the proof can be mined in that epoch or the next. Moving it to a newer anchor does not extend this, since the spend shows the nullifiers of those two epochs only. With the two lookups of Assumption P, [notes last](../../code/recursion/oracle-free-merging/tests/ledger_test.out) 7 to 11 days as two inputs of the same age, and 11 to 14 if spent alone. A note not spent within those 11 to 14 days is lost. A wallet can gather its funds in one note and pay it back to itself as change every three epochs. That payment has one action in place of three, which saves 248 of the 1,720 bytes, so in full blocks it costs 1.5 kB each time, or 50 kB a year.

More lookups need a larger proof. One takes 52 calls, so a spend with 128 has 6,856 calls in place of 304. [We estimate](../../code/recursion/oracle-free-merging/reads.py) that with rows of the same length its opened columns alone take about 10,600 calls to check, and that columns and messages take about 2,400 at the best length, where the largest slot has room for 1,776. Even 128 lookups cover only 227 days for two inputs of the same age and 149 for three. If validators keep both nullifiers of each spend, a lookup covers two epochs (Section 13 of the specification), and these become 455 and 298 days.

**Beside our other ledgers.** A log does not force such short lifetimes. [The logged design](../systems/logged-design.md) has epochs of 28 days and pads every input to the same number of lookups, at most 512, which keeps notes spendable until year 40 of the chain. In its second stage, strangers can merge and cut its proofs, though not move them to newer anchors. In a block of 910, a payment with two signers then takes 1,230 to 1,480 bytes there, against 1,495 to 1,720 here, and uploads 373 kB on a chain between 10 and 20 years old, against 149. Its bound on supply integrity gives 111 bits for 16 levels of merges, against classical attackers and with ideal oracles and correct circuits. The tower design computes the challenge hashes of its lower levels in circuits, and its miner needs all the wallet proofs. In a block of 910, a payment like ours leaves about 395 bytes on chain there: 284 of its own, and its share of a block proof of 101 kB.

## 7. Lean, code and related work

**Lean.** [The Lean development](../../lean/recursion/merging-cutting-proofs) proves Theorem 1 (`main_theorem_form`), its simplest case and the error bounds of both extensions. It takes the experiment as a finite tree of runs, and (L), (N), (Wt), $\kappa$ and the work factors as hypotheses. It counts time in draws, with no cost model for decoding or parsing. Further statements fix what the bound is about: the explanation consists of the words that Read outputs and the witnesses that Dec finds in opened columns, and each finder wins only with a collision among bodies whose replays it paid for. The development also proves Theorem 2 (`node_one_slot_sound`), and both parts of Theorem 3 as statements about tests on symbols, the first in another layout (`check_closure`, `check_encoding`).

[A second part](../../lean/recursion/merging-cutting-proofs/nesting) joins these results. It defines the compiled node, whose slots hold nodes or small leaves, for any permutation that the gates hold and any grid that the shape fits. It proves (N), (L) and (Wt) for these types (`types_meet`, `weights_meet`), that honest merges pass Check at all challenges (`merge_complete`), and that a tree of every shape within the caps can be built, if some nonce passes the grinding in each round (`any_depth`). It then builds "two nodes" on Keccak, with the 196 gates, and with 1,509 calls for Check and 16 for the predicate in each slot, and proves the figure of setting 1 at 62 bytes: up to $T=2^{116.2}$, the error is at most $\kappa+0.44$, given the work factors of Section 6 (`setting_one`). The leaf's decoder is defined by the axiom of choice, as some solution of the linear system of Lemma S3, and not as a program that solves it. Payments, the four-slot node, the formats of Part 6 and the final proof have paper proofs on the instance page.

**Code.** [The programs](../../code/recursion/merging-cutting-proofs) compute the bounds, and run small models of the extractor and of Section 4 against cheating provers. At toy sizes extraction often fails, so the model tests that each failure has a cause that the proof pays for.

**Leaving the oracle to the verifier.** Our log is in the spirit of half-aggregation of Schnorr signatures ([Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350); [Chen and Zhao](https://eprint.iacr.org/2022/222)), where each signature keeps its first message and the verifier derives its challenge. The nearest precedent for recursion is in Section 2.3 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646), who obtain proof-carrying data in the random-oracle model that is not succinct: the proof lists every oracle query of its circuit, with the answer, and the verifier checks the list. Their Merkle trees use the oracle too, so extraction is straight-line, and the list holds the hashes of the openings. Our log fixes only the queries that give challenges and names, and we pay by rewinding.

In Section 2.3.1 of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808), a single prover halves a batch at each level, under LWE, and the verifier computes each level's queries and a short state outside the circuit, which takes them as constants. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) draw an inner proof's first challenge outside the circuit, and [the Linea prover](https://eprint.iacr.org/2022/1633) recurses on itself and applies Fiat–Shamir once. [Binyi Chen's Symphony](https://eprint.iacr.org/2025/1905) keeps the oracle out of the circuits of lattice folding. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/merging.md) faces the same choice for aggregates of ML-DSA signatures. It keeps them short and assumes an extractor at each level.

**Merging at any depth.** [Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs for languages in P under LWE, also with declared weights. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) do so for languages that a trapdoor decides, and our [fault extraction](fault-extracting-pcd.md) uses a trapdoor too, with proofs of fixed length under circular LWE. [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) give multi-hop batch arguments for NP under LWE.

[Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) and [Chen et al.](https://eprint.iacr.org/2023/587) study recursion in richer oracle models, while [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove barriers to succinct incremental proofs in the random-oracle model. One of them, for zero-knowledge proofs of knowledge, holds if collision-resistant hashes exist, even when security also rests on falsifiable assumptions. Our verifier is not succinct, so none applies.

Where an extractor is assumed for each proof, its size can grow by a polynomial at every level. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095), extending an idea of [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1), answer with wide trees of constant depth, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) ask when security can be proved beyond constant depth. Hash-based accumulation ([Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474); [Szepieniec](https://eprint.iacr.org/2024/1752)) recurses with the oracle in a circuit.

Cuts are known where statements are only hashed or committed ([Goyal](https://eprint.iacr.org/2024/737), Section 2.1; [Haber, Horne and Zhang](https://eprint.iacr.org/2016/1165); [Campanelli et al.](https://eprint.iacr.org/2020/149)). In these notes, [the logged design](../systems/logged-design.md) builds a ledger on a log of merges.

**The extractor.** Decoding along lines through a point of known value is due to [Sudan, Trevisan and Vadhan](https://doi.org/10.1006/jcss.2000.1730). The vote of Lemma 4 is the collinearity test of [Goyal, Richelson, Rosen and Vald](https://eprint.iacr.org/2014/586), and [Boyle, Chung and Pass](https://eprint.iacr.org/2013/650) extract by local list decoding. The table of first openings and the counting of Lemma 3 are in Section 2.2.2 of [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209). Hypothesis (L) and Fill follow Theorem 5 of [rewinding at the last challenge](../systems/ledger-theorem-extractor.md).

**The merge proof** has row systems like those of [Feneuil and Rivain](https://eprint.iacr.org/2025/1085), packs bits as [Diamond and Posen](https://eprint.iacr.org/2024/504) do, and meets Keccak's rounds from both sides as [Baum et al.](https://eprint.iacr.org/2026/109) do. Passing a claim on to the parent is familiar from accumulation ([Bünz et al.](https://eprint.iacr.org/2020/1618); [Bünz and Chen](https://eprint.iacr.org/2023/620)), and deferring the evaluation of weights from Sonic ([Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099)).

## Appendix A. Parameters

**Nodes.** A row has $k=1{,}621$ entries: 1,600 for the state, 4 round bits, 16 for the $Y_i$ and a selector for kind (d). All types have $\bar{m}=196$, $\bar{d}=4$, $k_1=64$, $\Theta=k+3\bar{r}-1$, $\mu=256$ and $(b_1,\ldots,b_5)=(10,18,10,10,10)$. The sizes of the strata differ by at most one, and $\mathsf{rt}$ is a layer of 40 subroots, or 32 for "any one".

A slot with $64j$ calls and $j'$ wide rows has $|\Pi_2|=4j+3j'$, $k_2=13j$ and $64(4j+2j')$ bit rows. Sixteen of its calls serve $\varphi_c$, and the rest are its *room* for children. The column "Check" counts the calls that a parent needs for a node of that type. Errors are given to the nearest tenth of a bit.

| Node over | $\bar{c}$ | $j$ | $j'$ | $\ell$ | $t$ | $\bar{r}$ | $-\log_2\varepsilon_i$, by round | $b_6$ | Check | Room |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| two payments | 2 | 23 | 1 | 20,480 | 32 | 135 | 167.0, 126.4, 119.7, 119.1, 116.1, 106.8 | 15 | 1,500 | 1,456 |
| two nodes | 2 | 24 | 2 | 20,480 | 32 | 135 | the same, but 119.0 in round 4 | 15 | 1,509 | 1,520 |
| any two | 2 | 28 | 2 | 20,480 | 32 | 135 | the same, but 118.8 in round 4 | 15 | 1,591 | 1,776 |
| any one | 1 | 28 | 2 | 65,536 | 21 | 192 | 131.2, 126.4, 119.7, 118.8, 115.8, 102.9 | 18 | 881 | 1,776 |

**Leaves.** These are from Parts 4 and 8 of [the instance page](merging-cutting-proofs-instance.md), at the sizes of Assumption P, with error bits rounded down. Checking a payment's three proofs takes at most 1,443 calls. Setting 1 instead uses the small leaf of Part 4, which has the parameters of "two nodes", $v=2{,}026$ and $e=67$.

| Leaf | $\ell$ | $t$ | $k$ | $\bar{r}$ | $v$ | $e$ | $-\log_2\varepsilon_i$, by round | $b_i$, by round |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| spend | 65,536 | 16 | 512 | 98 | 866 | 79 | 165.4, 116.7, 115.2, 99.8 | 16, 16, 16, 20 |
| approval | 6,400 | 25 | 160 | 19 | 307 | 54 | 145.4, 119.5, 117.3, 109.6 | 6, 6, 9, 10 |

**The bound.** A slot over a payment has $F_c=3$ and $v_c=1{,}480$, and at 62 bytes its read is charged $1+3W'\Xi_c=19.5$ times. For the final proof we take $\kappa=T2^{-120}+T^22^{-249}+T^22^{-255}$, slightly above the bound in Part 9 of the instance page. We divide $\alpha_c$ among the three stages of Read in proportions $\alpha^{(j)}$, and take $`\nu_j=\lceil 0.84\,\varpi_j/(\alpha^{(j)}\alpha_c)\rceil+3`$.

Setting 2 at 62 bytes, the worked example of Section 1, has $\alpha_0=2^{-10}$ and $\delta=2^{-7}$. Its three stages have $l_j/k_j=16,8,2$ and $\alpha^{(j)}=0.16,0.2,0.64$. Then $\bar{w}=14.3$, and a slot of "any two" with $\Psi=0$ has $n=2^{27.1}$ and $\zeta=2^{-102.8}$. At $Q=T=2^{115.9}$, the largest values of $Q2^{-b_i}\Lambda$ are 0.47, in round 2 of "any two", and 0.45, in round 6 of "any one". Setting 4 at 62 bytes has $\alpha_0=\delta=2^{-8}$, $l_j/k_j=8,4,2$ and $\alpha^{(j)}=0.08,0.12,0.8$, which give $n=2^{24.9}$.

## Appendix B. Notation

The letters $i,j,\iota,z$ are local wherever they appear.

| Symbols | Meaning |
| --- | --- |
| $h,\sigma,\sigma'$; $`W,W',W^{*}`$ | The hash, its bits, a digest's bits; work factors |
| $r,b_i,\varepsilon_i$; $f,\ell,t,p$ | Rounds, grinding bits, errors; oracle, columns, columns opened, position |
| $x,y$; $\tau_i,d_i,q_i,\rho_i$ | Statement, ports; hashed messages, digest, query, challenge |
| $c,\bar{c},R_c,\varphi_c$; $\Omega,(a,a'),\omega$ | Slot, slots per node, content, predicate; word, point, evaluation |
| $\alpha,\Psi,w,\hat{w},\bar{w}$ | Share of misses, and weights |
| $`\bar{N},\bar{h},N^{*},\Delta`$ | Caps on size, height, needed items, items at or below one |
| $u,s,H$; $N_i,\mathrm{Op}$ | Item, fork point, main run; sum over sites, time of opening |
| $\Lambda$; $T_N,T_L$ | Charge of a query; time for words, time for leaves |
| $n,\zeta,l_j,\nu_j$; $v,e$; $F_c,v_c,\Xi_c$ | Constants of Read; of Fill; of a slot's children |
| $k,S_j,\pi,\mathbf{r},\Gamma,U$ | Row length, gates, cell, row, gate weights, fixed weights |
| $\bar{r},\Theta,D$ | Degree of the multipliers, threshold, denominator |
