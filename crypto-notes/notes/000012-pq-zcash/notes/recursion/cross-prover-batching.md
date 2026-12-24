# Batching hash-based proofs from many wallets in about a millisecond each

[Tachyon](../../01-tachyon.md) uses curves to merge the proofs of many wallets into one. With hashes, the usual route is [recursion](../../07-recursion.md), in which a circuit runs the verifier of each wallet's proof. That is expensive, and since the circuit computes the verifier's Fiat–Shamir hash, it leaves the random-oracle model. How cheap can a single level of aggregation be without it?

We let each wallet proof leave 128 bytes on chain, from which validators derive its challenges themselves. What remains of verifying it is a fixed list of Keccak calls and some algebra, and an aggregator proves all of that for a whole batch at once. For 1,024 proofs of a small statement, on 12-round Keccak, this takes about a millisecond per proof on one core. Knowledge soundness becomes a theorem, for classical attackers in the random-oracle model, though a lossy one. Counted to where its bound reaches 1/2, it gives about 53 bits from the collision resistance of a 256-bit hash, or 107 under an assumption about multicollisions.

## The idea

Our wallet proofs have the shape of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The wallet lays out its witness as a table, encodes each row with a Reed–Solomon code, and commits to the columns in a Merkle tree. It answers three challenges with messages in the clear, and a fourth challenge picks 14 or 16 columns to open. The tree and the three messages have a 32-byte digest each. These four digests are the proof's *stub*, and the rest is its *body*.

A verifier uses hashing for two different jobs. It derives the challenges from the statement and the stub, and for that it needs a random oracle. Then it checks the body against the stub and the challenges, and there the hash need only be binding. We give the first job, which is cheap, to the validators. The aggregator takes the second, and publishes one *batch proof* that it knows a valid body for every stub. So no circuit ever evaluates the oracle. [The logged design](../systems/logged-design.md) builds a ledger on this division of work.

The aggregator's job is also very regular. Checking a body takes the same sequence of Keccak calls for every wallet, 626 of them in our first parameter set, with constraints of degree at most two on their inputs and outputs. The aggregator commits only to the inputs. A sumcheck over the wallet index reduces everyone's constraints to one linear claim about inputs and outputs. Further sumchecks carry the claim about the outputs back through Keccak, a round at a time, until it too concerns the committed inputs (Section E).

The aggregator pays by the call, so we want short bodies. We pack 16 witness bits into each code symbol, which raises a difficulty: Keccak's constraints are about single bits, and multiplying a symbol by a field element scrambles its bits. Adding symbols does not, and we give two wallet proofs that build on this. The *state proof* (Section C) commits to each Keccak state as a row, and gets the effect of 128-bit random weights by sending 128 plain sums of rows. The *row proof* (Section D) multiplies rows by polynomials with binary coefficients. That only shifts and adds, and it lets a single combination of rows carry all 128 bits of each weight.

## What is proved

All the theorems are for classical attackers, with the challenge hash modeled as a random oracle. Their proofs are on paper, and Lean proves much of the algebra under them (Section H).

- **Knowledge soundness (Theorem F1).** Even if the wallets and the aggregator collude, an extractor finds a witness for every proof in an accepted batch, unless its statement and first digest come from the zero-knowledge simulator.
- **Zero knowledge (Theorem F2).** A wallet proof reveals only its statement, even to the aggregator. This needs uniform fresh bytes at the wallet, a keyed Keccak sponge that is a pseudorandom function and, for the state proof, collision resistance.
- **Robustness (Theorem F3).** The proofs that the aggregator admits can be batched, except with probability $2^{-127}$ per submission, if an attacker learns only which proofs were admitted.

The loss in the first theorem comes from rewinding. The batch proof computes the hash of the wallets' Merkle trees, so that hash is a concrete function, and an extractor cannot read a committed table from a log of oracle queries. It sees the few opened columns, and must rerun the attacker to see more. An attacker with time $T$ and $Q$ queries might return to the same commitment only once in $Q$ reruns, so the reduction takes time proportional to $QT$. This puts a term of about

```math
\frac{16K\ell\cdot QT}{W}
```

in the bound. Here $\ell$ is the number of columns, $K$ is the number of inputs that we allow an attacker to know for one digest of a stub, and $W$ is the work needed to find more of them, or a collision elsewhere.

The 12-round state proof has $K=1$, $\ell=2^{14}$ and $W=2^{126.5}$, which follows from the published security claim for its hash. At $Q=T$ the term reaches 1/2 near $T=2^{53.7}$, and we say that the bound gives 53.7 bits. This is what the proof guarantees, and not the cost of an attack.

The row proof nearly doubles that figure, with the same 128 bytes on chain. Its hashes have 64 bytes, and are cut to 32 only in the stub. An attacker who finds two inputs for such a digest gains little, since that amounts to two tries at the challenge. So we allow $K=15$, at a factor of 15 in the soundness error, and ask only that 16 inputs be hard to find. This is multicollision resistance, as studied by [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488). Section G assumes $W=2^{241.5}$ for it, a level that we derive from the published claim, and the whole bound then gives 107.2 bits. From collision resistance alone, the row proof gets 52.7.

## What it costs

We built a prototype for each wallet proof, from wallet to validator. The state proof runs on a *spend statement*, part of a payment with two inputs and two outputs, in 43 Keccak calls. The row proof runs on a *path statement*, a Merkle path of 52 calls. Twelve-round Keccak is the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)), and 24 rounds is that of SHAKE.

The table is for batches of 1,024 distinct, valid proofs. The times are [measured](../../code/recursion/cross-prover-batching/timings.out) on one core of a Xeon 8488C, with the prototypes of [the state proof](../../code/recursion/cross-prover-batching/) and [the row proof](../../code/recursion/cross-prover-batching/row/). [We compute](../../code/recursion/cross-prover-batching/bits.py) the bits for the protocol as specified here.

| | State proof | State proof | Row proof | Row proof |
|-|-|-|-|-|
| Keccak rounds in the statement | 12 | 24 | 12 | 12 |
| Keccak rounds in the proof's hash | 12 | 24 | 12 | 24 |
| Wallet's time, ms | 19 | 116 | 40 | 56 |
| Wallet's upload, kB | 98 | 117 | 43 | 43 |
| **Aggregator's time per proof, ms** | **1.03** | **1.96** | **0.81** | **1.31** |
| Batch proof, kB | 657 | 807 | 609 | 747 |
| Stub + share of the batch proof, bytes | 128 + 642 | 128 + 788 | 128 + 595 | 128 + 730 |
| Validator's time per proof, µs | 15 | 20 | 43 | 46 |
| Checking the wallet proof directly, µs | 80 | 118 | 128 | 143 |
| Knowledge soundness, bits | 53.7 | 52.8 | 107.2 | 107.2 |
| The same, from collision resistance alone | 53.7 | 52.8 | 52.7 | 52.7 |
| Wallet proof's weakest round after grinding, bits per round | 128.5 | 128.9 | 115.3 | 115.3 |

The aggregator's time is the gain. On other statements, plain recursion takes [126 ms per proof](registered-escrow-leaves.md) on a Xeon 8375C. Our [wide recursive prover](../short-proofs/wide-aggregation-level.md) reaches a final proof, one that cannot be merged again, at 10–14 ms per wallet proof, as a sum of measured parts (Section 5 there).

The on-chain bytes are the price. Stub and share come to 0.7–0.9 kB per proof, before the statement or any signature, where that plain recursion leaves 51–178 bytes. By [our count](../../code/shared/tachyon-sizes/), a payment's share of the proof of a full Tachyon block is 20 bytes, and a whole merged payment takes 0.77 kB.

Smaller batches cost more bytes per proof. With 256 proofs and 12 rounds, the state proof takes 1.08 ms to aggregate and 2.5 kB on chain, and the row proof 0.86 ms and 2.3 kB. Batches are padded to a power of 2, which can double the cost. At 1,024 proofs the aggregator needs 0.9–1.5 GB of memory. Its time includes testing the submissions. It drops those that fail, and at 12 rounds each of them costs up to about 0.5 ms for the state proof and 0.3 ms for the row proof.

## Where it stops

**There is one level.** A batch proof cannot be merged with another, and no proof can be *lifted*, that is, moved to a newer state of the ledger. Validators work in proportion to the total length of the statements. The batch proof is long, though [a second proof can shorten it](../short-proofs/short-batch-proof.md).

**The millisecond needs a small statement.** Even the spend statement neither checks spend authority (that the owner approved the payment) nor binds a transaction hash. Section H describes both statements, estimates the cost of larger ones, and lists where the prototypes depart from the specification.

**The 107 bits do not carry over to a ledger with 256-bit hashes.** To turn a forged payment into a collision in, say, the tree of note commitments, a reduction must first extract the witness, and so it pays for the rewinding too. With such a hash inside the statement, the bound gives 53.2 and 52.3 bits for the two state proofs and 52.2 for the row proof.

**The bounds are classical, and these digests would limit a quantum one.** By [Liu and Zhandry](https://eprint.iacr.org/2018/1096), up to constant factors, a collision of 256-bit values takes $2^{85.3}$ quantum queries and a 16-way collision $2^{128}$. A quantum bound with the same term $16K\ell\cdot QT/W$ [could therefore give](../../code/recursion/cross-prover-batching/limits.py) at most about 33 bits for the 12-round state proof, and 52 for the row proof at $K=15$. Counted at $1/\sqrt{\varepsilon}$ queries, as in [our profiles](../../conventions.md#profiles-p1-and-p2), a quantum search for a lucky challenge takes about $2^{64}$ at the state proof's round errors and $2^{58}$ at the row proof's.

**Honest parties are rewound with the attacker.** The extractor may rerun them $2^{16}Q$ times or more. So the theorem does not cover a signer outside the proof whose keys are one-time, stateful or limited in their number of uses. Spend authority has to be proved inside the statement, or come from a signer that can be rerun without limit.

The honest parties' work also counts in $T$ and $Q$. [Counting](../../code/recursion/cross-prover-batching/limits.py) only hashing, a 12-round state proof takes about $2^{18.7}$ calls and queries, of which $2^{17}$ are queries for grinding. Ten years at ten proofs per second bring the term $16K\ell QT/W$ to about $2^{-9.6}$ before the attacker does anything, and fifty years at 100 per second bring it above 1. Part of this is an overcount. The proof of Theorem B uses $Q2^{-b_i}$ only to bound the expected number of fork states in round $i$, and an honest proof adds about one to each round. So there $Q$ need count only the queries that the attacker makes, or causes by its submissions, if we add one state for each honest proof. The heavier load alone then brings the term to about $2^{-15}$. Its $2^{55.9}$ units of time are still rerun, so it leaves 51.5 bits in place of 53.7, and 47.6 in place of 52.8 at 24 rounds. The 107 bits are not affected.

## Related work

This page specializes our general treatment of [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md). Keeping the oracle out of the aggregate is familiar from signatures, in the work of [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) on Schnorr, [Aardal et al.](https://eprint.iacr.org/2024/311) on Falcon, and [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) on XMSS. [Chen's](https://eprint.iacr.org/2025/1905) Symphony does it for lattice folding. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) aggregate one-time hash-based signatures in one STARK, where the signatures are only witnesses. Rewinding arguments for committed proofs are developed by [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), [the same authors with Yogev](https://eprint.iacr.org/2024/1434), [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902), and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209).

The wallet proofs are relatives of Feneuil and Rivain's [threshold computation in the head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085). Their [CAPSS](https://eprint.iacr.org/2025/061), like Loquat by [Zhang et al.](https://eprint.iacr.org/2024/868), makes signatures from proofs that are cheap to verify inside another proof. Proofs about packed bits are studied by [Gvili, Scheffler and Varia](https://eprint.iacr.org/2021/121), [Cascudo and Giunta](https://eprint.iacr.org/2021/694), Diamond and Posen ([2023](https://eprint.iacr.org/2023/1784), [2024](https://eprint.iacr.org/2024/504)), [Diamond](https://eprint.iacr.org/2025/1015) and [Abdugafarov et al.](https://eprint.iacr.org/2026/855)

The batch proof binds the wallet index first, as [Kothapalli and Setty](https://eprint.iacr.org/2024/1606) bind the index of an instance. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) already prove many parallel hash calls by GKR, for MiMC, under a commitment to their inputs and outputs. Our batch proof treats Keccak in layers like Keccacheck, by [Kostrzewa et al.](https://eprint.iacr.org/2025/1764), and opens its commitment like [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Another hash-based route to cheap aggregation is the accumulation of [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

## A. Model and games

There are two hashes. The first, $G$, is a random oracle, which wallets, aggregators and validators evaluate on bytes that they hold, under a different tag for each role. No proved relation evaluates it. The prototypes use BLAKE3 in its place. The second, $h$, is a concrete sponge on a Keccak permutation $p$. A *query* is a use of $G$, and a *call* is one evaluation of $p$.

Throughout, $F=\mathrm{GF}(2^{128})$, $q=|F|$, $B=\mathrm{GF}(2^{16})\subset F$ and $\mathrm{eq}(r,e)=\prod_i(1+r_i+e_i)$. A section may give other letters a local meaning; in Sections C and D, for instance, $Q$ is a quotient polynomial.

A search problem has *work factor* $W$ if the algorithms that we build below, running in expected time $t$, solve it with probability at most $t/W$. If the problem has no input, solutions can be checked and no algorithm of strict time $W'$ succeeds with probability $1/2$, we may take $W=W'/2$. Indeed, repeating an algorithm with success rate $a$ until it succeeds takes expected time $t/a$, if $t$ includes the check, so Markov's inequality gives $2t/a>W'$.

### Algorithms

- $\mathrm{Prove}(x,w)$ takes a statement and a witness, and returns a stub and a body.
- $\mathrm{Coins}(x,\mathrm{stub})$ makes four queries and returns the challenges $\rho$. The answer in round $i$ also has $b_i$ *grinding bits*, which must be zero as a small proof of work. The algorithm fails if one is nonzero, or if a challenge fails the protocol's test of validity.
- $\mathrm{Check}(x,\mathrm{stub},\rho,\mathrm{body})$ is the rest of the verifier, and never queries $G$.
- $\mathrm{Agg}$ returns a batch proof $\pi$ for $n$ wallet proofs, and $\mathrm{Ver}$ checks $\pi$ against all the $`(x_i,\mathrm{stub}_i)`$.

The aggregator's test of a submitted proof is called *admission*. Both admission and Ver run Coins on every wallet proof, reject if it fails, and apply the same tests to $x$.

### Games

**Knowledge soundness.** An attacker plays all wallets and aggregators, and outputs any number of batches. Honest parties and the simulator count as part of it, and are rerun with it. The *main line* is the attacker followed, on each output, by Ver and the batch proof's extractor (Theorem E). It also recomputes the hashes of each extracted body, and files the body's symbols in a table, which pays for the bookkeeping of Section B. Its time is at most $T$, and its queries total at most $Q$, counted in the 64-byte blocks that $G$ reads (below). An extractor outputs a correctly distributed run of the main line. It fails if it has no witness for some accepted wallet proof whose first query was not programmed by the simulator.

We make the main line ask its queries in order. Before the query for a round of a wallet proof, it asks those of the earlier rounds. Before the first query of a batch proof, which is at least $2n$ blocks long, it asks the $4n$ queries of the stubs. It skips those that it has asked before. We take $G$ to read its input block by block, at one unit of time for each. A query reads at least its last block, and does not read again the blocks before it that begin an earlier query. So queries that extend one another share their work, and $Q\le T$. The added queries for a stub then read $x$ once and at most four more blocks. That is at most three times the blocks that determine them, in the query that causes them, and each of those blocks is charged only once. So the time is at most $4T$, and each round still has at most $Q$ queries.

**Zero knowledge.** A distinguisher queries $G$ and submits $n_s$ pairs $(x,w)$ in the relation, adaptively. It gets either real wallet proofs or those of a simulator, which sees only $x$ and may program $G$ at points that are still undefined. It may know the wallets' seed keys (below), in which case the $\delta$ of Section F is for the expansion keyed by the fresh bytes alone.

**Robustness.** An attacker submits wallet proofs adaptively. Of each test it learns only whether the proof was admitted, and not the time taken or the value that failed. It wins if an honest proof is refused, or if the admitted set fails to aggregate. The game ends at the first win, so an aggregator whose batch fails must draw any secret values afresh.

### The interactive proofs

Both wallet proofs start from a public-coin interactive oracle proof (IOP) with four rounds. The prover's first message $\Pi_1$ is an oracle of $\ell$ symbols, the columns. Some may be *erased*, and the verifier rejects if it reads one of those. The messages $\Pi_2,\Pi_3,\Pi_4$ are read in full, and the challenge $\rho_i$ follows $\Pi_i$.

We need a prover without a witness to be stuck unless one challenge is lucky. Precisely, the IOP has *two-message round-by-round knowledge* with *round errors* $\varepsilon_1,\ldots,\varepsilon_4$ if there is a deterministic decoder $E(x,\Pi_1,\rho_1,\Pi_2)$, of time $t_E$, and the transcript after each round can be labeled *doomed* or *alive* so that:

- the empty transcript is doomed, and a doomed full transcript is rejected;
- for every $\Pi_1$, the transcript is alive after round 1 with probability at most $\varepsilon_1$ over $\rho_1$;
- for $i\ge 2$, every doomed transcript of $i-1$ rounds and every $\Pi_i$, if $E$ returns no witness, then the transcript is alive after round $i$ with probability at most $\varepsilon_i$ over $\rho_i$.

### From an IOP to a stub and a body

Each symbol is hashed with a 32-byte salt, as $`h(\mathrm{salt}_{32}\Vert\cdot)`$, to make a leaf in a tree of fixed shape. Round $i$ has a 32-byte digest $d_i$, and the stub is $(d_1,\ldots,d_4)$. The query $(\mathrm{id},x,d_1,\ldots,d_i)$ returns the round's grinding bits and $\rho_i$. The prover takes the least nonce $\nu_i$ that gives zero grinding bits and a valid challenge, with $b_1=0$. The string id is a 32-byte hash of the relation, all parameters, this nonce rule and the validity tests.

In the state proof, $h$ is TurboSHAKE128 or SHAKE128, with 32-byte outputs and a tag for each role as a suffix. The columns are divided into equal *strata*, one for each opening, and each stratum has its own tree. The digests are $d_1=h(\text{stratum roots})$ and $d_i=h(\Pi_i\Vert\nu_i)$ for $i\ge 2$. The pair $(\mathrm{id},x)$ enters the queries as $G(\mathrm{id},x)$.

In the row proof, $h$ is TurboSHAKE256 or SHAKE256, with 64-byte outputs and a one-byte suffix for each role. Let $`\mathrm{rt}_1`$ be the root of the tree, and $`\mathrm{rt}_i=h(\Pi_i)`$ for $i\ge 2$. The prover draws a 32-byte key and computes the chain

```math
c_0=\mathrm{key}_{32}\Vert\mathrm{id},\qquad c_i=h(c_{i-1}\Vert\mathrm{rt}_i\Vert\nu_i).
```

Nonces have 6 bytes, so each link is one call. The digest $d_i$ is the first half of $c_i$.

All of the prover's randomness (salts, key, unconstrained parts of the witness, and the tails and masks defined below) is the output of an extendable-output function on a secret seed key, 32 fresh bytes, a *prover tag*, id, $x$ and $w$. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study this kind of hedging for signatures. The prover tag is a 32-byte name for the prover's program: its order of draws, its expansion of the witness, its filling of the tree and its grinding. It is not part of id and is never sent; Section F shows why it is needed. Everything after the draw is deterministic. The prover refuses an invalid $w$, and runs Check before it sends a proof.

## B. Extracting a witness by rewinding

From a batch proof we can extract bodies, but a body opens only a few columns. To see more, we rewind the attacker to the query that holds $d_1$ and rerun it with fresh answers. Each successful rerun opens a few columns under the same digest, and we paste them together. The reruns cannot keep showing new columns, since there are only $\ell$. Once they mostly stay among the known ones, those columns, with the rest erased, make an oracle that convinces the IOP's verifier, and $E$ decodes a witness from it. This can go wrong in two ways: the attacker wins by a lucky challenge, or it opens one digest in too many ways.

We start with the second. The *tuple* of a body at round $i$ is what lies directly under its first $i$ digests. For the state proof, where $K=1$, it is the list of inputs of $d_1,\ldots,d_i$. For the row proof, where $K$ is any positive integer, it is $`(c_0,\mathrm{rt}_1,\nu_1,\ldots,\mathrm{rt}_i,\nu_i)`$. A *pair* is a tuple with a position of $\Pi_i$ that the verifier reads. There are $\ell_1=\ell$ positions in round 1, and a later message counts as one symbol, so $\ell_i=1$. For a list of accepted bodies under one round-$`i`$ query, Coll is the event that it shows more than $K$ tuples, or two symbols at one pair.

**Lemma 1 (inconsistent bodies).** Coll yields a collision of $h$, or $K+1$ distinct one-call inputs whose outputs share their first 32 bytes.

*Proof.* Given two symbols at one pair, walk both paths from the common root to the first node with equal values and different inputs. Two tuples of the state proof differ in the input of some $d_j$. Given $K+1$ tuples of the row proof, either the inputs of the last link are distinct, or two of them agree. In that case walk both chains back to an equal $c_j$ with different inputs. ∎

### The extractor

A *fork state* $s$ of round $i$ is a history of the main line that ends at a fresh round-$`i`$ query, with its grinding bits drawn as zero and its challenge not yet drawn. Let $V(s)$ be the event that a run passes through $s$. Over the states of round $i$, we have $\sum_s\Pr V(s)\le Q2^{-b_i}$. Since Ver runs Coins and queries come in order, the four queries of an accepted, unsimulated stub are at fork states. An invalid challenge is rejected, so it makes no transcript alive.

Each full history designates at most one accepted stub for each first query, either with a body that Check accepts or with none. Let $\bar{n}$ be the expected number of designated stubs. One for each query is enough, because the query fixes the statement $x$. For the state proof, whose query holds an image of $x$, the proof of Theorem F1 gives the rule.

A run from $s$ is *useful*, an event $U(s)$, if the designated stub contains the query at $s$ and has a body. Put $P(s)=\Pr[U(s)\mid V(s)]$. A *sample* at $s$ is drawn by running from $s$ until a run is useful. A *table* is a list of samples. For each tuple it defines a string, which has the first symbol seen at each position and is erased elsewhere.

We need an extractor and two collision finders. Each runs the main line once, and then acts at every *used* state, meaning a round-1 state for which that run was useful.

- Ext draws up to $M_1=4(K\ell+1)$ samples. For each, it runs $E$ on the table's string for the sample's tuple, with the sample's $\rho_1$ and $\Pi_2$, and stops if it gets a witness. Otherwise it adds the sample to the table, and stops on Coll.
- $B_1$ draws $M_1$ samples, and wins on Coll.
- $B_2$ draws one sample. At each of that sample's states in rounds 2 to 4 it draws $M'=24K-1$ more, and wins on Coll.

**Theorem B (extraction by rewinding).** Let the IOP have two-message round-by-round knowledge, and let $B_j$ win with probability $a_j$. Then Ext finds a witness at every used state, except with probability at most

```math
4KQ\sum_i\varepsilon_i2^{-b_i}+\bar{n}e^{-M_1/8}+a_1+8a_2.
```

The expected times of $B_1$ and $B_2$ are $t_1\le 4T(1+M_1Q)$ and $`t_2\le 4T(1+Q+M'Q\sum_{i\ge 2}2^{-b_i})`$, and that of Ext is at most $t_1+M_1Qt_E$.

*Proof.* We follow Proposition 5 of [the general treatment](native-challenge-aggregation.md), with a decoder that reads two messages.

*Later messages repeat.* Take $M'+1$ samples at a state of round $i\ge 2$. Without Coll, at most $K$ of them have a pair that no other has. The samples are exchangeable, so the last has a new pair without Coll with probability at most $K/(M'+1)=1/24$.

*A run with nothing new must be lucky.* Fix a round-1 state $s$ and any table $A_s$ without Coll. Say that a later state $s'$ *continues* $s$ if it has $s$ as a prefix and its query extends the query at $s$. For the analysis, give each such state an independent table of $M'$ samples. Put $`\gamma(s)=K\sum_{s'}\varepsilon_{i(s')}\Pr[V(s')\mid V(s)]`$, where $i(s')$ is the round of $s'$ and the sum runs over $s$ and the states that continue it. Call a run *stale* at a state if adding it to the table there gives neither Coll nor a new pair. Let $Z$ be the event that a run is useful, is stale at all four of its states, and makes $E$ fail.

Each tuple in the table at $s'$ gives a candidate partial transcript, whose $j$-th message is the string for the tuple's prefix in the table at the round-$`j`$ state below $s'$. It is fixed before the challenge at $s'$. In round 1 there are at most $K$ candidates, and each becomes alive with probability at most $\varepsilon_1$. At a later state without Coll, keep those candidates, again at most $K$, that were doomed after the previous round and on which $E$ fails. Each becomes alive with probability at most $\varepsilon_i$. On $Z$, the run's own candidate agrees with every symbol read, so it is accepted, and some round made it alive. Hence $\Pr[Z\mid V(s)]\le\gamma(s)$.

*The loop makes progress.* Let $\beta(s)$ be the probability that a run from $s$ is useful and gives Coll at one of its later states. A sample that neither stops Ext nor adds a pair lies in $Z$, or is counted in $\beta$, or has a new pair without Coll in one of the three later rounds. This has probability at most $(\gamma+\beta)/P+1/8$, which is at most $1/2$ if $\gamma\le P/4$ and $\beta\le P/8$. In that case let $N_j$ be the number of pairs after $j$ samples, and put $Y_j=3^{-N_j}$, or zero once Ext has stopped. Each sample multiplies the expectation of $Y_j$ by at most $2/3$. Since $N_j\le M_1/4$ while the loop runs, it survives all its samples with probability at most $(3^{1/4}\cdot 2/3)^{M_1}\le e^{-M_1/8}$. This gives the second term.

*The other states.* Some used state has $`P<4\gamma`$ with probability at most $\sum_s4\gamma(s)\Pr V(s)$. A query is fresh only once in a history, so each later state continues at most one $s$, and this sum is at most the first term. At a used state with $\beta>P/8$, the finder $B_2$ wins with probability above $1/8$, so such a state occurs with probability at most $8a_2$. And Ext stops on Coll only if $B_1$ wins on the same samples.

*Time.* Drawing $M$ samples at $s$ takes $M/P(s)$ runs in expectation, and is begun with probability $`\Pr V(s)\,P(s)`$. The factors $P(s)$ cancel, and summing over states gives the bounds. ∎

Both IOPs end by opening one column in each stratum, which is at least as good as drawing the columns independently.

**Lemma 2 (strata).** Divide $\ell$ points into $t$ equal strata, and draw one point uniformly from each. All $t$ fall in a given set of size $a$ with probability at most $(a/\ell)^t$.

*Proof.* If the set has $a_j$ points in stratum $j$, the probability is $\prod_j(a_jt/\ell)$, with $\sum_ja_j=a$. Apply the inequality of arithmetic and geometric means. ∎

## C. The state proof

The state proof commits to the Keccak state before every round of every call. All these states obey the same quadratic equations, apart from round constants. So we interpolate each of the 1,600 bits across the states, and show with a single quotient polynomial that the equations hold for all of them.

To test the quotient at a random point, the verifier needs a weighted sum of each bit across the states, with weights in $F$. The bits are packed into symbols of $B$, where they cannot be weighted separately. But suppose that the weights were themselves bits, say $1,0,1$ on three states. Then the sums would be the bits of the first state plus the third, and a sum of codewords can be checked at an opened column. A weight in $F$ is 128 bits, so 128 such sums do the job.

### The relation

Let $`\beta_0,\ldots,\beta_{15}`$ be an $`\mathbb{F}_2`$-basis of $B$, and let $X$ generate $F$ over $`\mathbb{F}_2`$. Write $`\mathrm{bit}_u`$ for the coordinates of $B$ in the basis $\beta_u$, and $`\mathrm{bit}_c`$ for those of $F$ in the basis $X^c$. The elements $X^v$ with $`v<8`$ are a $B$-basis of $F$. The first challenge lies in $F_9=F[Y]/(Y^9+Y+1)$, which is a field because the trinomial is irreducible over $`\mathbb{F}_2`$ and $\gcd(9,128)=1$. Here and in Section D, the $\ell$ columns form $t$ equal strata.

A *word* is a polynomial over $B$ of degree below $D=108+t$, written in a basis $`\mathsf{X}_I`$ with $`\deg\mathsf{X}_I=I`$. Its first $t$ coefficients are a uniform *tail*, which hides the $t$ openings. The other 108 are its *cells*, numbered from 0.

There are $K_1\ge 255$ *state words* $w_j$, one for each call and round. Each has the 1,600 state bits in cells 0 to 99, and a uniform *pad* in cells 100 to 107. There is also an output word for each call, and there are auxiliary words. The index $\mathrm{nx}(j)$ names the next state or, after the last round, the output word.

The calls are wired together in 128 *steps*. Step $s$ names two words $\pi_1(s),\pi_2(s)$, its *operands*. A constraint has a set of steps, an exponent below 128, and an expression $ab+c$, where $a,b,c$ are $F$-affine in $x$ and the cells of the operands. A witness satisfies every Keccak round and, for each step and exponent, makes the expressions of the matching constraints sum to zero. Zero knowledge needs one rule, which keeps the pads out of the constraints:

**(P)** If any constraint reads a cell numbered 100 or more of operand $k$, then $\pi_k$ names no state word.

### The protocol

The prover adds uniform mask words: $\mu_c$ for $`c<128`$; $`\mu'_v,\mu_{1v},\mu_{2v}`$ for $`v<8`$; and 72 test masks. Fix disjoint sets $\mathcal{A},\mathcal{B}\subset B$, the first with a point $\omega_j$ for each state word and the second with a point for each step. Their vanishing polynomials are $Z_A,Z_B$, and their Lagrange bases are $`L_j,L'_s`$.

1. The oracle $\Pi_1$ holds the columns $`(w(\xi))_w`$ of all words, at $\ell$ points $\xi\in B$. The challenge is $a\in F_9$.

2. The prover groups the words 72 at a time into words over $F_9$, namely $W_0$ for the test masks and $W_1,\ldots,W_m$ for the rest. It sends $U=\sum_sa^sW_s$. The challenge is $\tau\in F$.

3. The prover interpolates, with masks, bit $u$ of coefficient $I$ of the states, then the next states, then the operands:

   ```math
   f_{Iu}=\sum_jL_j\,\mathrm{bit}_u(w_j[I])+Z_A\sum_cX^c\,\mathrm{bit}_u(\mu_c[I]),
   ```

   ```math
   o=\sum_jL_jw_{\mathrm{nx}(j)}+Z_A\sum_vX^v\mu'_v,\qquad p_k=\sum_sL'_sw_{\pi_k(s)}+Z_B\sum_vX^v\mu_{kv}.
   ```

   For the rest of this step, indices count cells. Put $`\mathrm{pad}=\sum_{v,u}X^v\beta_uf_{100+v,u}`$. A Keccak round is a linear map $L$, then a quadratic map $\chi$, then a constant, and $`\mathrm{RC}_i`$ interpolates cell $i$ of the constants. The prover sends a polynomial $Q$ of degree at most $K_1$, which should equal

   ```math
   \Psi=\mathrm{pad}+\frac{1}{Z_A}\sum_{i<100}\tau^i\Big(\sum_u\beta_u(\chi Lf)_{iu}+o_i+\mathrm{RC}_i\Big)+\frac{1}{Z_B}\sum_{\mathrm{constraints}}\tau^{\mathrm{exp}}\Big(\sum_{s\in\mathrm{steps}}L'_s\Big)(ab+c)(p_1,p_2,x).
   ```

   The challenge is $z\in F$, which is valid if it lies outside $\mathcal{A}\cup\mathcal{B}$.

4. The prover sends the values $`b[I][u]=f_{Iu}(z)`$, and the words $y=o(z)$, $p_1(z)$ and $p_2(z)$ over $F$. The challenge is one point in each stratum.

The verifier checks that $Q(z)=\Psi(z)$, using the values sent. At each opened point, it checks $U,y,p_1,p_2$ against the same combinations of the column. To check $b$ it transposes the bits. For each $`c<128`$ it forms the word $`y_c=\sum_I\mathsf{X}_I\sum_u\beta_u\mathrm{bit}_c(b[I][u])`$, and compares it at each opened point with the plain sum $`\sum_w\mathrm{bit}_c(\mathrm{wt}_w)\,w`$. Here the weight $\mathrm{wt}$ is $L_j(z)$ on $w_j$, $Z_A(z)X^{c'}$ on $`\mu_{c'}`$, and zero on other words.

An honest prover passes. The two numerators vanish on $\mathcal{A}$ and $\mathcal{B}$, so the quotients are polynomials, of degree at most $K_1$ and 255. The checks on $y_c$ hold because $`\mathrm{bit}_c`$ is $`\mathbb{F}_2`$-linear.

### Soundness

So few openings suffice because the code has a very low rate, and because $F_9$ is so large that we can afford a union bound over all sets of $D+1$ columns. At 12 rounds, a prover with no witness and no lucky challenge can pass at no more than $a_0=131$ of the 16,384 columns, so each opening is worth about 7 bits. Say that a tuple of functions *fails* on a set if, on that set, they do not all agree with polynomials of degree below $D$.

**Lemma 3 (failing subsets).** A tuple that fails on a set of $N>D$ points fails on at least $\binom{N-1}{D}$ of its subsets of size $D+1$.

*Proof.* Induct on $N$, the case $N=D+1$ being clear. If removing some point repairs the tuple, then every subset through that point fails. Otherwise each of the $N$ removals leaves at least $\binom{N-2}{D}$ failing subsets. Each subset is counted $N-D-1$ times, and $N\binom{N-2}{D}/(N-D-1)\ge\binom{N-1}{D}$. ∎

**Theorem C1 (soundness of the state proof).** For any $a_0\ge D$, the state proof has two-message round-by-round knowledge, with

```math
\varepsilon_1=\frac{m}{q^9}\binom{\ell}{D+1}\Big/\binom{a_0}{D},\qquad\varepsilon_2=\frac{127}{q},\qquad\varepsilon_3=\frac{2K_1+128}{q},\qquad\varepsilon_4=\Big(\frac{a_0}{\ell}\Big)^t.
```

*Proof.* The points lie in $B$, so a function over $F_9$ fails on a set exactly when its 72 coordinates do. On a failing set of $D+1$ unerased points, the syndromes $\sigma_s$ of the $W_s$ are not all zero. The combination has degree below $D$ there only if $a$ is one of the at most $m$ roots of $\sum_sa^s\sigma_s$. Call $a$ bad if the combination has degree below $D$ on a failing set of more than $a_0$ points. By Lemma 3 the same then holds on at least $\binom{a_0}{D}$ failing sets of size $D+1$, and Markov's inequality gives $\varepsilon_1$.

Suppose that $a$ is not bad, and let $S$ be the set of points where $U$ fits the columns. If $|S|\le a_0$, Lemma 2 applies at the last challenge. Otherwise the columns on $S$ come from one tuple $`W^{*}`$ of words, which $E$ interpolates. Any value of a cell defines 16 bits, so $`W^{*}`$ is a candidate witness.

Suppose that it is not a witness, and let $`\Psi^{*}`$ be the rational function that step 3 defines from it. At some point of $\mathcal{A}$ or $\mathcal{B}$, the residue of $`\Psi^{*}`$ is a nonzero polynomial in $\tau$ of degree at most 127. Up to a nonzero factor, its coefficients are the packed errors $\sum_u\beta_u(\text{bit error})$, or the sums of the constraints. Unless $\tau$ is a root, $`\Psi^{*}`$ has a pole. Then for every $Q$ the polynomial $`Z_AZ_B(Q+\Psi^{*})`$ is nonzero, of degree at most $\max(2K_1+128,K_1+383)=2K_1+128$.

Unless $z$ is one of its roots, the true values fail the identity at $z$, and the prover must send others. The map $`b\mapsto(y_c)_c`$ is a bijection, so one of $y,p_1,p_2,y_c$ differs from the true combination of $`W^{*}`$. That word fits at fewer than $D\le a_0$ points of $S$, and Lemma 2 gives $\varepsilon_4$. ∎

### Zero knowledge

**Theorem C2 (the state proof's view).** Fix valid challenges and a witness. The opened columns, $Q$, and the cells of $U,y,p_1,p_2,b$ are jointly uniform subject to $Q(z)=\Psi(z)$, and the tails of the messages are functions of them. So the view can be sampled without the witness.

*Proof.* We solve for the prover's randomness, one part of the view at a time. Given the earlier steps, each step is a translation.

The cells of $b$ below 100 come from those of $\mu$, since $Z_A(z)\ne 0$. The cells of $y$ and $p_k$ below 100, and any higher cells that constraints read, come from $\mu'$ and $\mu_k$. By (P), no pad has entered so far, and $Q+\mathrm{pad}$ is now fixed.

Write $`m_{vu}=\sum_cX^c\mathrm{bit}_u(\mu_c[100+v])`$. The $K_1$ pads, together with $`\sum X^v\beta_um_{vu}`$, map bijectively to the polynomial $\mathrm{pad}$, so $Q$ is uniform. That leaves the $`m_{vu}`$ uniform on a hyperplane, so the pad cells of $b$ are uniform subject to the identity at $z$.

The remaining cells of $y$, $p_k$ and $U$ come from their masks. The columns come from the tails, since the $t$ points are distinct. Finally, the checks at those points determine the $t$ tail coefficients of each message word. ∎

## D. The row proof

The row proof reads the committed bits as coefficients of binary polynomials, many of which are packed into each row. It reduces the relation to a claim about values of these polynomials at two random points of $F$, and obtains all the values that it needs from three combinations of rows.

For a small case, take $\theta$ in $\mathrm{GF}(4)$, with $\theta^2=\theta+1$. Let rows $\phi_1,\phi_2$ pack binary polynomials $`\phi_{1c},\phi_{2c}`$ in a variable $\mathsf{T}$, and suppose that the verifier wants $`\phi_{1c}(\theta)+\theta^2\phi_{2c}(\theta)`$ for every $c$. Multiplying the second row by the field element $\theta^2$ would mix its polynomials together. Instead the prover sends $\phi_1+(1+\mathsf{T})\phi_2$. The multiplier shifts and adds each packed polynomial separately, and at $\theta$ it has the right value. The verifier checks this one row against the opened columns, unpacks it and evaluates at $\theta$.

### Binary multipliers

In this section $X$ is a variable, and $m$ and $r$ are parameters (256 and 93 in Section G). Put $\mathsf{T}=X^2$, $k=2m$, $f=128$ and $`K_{64}=\mathrm{GF}(2^{64})`$. Let $e_u$ and $\beta_u$ be $`\mathbb{F}_2`$-bases of $B$, and let $`e_u^{*}`$ be the trace-dual basis of $e_u$.

The 32 elements $e_uX^p$ with $`p<2`$ are a basis of $B(X)$ over $`\mathbb{F}_2(\mathsf{T})`$. The coordinates $\phi_c$ of $\phi$, indexed by $c=(p,u)$, are its *components*. So a row of degree below $k$ packs 32 binary polynomials of degree below $m$. The read-out map $\mathrm{rd}$ is $`\mathbb{F}_2(\mathsf{T})`$-linear, and sends $eX^p$ to $\mathrm{Tr}(e)$ if $p=1$ and to 0 if $p=0$. For $\theta\in F$ of degree $f$ over $`\mathbb{F}_2`$, let $`m_{\theta}`$ be its minimal polynomial, and let $`[y]_{\theta}`$ be the binary polynomial of degree below $f$ with value $y$ at $\theta$.

Part (a) of the lemma generalizes the small case, and adds a mask $M$. Part (b) gives each component a weight of its own, and returns only the total.

**Lemma 4 (binary multipliers).** Suppose that no component of $\phi_i,M\in B(X)$ has a pole at $\theta$.

(a) If $`z=\sum_i[y_i]_{\theta}(\mathsf{T})\phi_i+m_{\theta}(\mathsf{T})M`$, then $`z_c(\theta)=\sum_iy_i\phi_{ic}(\theta)`$ for all $c$.

(b) If $`z=\sum_i\big(\sum_cX^{1-p}e_u^{*}[y_{ic}]_{\theta}(\mathsf{T})\big)\phi_i+m_{\theta}(\mathsf{T})M`$, then $`\mathrm{rd}(z)(\theta)=\sum_{i,c}y_{ic}\phi_{ic}(\theta)`$.

*Proof.* An element of $`\mathbb{F}_2(\mathsf{T})`$ acts on the components one by one, and $`m_{\theta}(\theta)=0`$. For (b), the exponent $1-p+p'$ is odd only if $p=p'$, so $`\mathrm{rd}(X^{1-p}e_u^{*}X^{p'}e_{u'})`$ is 1 for $c=c'$ and 0 otherwise. ∎

### The relation

The rows are polynomials $`f_i\in B[X]_{<k}`$, and the bit $w[i,c,j]$ is the coefficient of $\mathsf{T}^j$ in component $c$ of row $i$. In every row but the six masks $N_1,N_2,M_1,M_2,M_3,M'$ below, the two components with $u=15$ are a uniform *tail*, which no gate, glue equation or weight reads. From here on $c$ runs over the other components.

The rows $`l<m_1`$ are called *lanes*. For Keccak, one of our lanes holds the states of four calls just before a round's quadratic map $\chi$. A witness satisfies two kinds of equation:

- A *gate* $g$ requires $A_gB_g+C_g(l,j)=0$ for every lane $l$ and position $`j<m`$. Here $A_g$ and $B_g$ are sums of components at $(l,j)$, while $C_g(l,j)$ is a sum of any bits and a constant bit. Gates are indexed by $g=(o,u)$, in *packs* $o=0,\ldots,n_o-1$ of at most 16 gates each.
- A *glue equation* $`\mathrm{err}_e=0`$ is a sum of bits of the rows, bits of $x$ and a constant bit. These wire the calls to each other and to the statement.

The lanes sit at distinct points $\eta_l\in B$, with Lagrange basis $L_l$ and vanishing polynomial $Z$. With uniform mask rows $N_1,N_2$, the prover interpolates across the lanes and forms a quotient for each pack and position:

```math
W_{cj}^a=\sum_lL_lw[l,c,j]+ZN_1[c,j],\qquad C_{gj}=\sum_lL_lC_g(l,j),\qquad Q_{oj}=\frac{1}{Z}\sum_u\beta_u\big(A_g(W^a)B_g(W^b)+C_{gj}\big),
```

where $W^b$ is $W^a$ with $N_2$ in place of $N_1$. These quotients depend on no challenge, so they can be committed with the witness. Each has $m_Q+1>m_1$ slots for its coefficients, which lie in $B$ and are stored bit by bit in further rows.

There are more masks: uniform rows $M_1,M_2,M_3$, a row $M'$ uniform in $\ker\mathrm{rd}$, and a uniform $`U_0\in K_{64}[X]_{<k+r}`$. Two *pads* $`S_1,S_2\in F[\mathsf{T}]_{<m}`$ are uniform subject to $S_1(0)=0$. Each is stored, in rows with tails, as $\sum_a\epsilon_a\cdot(\text{a component})$, for a fixed basis $\epsilon_a$ of $F$.

### The protocol

The gates are checked as an inner product, which is the constant term of a Laurent polynomial. For instance, $(u_0+u_1Y)(v_0+v_1/Y)$ has constant term $u_0v_0+u_1v_1$. The prover sends the other coefficients, the verifier fills in the claimed constant, and the product is tested at a random point. [Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099), [Eagen and Gabizon](https://eprint.iacr.org/2025/385) and [Zhang](https://eprint.iacr.org/2026/1438) use checks of this kind.

1. The oracle $\Pi_1$ holds the columns of all $w_0$ rows and $U_0$, at $\ell$ points of $B$. The challenge is $`(y_j,\alpha_j)_{0\le j\le r}`$ in $`K_{64}`$, which defines multipliers $`\mathsf{z}_i=\sum_jy_j\alpha_j^{i-1}X^j`$.

2. The prover sends $`\mathsf{g}=U_0+\sum_i\mathsf{z}_if_i`$, of degree below $k+r$. The challenge is $\zeta,\tau,\kappa,\gamma\in F$ and a tuple $\vartheta$ over $F$, all independent.

3. The challenges combine the lanes by $\zeta$, the positions by $\tau$, the packs by $\kappa$ and the glue equations by $\vartheta$. Put $`a_c=\sum_jW_{cj}^a(\zeta)\mathsf{T}^j`$ for the components that some $A_g$ reads, which we number $`0\le c<n_c`$ in the sums weighted by powers of $\gamma$, and define $b_c$ from $W^b$ for those that some $B_g$ reads. Put $\kappa_g=\kappa^{o+1}\beta_u$, and let the $\vartheta(e)$ be distinct nonconstant monomials in $\vartheta$, of degree at most $`d_{\vartheta}`$. Everything but the products $A_gB_g$ is affine in the bits, so we can define a public constant pub and weights $\Omega$ by

   ```math
   \langle\Omega,w\rangle+\mathrm{pub}=\sum_j\tau^j\Big(\sum_g\kappa_gC_{gj}(\zeta)+\sum_o\kappa^{o+1}Z(\zeta)Q_{oj}(\zeta)\Big)+\sum_e\vartheta(e)\mathrm{err}_e.
   ```

   Let $`\Omega_{ic}(Y)`$, of degree below $m$, have the weight of $w[i,c,j]$ as its coefficient $j$. The prover computes

   ```math
   P=\sum_g\kappa_gA_g(a)(\tau Y)\,B_g(b)(1/Y)+Y\sum_c\gamma^{c+1}a_c(\tau Y)+\sum_{i,c}\Omega_{ic}(Y)f_{ic}(1/Y)+S_1(1/Y)+Y^mS_2(1/Y),
   ```

   whose exponents run from $1-m$ to $m$. It sends every coefficient but the constant one, which the verifier sets to pub. The challenge is $\xi\in F$, and we put $\theta_1=\tau\xi$ and $\theta_2=1/\xi$.

4. The prover sends three combinations of rows, each of degree below $k+2f$. The first, $z_1$, follows Lemma 4(a) at $\theta_1$, with weights $L_l(\zeta)$ on the lanes and $Z(\zeta)$ on $N_1$, and mask $M_1$. The second, $z_2$, does the same at $\theta_2$ with $N_2$ and $M_2$. The third, $z_3$, is $M'$ plus the combination of Lemma 4(b) at $\theta_2$ with mask $M_3$. Its weights are $`\Omega_{ic}(\xi)`$, and $\epsilon_a$ and $\xi^m\epsilon_a$ on the components of the two pads. The challenge is one point in each stratum.

The verifier checks $\mathsf{g},z_1,z_2,z_3$ against each opened column. It also checks

```math
P(\xi)=\sum_g\kappa_gA_g\big(z_{1c}(\theta_1)\big)B_g\big(z_{2c}(\theta_2)\big)+\xi\sum_c\gamma^{c+1}z_{1c}(\theta_1)+\mathrm{rd}(z_3)(\theta_2).\qquad\text{(V0)}
```

The challenges are valid if $\tau\ne 0$, $\zeta\notin B$, both $\theta_1$ and $\theta_2$ have degree $f$, and the opened points have degree 16 and no two are conjugate.

For an honest prover, the constant term of $P$ is $\sum\tau^j\kappa_gA_gB_g+\langle\Omega,w\rangle=\mathrm{pub}$, and Lemma 4 gives (V0). The pads and the term in $\gamma$ add nothing to the constant.

### Soundness

The message $\mathsf{g}$ is a *pin*: an early answer that ties the prover to one candidate for its rows. Polynomial multipliers do this at a cost of only $r$ more coefficients, where the state proof needed a huge field. The catch is that the candidate may consist of fractions with a small denominator.

**Fact 1 (the seeded pin).** Let $r\ge 1$ and $`a^{*}\ge k+3r`$. Take any functions $`U_1,\ldots,U_{w_0}`$ into $B$ and $U_0$ into $`K_{64}`$, on the $\ell$ points. The following holds except with probability

```math
\varepsilon_1=\Big(\frac{w_0}{2^{64}}\Big)^{r+1}\binom{\ell}{k+2r+1}\Big/\binom{a^{*}-r-1}{k+r}
```

over the first challenge. Whenever some $\mathsf{g}$ of degree below $k+r$ agrees with $`U_0+\sum_i\mathsf{z}_iU_i`$ on a set $S$ of at least $`a^{*}`$ points, there are polynomials $\Delta\ne 0$ and $P_i$ over $B$, with $\deg\Delta\le r$ and $`\deg P_i<k+r`$, such that $\Delta U_i=P_i$ on $S$ for all $i\ge 1$. The fractions $\phi_i=P_i/\Delta$ are determined by the $U_i$ and $S$.

This is Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md). The next proof uses the term in $\gamma$ to expose a pole in a lane.

**Theorem D1 (soundness of the row proof).** Let $r\ge 1$, $`a^{*}=\max(k+3r,k+2f+r)`$ and $R=16r$. The row proof has two-message round-by-round knowledge, with $\varepsilon_1$ as in Fact 1 and

```math
\varepsilon_2=\frac{\max(R+m_1+n_c+1,\ m_1+m_Q+m+2r+n_o,\ d_{\vartheta})}{q},\qquad\varepsilon_3=\frac{4R+2m+2r+2}{q},\qquad\varepsilon_4=\Big(\frac{a^{*}-1}{\ell}\Big)^t.
```

*Proof.* Apply Fact 1 to the unerased points, and let $S$ be the set where $\mathsf{g}$ fits. If $`|S|<a^{*}`$, Lemma 2 applies. Otherwise $E$ finds the $\phi_i$ by linear algebra. It expands their components as series in $\mathsf{T}$, and reads off coefficients $0$ to $m-1$ as a candidate $`w^{*}`$. Suppose that $`w^{*}`$ is not a witness.

Let $`\mathcal{N}\in\mathbb{F}_2[X]`$ be the product of the 16 conjugates of $\Delta$. Then $\nu=\mathcal{N}(\mathsf{T})=\mathcal{N}(X)^2$ has degree at most $R$ in $\mathsf{T}$, and is a common denominator for all components. Each component has a pole of order at most $r$ at 0, and degree below $m+r$ at infinity. Let $`P^{*}\in F(Y)`$ be the formula for $P$ evaluated on the whole fractions $\phi_i$, plus $`\mathrm{rd}(\phi_{M'})(1/Y)`$.

*The second challenge.* We show that, except with probability $\varepsilon_2$, $`P^{*}`$ is not a Laurent polynomial with constant term pub.

First suppose that a component of a lane or of $N_1$, among those that some $A_g$ reads, has a pole $\alpha\ne 0$. Take the largest order there, with leading coefficients $`s_{lc}`$ and $`s_{Nc}`$. For some $c$ the polynomial $`s_c=\sum_lL_ls_{lc}+Zs_{Nc}`$ is nonzero, and it has degree at most $m_1$. Unless $\tau=0$ or $\nu(\tau/\alpha)=0$, all the factors in $1/Y$ are regular at $Y=\alpha/\tau$. The leading polar coefficient of $`P^{*}`$ there is a nonzero multiple of $\sum_c\gamma^{c+1}s_c(\zeta)$, plus terms free of $\gamma$. So $`P^{*}`$ has a pole there, once we exclude at most $R+1$ values of $\tau$, then $m_1$ of $\zeta$, then $n_c$ of $\gamma$.

Otherwise the $a_c$ are Laurent polynomials, with exponents $`-r\le j<m+r`$. Expand $`P^{*}`$ in $F((1/Y))$, where $\phi(1/Y)$ is the series that $E$ read. The constant term plus pub is

```math
\sum_{o,j}\kappa^{o+1}\tau^j\Psi_{oj}(\zeta)+\tau^{-1}\sum_c\gamma^{c+1}a_{c,-1}(\zeta)+\sum_e\vartheta(e)\mathrm{err}_e,
```

plus a constant that was fixed before the challenge. Here $`a_{c,-1}`$ is the coefficient of $\mathsf{T}^{-1}$ in $a_c$, as a polynomial in $\zeta$. The index $j$ runs over $`-r\le j<m+r`$, and the $`\Psi_{oj}`$ are polynomials of degree at most $m_1+m_Q$. Outside $`0\le j<m`$ they hold only the products $A_gB_g$, and inside it $`\Psi_{oj}(\eta_l)=\sum_u\beta_u(\text{gate error})`$, where the errors are bits. If a gate fails, fix $\gamma$ and $\vartheta$ and multiply by $\tau^r$, which leaves a nonzero polynomial of degree at most $m_1+m_Q+m+2r+n_o$. If a glue equation fails, fix everything but $\vartheta$, which leaves one of degree at most $`d_{\vartheta}`$. The Schwartz–Zippel lemma applies to both.

*The third challenge.* Any $P$ that the prover sends now differs from $`P^{*}`$. Term by term, $`(P+P^{*})\,\nu(\tau Y)\,Y^{R+m+r}\nu(1/Y)`$ is a polynomial of degree at most $2(R+m+r)$, and it is nonzero. We exclude its roots, $\xi=0$, and the at most $2R$ values with $\nu(\theta_1)\nu(\theta_2)=0$.

*The fourth challenge.* The multipliers in step 4 have degree at most $2f$. Suppose that the checks on $z_1,z_2,z_3$ hold at $k+2f+r$ points of $S$. Then each $\Delta z$ equals its combination of the $P_i$ identically, so Lemma 4 applies to the $\phi_i$. Now (V0) says that $`P(\xi)=P^{*}(\xi)`$, which is false. So if (V0) holds, fewer than $`a^{*}`$ points pass, and Lemma 2 gives $\varepsilon_4$. ∎

### Zero knowledge

**Theorem D2 (the row proof's view).** Let $16t\le k$ and $t\le m-f$, and fix valid challenges and a witness. The messages and opened columns are uniform among those that pass the verifier's checks.

*Proof.* Again we solve for the randomness in order. Given the earlier steps, each map is affine and onto. We split rows into a quotient and a remainder on division by $`m_{\theta}(\mathsf{T})`$, which has degree $2f$ in $X$ and no root in $B$.

1. A tail is $`e_{15}`$ times a binary polynomial of degree below $k$. Such polynomials map onto $B^t$ at non-conjugate points of degree 16, so the witness rows open uniformly.
2. The remainder of $N_1$ gives that of $z_1$, since $[Z(\zeta)]$ is a unit. Its quotient has $k-2f\ge t$ coefficients, and gives its openings. The same goes for $N_2$ and $z_2$. The $`Q_{oj}`$ are now fixed.
3. $M_1$ and $M_2$ give the quotients of $z_1$ and $z_2$, and the pads give the sent coefficients of $P$. Tails give the openings of the rows that store the $`Q_{oj}`$ and the pads.
4. Division preserves $\ker\mathrm{rd}$. So the remainder of $M'$ gives that of $z_3$, up to its image under rd, which (V0) fixes. The quotient of $M'$ ranges over a space that contains $`B[\mathsf{T}]_{<m-f}`$, and gives the openings of $M'$.
5. $M_3$ gives the quotient of $z_3$, and $U_0$ gives $\mathsf{g}$.

The checks then determine the openings of $M_1,M_2,M_3$ and $U_0$. ∎

The proof also gives the sampler. Draw $\mathsf{g},P,z_1,z_2$ and the openings of all rows but $M_1,M_2,M_3$ uniformly. Draw $z_3$ uniformly, and add to it the polynomial $eX\,[y]_{\theta_2}(\mathsf{T})$, for a fixed $e$ of trace 1 and the error $y$ of (V0). Then solve the four checks at each point for the remaining openings.

## E. The batch proof

The batch proof shows that Check accepts $n$ bodies, where $n$ is a power of 2. Every Check makes the same calls, so we index them by a wallet $i$ and a call number $c$. The aggregator commits to the table $\mathrm{In}(i,c)$ of 1,600-bit inputs, and $\mathrm{Out}=p(\mathrm{In})$ on these calls by definition. The bodies need no commitment of their own, since the bits that a sponge absorbs between two calls are $\mathrm{In}(c)+\mathrm{Out}(c-1)$.

To *fold* a table is to take a weighted sum along an index. The proof has four stages, each of which hands a claim about a fold to the next:

- The *front end* folds the wallets into one, and leaves a single linear claim about its inputs and outputs.
- The *calls* stage folds that wallet's calls, and leaves one claim about inputs and one about outputs.
- The *layers* carry the claim about outputs back through Keccak, until it is a second claim about inputs.
- The *opening* tests both claims against the commitment.

All four use sumchecks. In a round of degree $d$, the prover supports a claimed sum $v$ with a polynomial $g$ such that $g(0)+g(1)=v$, and a challenge binds one bit of an index. If $v$ is false then $g$ is not the true polynomial, so the round's error is $d/q$. A tilde marks a multilinear extension, and a star marks a true value.

The batch proof's own trees and transcript are hashed with $G$, and each round of challenges has its own query. The first holds a tag, id, $n$, the number of wallets before padding, the layout of calls and constraints, the commitment's parameters and root, and all the $`(x_i,\mathrm{stub}_i)`$.

### The front end

We write Check as a list of constraints on In and Out, which hold exactly when Check accepts the bodies that In spells. The *fixed* constraints are affine in the bits, with the same coefficients for every wallet and constants that the verifier knows. They cover capacities, padding, indices, unused bits, the top nodes of the trees, and the equality of the digests with the stub. We pack their errors 128 to an element of $F$, in a table $\mathcal{E}(i,w)$.

A linear map that is the same for all wallets commutes with the fold over $i$, so the fixed constraints can be checked once, on the folded wallet and the folded constants. The other constraints have weights that the verifier computes from $(x_i,\rho_i)$, and these need a sumcheck. The transcript starts doomed if some constraint fails. Later it is doomed if a running claim or a sent value is false, or if the fold of $\mathcal{E}$ so far is nonzero and has not yet joined the claim.

**For the state proof,** the challenges weight the other constraints of wallet $i$ by distinct monomials. The identity at $z$ gets $\gamma_i$. At the opened point $\xi_j$, the check of $y_c$ gets $\gamma_i\lambda_j\varrho_c$, and the checks over $F$ get $`\gamma_i\lambda_j\lambda'_k`$. At each node of a Merkle path, the child that the wallet's challenge selects must equal the digest below it. Each 128-bit half of this equation gets $\gamma_i\nu$, with its own $\nu$.

The 128 checks of the $y_c$ then merge into one, through the $`\mathbb{F}_2`$-linear map $`\Phi=\sum_c\varrho_c\mathrm{bit}_c`$, and the weighted sum for wallet $i$ takes the form

```math
\langle A_i,B_i\rangle+\sum_gT_{ig}P_g(\mathrm{val}_i,x_i).
```

The verifier computes $A_i$ and the $`T_{ig}`$. The $P_g$ are fixed quadratic maps, and $`\mathrm{val}_i`$ lists the 2,044 elements of the body that they read. Both $B_i$ and $`\mathrm{val}_i`$ are $`\mathbb{F}_2`$-linear maps of the bits that depend only on the batch proof's challenges. Typical entries of $B_i$ are $\sum_j\lambda_jw(\xi_j)$ and $\sum_u\beta_u\Phi(b[I][u])$.

A cubic sumcheck, for the claim that the total is zero, binds $i$ to a point $r$ and ends in a value $v$. The prover sends $\widehat{\mathrm{val}}$, which should be the fold of val. Independent challenges $\alpha_k,\lambda_w$ then merge everything into one claim, with all extensions taken at $r$:

```math
v+\sum_g\tilde{T}_gP_g(\widehat{\mathrm{val}},\tilde{x})+\sum_k\alpha_k\widehat{\mathrm{val}}_k=\langle\tilde{A},\tilde{B}\rangle+\sum_k\alpha_k\widetilde{\mathrm{val}}_k+\sum_w\lambda_w\tilde{\mathcal{E}}(r,w).
```

**For the row proof,** the errors of the four checks at an opened point lie in $`K_{64},B,B,B`$. They pack into one element of $F$, by a fixed $B$-basis that extends one of $`K_{64}`$. The challenges weight the wallets by $\mathrm{eq}(r_0,i)$ and the constraints by distinct monomials, for a total degree of $d_0$. The prover sends $v_2$, the part of the weighted sum that comes from the products in (V0). We count the terms in $\gamma$ among them, as products with 1. A cubic sumcheck over wallets and products reduces $v_2$ to two sent values, which are checked against its end.

These two values and the linear part of the sum all have the form $`\sum_{i,e}\mathrm{Wt}(i,e)\mathrm{Dt}(i,e)`$. The verifier computes Wt, from powers of $\theta_1,\theta_2$, multipliers and path selectors, and Dt consists of linear maps of the bits that are the same for all wallets. A challenge merges the three claims, a quadratic sumcheck binds $(i,e)$, and the final $\widetilde{\mathrm{Dt}}$ is sent and checked. The fixed constraints, folded at this sumcheck's point $r$ for $i$, then join under distinct monomials of degree at most $d_1$.

**Lemma 5 (the front end).** If some constraint fails then, up to its round errors, each front end leaves a false claim $`v=\langle U_{\mathrm{in}},S_{\mathrm{in}}\rangle+\langle U_{\mathrm{out}},S_{\mathrm{out}}\rangle`$. Here $`S_{\mathrm{in}}`$ and $`S_{\mathrm{out}}`$ are the bits of In and Out, folded with weights $\mathrm{eq}(r,i)$, and the verifier knows $`U_{\mathrm{in}}`$ and $`U_{\mathrm{out}}`$. In units of $1/q$, the errors for the state proof are 3, then 3 per round, then 1. For the row proof they are $d_0$, then 3 per round, then 2, then 2 per round, then $d_1$.

*Proof.* If $\mathcal{E}\ne 0$, binding one bit of $i$ makes its fold vanish for at most one value. Otherwise the weighted sum of the constraints is a nonzero polynomial in the challenges. The summand built from the extensions has the stated degree, and its sum over the cube is that weighted sum.

For the state proof, the error of the merged claim is $e_0+\sum\alpha_k\delta_k+\sum\lambda_w\tilde{\mathcal{E}}(r,w)$, where the $\delta_k$ are the errors of the sent values. The term $e_0$ is fixed before these challenges, and is nonzero if all the other coefficients vanish. For the row proof, a false sum makes $v_2$ or the linear part false, and a false claim can pass the check at a sumcheck's end only with a false sent value. In both cases what remains are linear maps that commute with the fold over $i$. ∎

### The calls

A quadratic sumcheck binds $c$. The prover sends $s_1\in F^{1600}$, the fold of In over wallets and calls. This leaves a claim $h_0=\langle U,S\rangle$ about the fold $S$ of Out.

The 1,600 weights in $U$ are arbitrary. The layers want them to be powers of one element, so that the prover can treat 128 bits as a binary polynomial and weight them with one carry-less product. A Keccak state has 25 lanes of 64 bits, on which $\chi$ acts in sets of five, and we split each five into groups of two, two and one. A position in the state is then $x=(o,\beta)$, where $o$ is the group, and $\beta$ is $z$ or $64+z$ for bit $z$ of its first or second lane. Read each group of $U$ and $S$ as the coefficients of a polynomial.

In the *Laurent step*, the prover sends the coefficients $h_k$, for $`0<|k|\le 127`$, of $\sum_oU_o(1/\mathsf{T})S_o(\mathsf{T})$, and the verifier fills in the constant term $h_0$. The value at a challenge $\theta\ne 0$ is a new claim about $S$, with weights $\kappa_o\theta^{\beta}$, where $\kappa_o=U_o(1/\theta)$. If $h_0$ is false, the new claim is true for at most 254 values of $\theta$.

So the errors of this stage are $2/q$ for each round of the sumcheck, and $254/q$. A false claim at the end of the sumcheck makes $s_1$ or $h_0$ false.

### The layers

We walk back through Keccak without committing to any intermediate state, as in the GKR protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396). An ordinary sumcheck would be working on 128-bit elements as soon as it had bound one bit of the index. Instead we put the same bit of four calls in a byte, and interpolate 128 such bytes by a polynomial, so that a single challenge binds 512 calls. [The batch Keccak prover](../short-proofs/batch-keccak-prover.md) gives the fast algorithms.

The bytes are elements of $\mathbb{G}=\mathrm{GF}(256)$, with trace Tr, and one product of bytes computes four products of bits.

**Fact 2 (four bits in a byte).** There are $`v_{\iota},\lambda_{\iota}\in\mathbb{G}`$, for $`\iota<4`$, such that $`\sum v_{\iota}=1`$ and the map $`\varphi(a)=\sum a_{\iota}v_{\iota}`$ on $`\mathbb{F}_2^4`$ satisfies $`\mathrm{Tr}\big(\lambda_{\iota}(\varphi(a)\varphi(b)+\varphi(c))\big)=a_{\iota}b_{\iota}+c_{\iota}`$.

This is Lemma 1 of [the wide batch prover](verifier-trace-batch-prover.md), and an instance of the reverse multiplication-friendly embeddings of [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429).

Index all the calls of the batch by $(\iota,d,e)$, with $`\iota<4`$ and $`d<128`$, so that $e$ names a *tile* of 512 calls. Let a round take the state $S$ to $S'=\chi(LS)+\mathrm{RC}$. A layer starts from a claim

```math
v=\sum_{\iota,d,e,x}\tau_{\iota}\,\omega_d\,\mathsf{W}_{e,x}\,S'(\iota,d,e;x),\qquad\mathsf{W}_{e,x}=\mathrm{eq}(r,e)\,\kappa_o\theta^{\beta},
```

with $`\sum\tau_{\iota}=\sum\omega_d=1`$, and ends in a claim of the same form about $S$. For the last round of Keccak, $\tau$, $\omega$ and $\mathrm{eq}(r,\cdot)$ are the factors of the weights that folded the wallets and calls.

To fill whole tiles, each wallet's calls are padded, for instance from 626 to 640, and the front end gives this padding zero weight. *Absent* tiles, which only fill the index out to a power of 2, are not committed, and are taken as the zero state in every round, output included, without RC. This is consistent, since $\chi(0)=0$.

We interpolate on the 128 bytes $\delta_d$ of trace zero. They are the set $\mathcal{D}$ of roots of $`\mathsf{s}=\sum_{i<8}Z^{2^i}`$. Since $\mathsf{s}'=1$, their Lagrange polynomials are the monic $L_d=\mathsf{s}/(Z+\delta_d)$, and so the sum of any $H$ over $\mathcal{D}$ is the coefficient of $Z^{127}$ in $H\bmod\mathsf{s}$. Put

```math
\mathsf{A}_{e,x}=\sum_dL_d\,\varphi\big((LS)(\cdot,d,e;x)\big),\qquad\mathsf{P}_{e,x}=\chi_x(\mathsf{A}_e).
```

The output bits are traces of multiples of the $\mathsf{P}(\delta_d)$. A trace is not $F$-linear, so it cannot be taken outside the weighted sum. But it is a sum of eight conjugates, and in each the conjugation can be moved onto the weights. So for $`j<8`$ put

```math
\mathsf{M}_j=\sum_{e,x}\mathsf{W}_{e,x}^{2^j}\mathsf{P}_{e,x},\qquad\omega^{(j)}=\sum_d\omega_d^{2^j}L_d,\qquad c_j=\sum_{\iota}\tau_{\iota}^{2^j}\lambda_{\iota}.
```

The verifier removes the contribution of RC, over the tiles that are present, from $v$, and the layer runs as follows.

1. The prover sends $`y_j=c_j\sum_d\omega_d^{2^j}\mathsf{M}_j(\delta_d)`$, subject to $\sum_jy_j^{2^{7-j}}=v^{128}$. The challenge is $\gamma$.
2. It sends $`H=\sum_j\gamma^jc_j\omega^{(j)}\mathsf{M}_j`$, of degree at most 381, subject to $`\sum_{\mathcal{D}}H=\sum_j\gamma^jy_j`$. The challenge is $\mathsf{y}$.
3. A cubic sumcheck for $`H(\mathsf{y})=\sum_{e,x}\big(\sum_j\gamma^jc_j\omega^{(j)}(\mathsf{y})\mathsf{W}_{e,x}^{2^j}\big)\mathsf{P}_{e,x}(\mathsf{y})`$ binds the bits of $e$ and $z$ to $(\rho_e,\rho_z)$.
4. The prover sends the 25 folded lanes $b_l$ of $\mathsf{A}(\mathsf{y})$, and the verifier checks the end of the sumcheck through $\chi$. A challenge $\alpha$ gives the claim $h_0=\sum\alpha^lb_l$ about the fold of $S$, with weights $U=L^{\top}(\alpha^l\mathrm{eq}(\rho_z,\cdot))$.
5. A Laurent step restores the form of the claim, with $`(v_{\iota},L_d(\mathsf{y}),\rho_e)`$ as the new $`(\tau_{\iota},\omega_d,r)`$. At the first round of Keccak, the prover instead sends the fold $s_2\in F^{1600}$, and the verifier checks that $\langle U,s_2\rangle=h_0$.

**Lemma 6 (a layer).** A layer keeps true claims true and, up to its round errors, false claims false. In units of $1/q$, the errors of its five steps are 7, 381, 3 per round, 24 and 254.

*Proof.* Each $\mathsf{A}(\delta_d)$ is $\varphi$ of four bits, and $\varphi(1,1,1,1)=1$, so $`\mathrm{Tr}(\lambda_{\iota}\mathsf{P}(\delta_d))`$ is the output bit. Squaring is additive, so

```math
\sum_j(y_j^{*})^{2^{7-j}}=\sum(\tau_{\iota}\omega_d\mathsf{W})^{128}\sum_j\big(\lambda_{\iota}\mathsf{P}(\delta_d)\big)^{2^{7-j}}=(v^{*})^{128}.
```

A false $v$ therefore forces $`y\ne y^{*}`$, and all but 7 values of $\gamma$ keep the difference. Since $`\sum_{\mathcal{D}}H^{*}=\sum\gamma^jy_j^{*}`$, we then have $`H\ne H^{*}`$, and both have degree at most $127+254$. Each $\mathsf{W}^{2^j}$ is a tensor over the bits of $e$ and $z$, and $\chi$ preserves $z$. So the summand of step 3 is a multilinear weight times $\chi$ of multilinear tables, and is cubic.

The true lanes give the true end of the sumcheck, so $`b\ne b^{*}`$, and all but 24 values of $\alpha$ keep the difference. Finally $L$ acts only on $x$, so $`\sum\alpha^lb_l^{*}=\langle U,\hat{S}\rangle`$ for the fold $`\hat{S}=\sum v_{\iota}L_d(\mathsf{y})\mathrm{eq}(\rho_e,e)S`$. ∎

### The opening

Two claims remain: that $s_1$ and $s_2$ are the folds of In under known weights $`\mathsf{w}_1`$ and $`\mathsf{w}_2`$, which are zero on absent tiles. The commitment follows Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). A call's input is 50 symbols $`\mathrm{sym}_{\sigma}`$ of $\mathrm{GF}(2^{32})$, which has a basis $`\mathsf{t}_b`$. Level 0 encodes the symbols with an interleaved Reed–Solomon code over that field, of length $n_0$ and rate 1/2. Levels 1 and 2 are over $F$, with lengths $n_1,n_2$ and rates 1/4 and 1/8.

As in Section C, the claims are about bits and the code is over symbols. Here the bridge is a random $`\mathbb{F}_2`$-linear map $\Phi'$ from $F$ to $F$, given by 128 images, which commutes with multiplication by a bit. With further challenges $\mu\in F$ and $u\in F^{50}$, it gives one claim about symbols:

```math
\Big\langle\Phi'(\mathsf{w}_1+\mu\mathsf{w}_2),\ \sum_{\sigma}u_{\sigma}\mathrm{sym}_{\sigma}\Big\rangle=\sum_{\sigma,b}u_{\sigma}\mathsf{t}_b\,\Phi'\big((s_1+\mu s_2)_{\sigma b}\big).
```

Each level $l$ runs quadratic sumcheck rounds, whose challenges also fold the interleaved rows. The prover commits to the folded vector as the next level, or sends it after the last. The verifier then opens $t_l$ random columns. Each predicts one symbol of that vector's encoding, and these claims are added to the running one under fresh challenges.

We need the proximity gap of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Theorem 4.1), which [Diamond and Gruen](https://eprint.iacr.org/2024/1351) extend to interleaved codes (Theorems 2.2 and 3.1).

**Fact 3 (proximity gap).** Take an interleaved Reed–Solomon code of length $N$, and a radius $e$ within unique decoding. If more than $N$ points of an affine line are within distance $e$ of the code, then all its points agree with codewords on one common set of $N-e$ positions.

**Lemma 7 (the opening).** Let In be the unique decoding of level 0. The opening starts doomed if there is none, or if $s_1$ or $s_2$ is false. Its errors are $(n_0+3)/q$ for $(\mu,\Phi',u)$, then $(n_l+2)/q$ for each fold at level $l$, and $((1+\mathrm{rate})/2+1/n_l)^{t_l}+1/q$ for that level's columns.

*Proof.* Call an oracle *close* if it is within the radius of unique decoding, and *far* otherwise. The transcript is doomed if the current oracle is far, or if the claim is false for its close codeword.

*Close oracles.* A codeword close to level 0 agrees with it at more points than its dimension, so it lies over the subfield and defines bits. The fold of a close codeword is the only candidate for the folded oracle, and a sumcheck round has error $2/q$. At the first step, let $\delta_1,\delta_2$ be the errors of $s_1,s_2$. Then $\delta=\delta_1+\mu\delta_2$ vanishes for at most one $\mu$. Otherwise $`\sum u_{\sigma}\mathsf{t}_b\Phi'(\delta_{\sigma b})`$ is a nonzero bilinear form in $u$ and $\Phi'$, as the $`\mathsf{t}_b`$ are a basis.

*Far oracles.* A fold picks a point on a line, so Fact 3 applies. The first step picks a point in the span of 50 oracles. Suppose that more than a fraction $(n_0+1)/q$ of these points are close, and let $`u^{*}`$ be a point of the span that is farthest from the code. There are $(q^{50}-1)/(q-1)$ lines through $`u^{*}`$, so one of them has more than $n_0$ close points, and $`u^{*}`$ is close. Now take the distance of $`u^{*}`$ as the radius. All points lie within it, so Fact 3 applies to each line through $`u^{*}`$, and its common set can only be the one where $`u^{*}`$ agrees with its codeword. Every point agrees with a codeword on that set, so level 0 was close.

*Columns.* If the next oracle is far, the transcript stays doomed. If it is close with a false claim, the added errors cancel the old one with probability at most $1/q$. If it is close with a true claim, its vector is not the candidate, if there was one, so that vector's encoding lies outside the decoding radius of the folded oracle. Unless the two agree at all $t_l$ positions, the new claim is false except with probability $1/q$. ∎

### Extracting the bodies

The batch proof's trees use $G$, so this extractor needs no rewinding. It reads level 0 from the log of queries, with zeros at the positions that the log lacks, and decodes it.

**Theorem E (the batch proof).** Let every round of the batch proof have error at most $\varepsilon_S$ after grinding, and let its tree and transcript values have 256 bits. The extractor returns bodies that Check accepts for every accepted batch, except with probability $\kappa_S=Q\varepsilon_S+2Q^2/2^{256}$.

*Proof.* If level 0 has no unique decoding, the transcript is doomed until the opening, and then as in Lemma 7. Otherwise true values are those of the decoded In, and the transcript is doomed as in the current stage, or if a sent $s_1$ or $s_2$ is false. Lemmas 5 to 7 and the count for the calls then give a set of exceptional challenges for each round. Exclude the event that a fresh tree or transcript value equals an earlier value, or a slot of an earlier query with one of these tags. Each 64-byte block supplies at most three such targets, so this costs less than $2Q^2/2^{256}$.

Then every accepted transcript was queried in order, and so was every opened path, before its root. So no opened position is missing from the log, and there are at most $Q$ queries for challenges in all rounds together. Each query for a challenge fixes its prefix from the log before it is answered, including the wallets' challenges $\rho_i$ (Section A), and given those the relation does not depend on $G$. So its answer is exceptional with probability at most $\varepsilon_S$. An accepted transcript with no exceptional challenge did not start doomed, and all constraints hold on the decoded In. ∎

The batch proof reveals linear functions of the bodies, and is malleable in its grinding nonces.

## F. End to end

### Knowledge soundness

The two extractors now fit together: one reads bodies from a batch proof, and the other reruns the attacker until the bodies give a witness.

**Theorem F1 (knowledge soundness).** Take the batch proof of Theorem E, and the wallet proof of Theorem C1 or D1. Let $1/W$ be the sum of the reciprocal work factors of the two problems in Lemma 1; for the state proof they are one problem, counted once. With $K,\bar{n},M_1,t_1,t_2$ as in Section B, the extractor runs in expected time at most $t_1+M_1Qt_E$, and fails with probability at most

```math
Q\varepsilon_S+\frac{4Q^2}{2^{256}}+4KQ\sum_i\varepsilon_i2^{-b_i}+\bar{n}e^{-M_1/8}+\frac{t_1+8t_2}{W}.
```

*Proof.* Theorem E, applied to each run's own log, supplies the designated bodies. The queries added in Section A belong to Coins and have tags of their own, so they leave its bound as it is. Theorem B supplies the witnesses, and Lemma 1 gives $a_j\le t_j/W$. For the state proof, a first query holds $G(\mathrm{id},x)$ in place of $x$. We give it the statement with this image that was queried before it, and a history designates a stub only if it has that statement. So every sample at a state has the same $x$. On the main line this rule drops an accepted stub only if a fresh image equals an earlier image or slot. As in Theorem E, each earlier block supplies at most three such targets, so this has probability below $2Q^2/2^{256}$. Programmed points extend simulated first queries, so for every other first query they are just part of the main line's randomness. ∎

The theorem says nothing about a stub that extends a simulated $(x,d_1)$. If the simulator meets a point that is already defined it stops, and that too is part of the main line.

A reduction to a hash inside the statement reads its solution from witnesses, so it runs for the extractor's time. If $t_E\le T$, that is about $2^{18}QT$ for the 12-round state proof, and $2^{24}QT$ for the row proof at $K=15$. Against a 256-bit hash, the bound gains this time divided by $2^{126.5}$, and a large $K$ now only hurts: the row proof gets 52.2 bits at $K=1$, and 50.6 at $K=15$.

### Zero knowledge

We assume that $h$, keyed by a 32-byte prefix, is a pseudorandom function (PRF). Let $\delta$ bound the advantage against it, and against the expansion of the prover's randomness. Let the fresh bytes be uniform, and let $T$ and $Q$ include the honest provers' time and queries.

The simulator chooses the challenges first and programs $G$ to return them, so it needs its queries to be new. For the row proof this is easy, since $d_1$ is an output of the PRF. The state proof's $d_1$ is an unkeyed hash of salted leaves, and we show that predicting it leads to a collision.

**Lemma 8 (first digests are new).** Let the prover's randomness be uniform. The probability that some honest $(x,d_1)$ is a prefix of an earlier query is at most $n_s(\delta+Q2^{-256})$ for the row proof. For the state proof, let $Q\ge 500$, and let the path from a leaf to $d_1$ take at most 12 calls, as it does at our parameters. Then the probability is at most

```math
n_s\delta+\frac{2.4(T+50n_s\sqrt{Q})}{W}+\frac{5n_sQ}{2^{256}}.
```

*Proof.* For the row proof, the event can be tested before the key is shown, so we may replace $c_1$ by a uniform value.

For the state proof, let $E_i$ be the event for proof $i$. Let $`E'_i`$ be the same event, tested on the side, with one leaf replaced by a uniform $y$. Stop at the first $E_i$ or $`E'_i`$. That leaf's salt keys the PRF, so

```math
\Pr\Big[\bigcup E_i\Big]\le\Pr\Big[\bigcup E'_i\Big]+\sum_i\Pr[E_i\text{ is first}]\le 2\Pr\Big[\bigcup E'_i\Big]+n_s\delta.
```

At the first $`E'_i`$, which had conditional probability $\mathsf{p}$, redraw $y$ until the event has occurred $N=\lceil 2\sqrt{Q}\rceil+1$ times. In expectation this costs $\mathsf{p}\cdot N/\mathsf{p}$ paths per proof. These $N$ digests fall among at most $Q$ values, so two are equal with probability at least $1-e^{-2}$. Two of their values $y$ coincide with probability at most $\binom{N}{2}/(\mathsf{p}2^{256})$, and otherwise the two paths give a collision. So $`0.864\Pr[\bigcup E'_i]\le t/W+2.15n_sQ/2^{256}`$, where $t\le T+50n_s\sqrt{Q}$ is the expected time. ∎

**Theorem F2 (zero knowledge).** Take $\delta$ and the fresh bytes as above, and let $Q$ and the parameters meet the conditions of Lemma 8 and of Theorem C2 or D2. The distinguisher's advantage is at most the bound of Lemma 8 plus $n_s(\ell+1)\delta+n_sQ2^{-256}$.

*Proof.* Replace the prover's randomness by uniform values, at a cost of at most $\delta+Q2^{-256}$ per proof. For each proof and round, draw answers in advance until one has zero grinding bits and is valid. Give the prover's $j$-th distinct query the $j$-th answer, so that a repeated digest repeats a failure. Each of these queries holds $(x,d_1)$, so outside the event of Lemma 8 they were all undefined, and nothing changes.

The challenges are now independent of the messages. Replace the unopened leaves by uniform values, at $\delta$ each, and sample the view by Theorem C2 or D2. The batch proof is computed from the wallet proofs alone. ∎

So $\delta$ is multiplied by about $n_s\ell$. Take $n_s=2^{30}$ and $Q=T$, and let the expansion be as strong as $h$. The claim of Section G, read for SHAKE as for TurboSHAKE, gives $\delta\le T/2^{256}+T^2/2^{c+1}$. The bound [then gives](../../code/recursion/cross-prover-batching/limits.py) 106 and 105 bits for the two state proofs, where $c=256$, and 209 for the row proof, where $c=512$. If $\delta$ were $T/2^{256}$, the collision term of Lemma 8 would govern the state proofs, at 124 bits.

### Robustness

For the row proof, admission runs Coins and then Check. For the state proof, the aggregator runs Coins, and then tests each submission's constraints in one combination. Its weights are distinct monomials of degree at most 2 in secret uniform values, which the aggregator reuses.

**Theorem F3 (robustness and subsets).** If admission is Coins followed by Check, the attacker never wins. If it is Coins followed by the secret test, applied to each submission on its own, then $N$ submissions win with probability at most $2N/q$. Any subset of a batch can be aggregated again from its wallet proofs alone.

*Proof.* Coins is the test that Ver applies, and does not use the secret values. Until the first false acceptance, the answers are those of Coins and Check, so they are independent of the secret values, and each bad submission passes with probability at most $2/q$. Every step of the batch proof is complete. The aggregator skips any nonce whose challenge it cannot use, and pads the batch with copies of a real wallet proof. ∎

### Proving twice

As with any Fiat–Shamir proof, answering two challenges with the same masks can reveal the witness. The rules of Section A prevent this even when a wallet's fresh bytes repeat. If two runs derive their randomness from equal inputs, they have the same program and data, and send the same bytes. Otherwise their randomness is independent, up to $\delta$, while the seed key is secret.

Without the prover tag this fails. Two programs that repeat the fresh bytes but assign the salts differently would reuse masks and tails under new challenges. The least-nonce rule is needed for the same reason, although no verifier can check it. In [a test on the row proof](../../code/recursion/cross-prover-batching/row/reuse.c), two proofs from the same randomness, with different nonces in any round before the last, reveal the direction of the Merkle path at every level. Linear algebra on the two messages $z_1$ is enough. So a wallet that grinds in parallel must still return the least nonce.

## G. Parameters

### Work factors

For TurboSHAKE, Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342) is that an attack with $N$ calls succeeds with probability at most $N^2/2^{c+1}$ more than it would against a random oracle, where $c$ is the capacity. The claim is for single-stage games that make no use of the function's compact description. For SHAKE we rely on the design statement in Appendix A of FIPS 202. So collisions have $W=2^{126.5}$ for the state proof's 256-bit hash, and $2^{254.5}$ for the row proof's 512-bit hash.

Among $N$ outputs of a random oracle, some $k'=K+1$ share their first 32 bytes with probability at most $\binom{N}{k'}2^{-256K}$. Applying the claim to this game, we derive the following level.

**Assumption (multicollisions).** For $2\le K\le 15$, finding $k'=K+1$ distinct one-call inputs of the row proof's $h$ with the same first 32 output bytes has work factor $`W=(k'/e)\,2^{256(1-1/k')-1-1/k'}`$.

At $K=15$ this is $2^{241.5}$. At $K=1$ the problem is a collision in 256 bits, for which we use $2^{126.5}$ as above.

Collision resistance of the whole 64-byte output would not be enough for our row proof. Let a cheating wallet commit to the zero oracle and send $\mathsf{g}=0$, with fixed salts and key. Take a random $h$, and for each message $P=\mathrm{pub}+cY$ plant distinct values $`\mathrm{rt}_3,c_3`$ with $d_3=0$. This $h$ is still collision resistant. But the wallet can learn $\xi$ first and then choose $c=\mathrm{pub}/\xi$, and $z_1=z_2=z_3=0$ passes for any statement.

### The wallet proofs

[We compute](../../code/recursion/cross-prover-batching/bits.py) the round errors from Theorems C1 and D1, and the bits from Theorem F1 at $Q=T$.

| | State proof, 12 rounds | State proof, 24 rounds | Row proof |
|-|-|-|-|
| Shape | $K_1=516$, $a_0=131$, $m=11$ | $K_1=1{,}032$, $a_0=249$, $m=18$ | $m=256$, $m_1=156$, $m_Q=179$, $w_0=376$, $r=93$, $`a^{*}=861`$, $n_c=26$, $n_o=2$, $`d_{\vartheta}=1{,}651`$ |
| Columns opened, $t$ of $\ell$ | 16 of $2^{14}$ | 14 of 57,344 | 16 of $2^{16}$ |
| Grinding bits $b_i$ | 0, 8, 11, 17 | 0, 8, 12, 19 | 0, 0, 0, 16 |
| Round errors after grinding, in bits | 131.1, 129.0, 128.8, 128.5 | 129.6, 129.0, 128.9, 128.9 | 201, 117.3, 115.3, 116.0 |
| Calls in Check | 626 | 736 | 438 |
| Knowledge soundness, in bits | 53.7 | 52.8 | 107.2 at $K=15$; 52.7 at $K=1$ |

The row proof is sized to its bound. Unlike the state proof, it does not meet the round error $2^{-128}$ of [profile P1](../../conventions.md#profiles-p1-and-p2), so the times of the two are not at equal error. At $K=15$ the round errors alone [would bring](../../code/recursion/cross-prover-batching/limits.py) the bound to 1/2 at 107.5 bits, and the collision term alone at 108.3, which is all that smaller errors could reach. An error of $2^{-128}$ would take 11 and 13 grinding bits in rounds 2 and 3. In round 4, it would take either 12 more bits, which multiplies the wallet's 3 ms of grinding by 4,096, or 18 openings in strata of 3,640 columns. With 18 openings the upload is 46 kB and Check makes 476 calls, and we estimate 0.9 ms per proof for the aggregator at 12 rounds, by scaling its measured stages as in Section H.

Lemma 7 of [the short batch proof](../short-proofs/short-batch-proof.md) sharpens Theorem B, putting the same row proof at 107.5 and 57.3 bits. The counts here use Theorem B.

### The batch proof

A round with error $d/q$ grinds at least $\log_2d$ bits. A column holds 4 calls at level 0, and 16 and 8 elements of $F$ at levels 1 and 2. For 1,024 state proofs at 12 rounds, with 640 calls each after padding, the three levels therefore have lengths 327,680, 40,960 and 10,240, and their folds grind 19, 16 and 14 bits. They open 266, 166 and 135 columns, after grinding 18, 16 and 16 bits, for [errors below $2^{-128}$](../../code/recursion/cross-prover-batching/bits.out). For 1,024 row proofs, with 448 calls each, level 0 has length 229,376. The degrees in Lemma 5 are $d_0=12$, ten for the wallets and two for the constraints, and $d_1=1$.

The lengths $n_l$ are not powers of 2. The prototypes draw a column by reducing 64 bits modulo $n_l$, which multiplies the error of a level's columns by [less than $1+2^{-35}$](../../code/recursion/cross-prover-batching/limits.py) for batches of up to 4,096, well within the slack of these counts. Built with the full grinding, they choose the grinding and the $t_l$ for other batch sizes by the same rules.

For both wallet proofs $\varepsilon_S=2^{-128}$, with no margin. Theorem F1 needs less: the row proof keeps 107 bits for any $\varepsilon_S\le 2^{-112}$.

## H. The prototypes

### The two statements

The *spend statement* has two inputs, each of which computes a key hash, a note commitment, a leaf, 15 nodes of a five-ary tree and two calls for nullifiers. Two outputs and one more key hash make 43 calls, wired by 198 constraints in 87 steps. Values are below $2^{51}$, and the native asset and one other asset balance over the integers, with a public fee. The public part has 512 bytes.

It serves as a workload, and we prove nothing about a ledger built on it. Such a ledger would have to deal with the following.

- **Public fields.** Validators must compute several fields of [the statement](../../code/shared/keccak-batch/statement.c) themselves, and not take them from the wallet: the tree roots, the native asset, the fee and its cap, the trapdoor's target (below), a few control words and the zero padding. They must also fix the empty slots of the trees, and test that the two nullifiers differ.
- **The fee cap must be 0.** The cap is meant to limit an extra fee that the ledger takes from the first output after proving, as in a [fee ladder](subset-closed-stamps.md). Our statement has no ladder, and shows only that the first input covers the cap, not that the output does. So a ledger that took such a fee would create value.
- **Checkpoints.** A [checkpoint](../sets/flat-evolving-tags.md) records how far a note has been shown unspent. Ours is cut from the same 64-byte output as a nullifier, which relies on the sponge claim of Section G, and two copies of a wallet repeat it.
- **Dummies.** Dummy openings and unconstrained words are drawn at random, so proving again for a newer state of the ledger shows which they are.
- **A simulation trapdoor.** Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), a preimage of a 256-bit target satisfies any statement. Nobody generates a secret, since validators must fix the target to a public constant. Whoever found a preimage could forge proofs, so preimage resistance is needed at time $t_1$.

The *path statement* is a Merkle path of 52 levels, on calls of TurboSHAKE128 with 32-byte nodes, from a free leaf to the root $x$. It has 25 gates for Keccak's quadratic map and one that selects the child. Its glue equations are the same at every level, which makes the weights in $z_3$ a sum of eleven products of a factor for the row and a factor for the component. The row proof's figures benefit from this, and do not cover the glue of a spend statement.

### Larger statements and batches

At 12 rounds, each further call in the statement adds 13 words to each of the state proof's 16 columns and 12 coefficients to $Q$, or 0.6 kB. A further level of the tree takes one call and one step for each of the two inputs, so the 128 steps have room for 20 more levels, or 83 calls.

The row proof scales better, because its rows can be lengthened. [We count](../../code/recursion/cross-prover-batching/row_sizes.py) the messages of Section D for statements of 1,400 and 2,048 calls at 12 rounds, keeping $\varepsilon_4$ at $2^{-100}$ and $\varepsilon_1$ below $2^{-128}$. The uploads are about 190 and 240 kB, and Check makes about 1,600 and 1,900 calls, against 438. The tables of multipliers grow faster than the calls. If the glue is as uniform as the path's, we estimate 5 and 7 ms per proof for the aggregator, by scaling its measured stages.

Larger batches share the batch proof more widely. With 4,096 row proofs at 12 rounds, where the opening has a fourth level, the aggregator takes 0.80 ms per proof and 3.2 GB of memory, and leaves 128 + 165 bytes on chain for each.

### What was measured

Both prototypes take $32\le n\le 4{,}096$, and the state proof's takes constraints with exponents below 100. In their tests, altered and forged proofs are rejected, and each cheating wallet whose proof is checked on its own passes when the tests that should catch it are switched off. The state proof's simulated views are reproduced exactly, and the row proof's verifier agrees with a second one that is written directly from Section D. That the aggregators' constraints equal Check is tested, and not proved.

Validators' times include all the work per batch. Wallets' and aggregators' times are medians, and are not adjusted to the mean cost of grinding. They leave out padding, building $x$, and up to 0.5 s of start-up. The row proof's wallet includes its run of Check, and the state proof's would add 2 ms. The direct check handles eight proofs at a time, as admission does. For the state proof it is admission itself, timed as the sum of its five stages. The size of a batch proof varies by a few kB with its challenges.

The stub buys the theorem, and costs the aggregator little or no time. A variant of the 12-round state proof without it, whose challenges come from $h$ inside the batch proof, [takes](../../code/recursion/cross-prover-batching/timings.out) 1.01 ms per proof, against 1.03, and at 24 rounds it is the slower of the two, at 2.08 ms against 1.96. But it treats $h$ as an oracle in one proof and as a circuit in the other, so it is heuristic.

### Departures from the specification

The theorems are about Sections A to F, from which the prototypes differ as follows. Neither runs in constant time.

- **The state proof's wallet** uses no seed key or prover tag, and neither tests the witness nor runs Check before sending.
- **The aggregator** aborts if a challenge of a layer or a Laurent step lies in $\mathrm{GF}(2^{64})$. At 12 rounds a batch has 24 of these, so the probability is $24\cdot 2^{-64}$. By default the state proof's aggregator grinds at most 13 bits per fold, which gives $\varepsilon_S=2^{-122.7}$; our timings use the full grinding of Section G.

Any implementation must also replace $G$ by a real hash, and that step is heuristic. It needs care here, because [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can be unsound when uncommitted layers are able to compute the challenge hash. So $G$ has to be built from a primitive other than $p$. Section E of [the batch Keccak prover](../short-proofs/batch-keccak-prover.md) says what else we rely on. Verifying the whole batch proof inside another proof would put $G$ back in a circuit.

### Lean

The [Lean files](../../lean/recursion/cross-prover-batching/) prove algebraic and counting steps, in abstract models with no hashing. For the row proof they cover Lemmas 2 and 4, all four errors of Theorem D1 for valid challenges, with Fact 1 from [the seeded pin](../../lean/short-proofs/seeded-polynomial-pin/), that an honest prover passes (V0) and the checks on $z_1,z_2,z_3$, and the uniform view of Theorem D2. The relation is a parameter there. For the state proof they cover the steps of Theorem C1 at $\tau$, at $z$ and at the last challenge. For the batch proof they cover the five error counts of Lemma 6, one step at a time and given Fact 2.

The probability bound of Theorem B is proved [in a finite model](../../lean/recursion/light-wallet-batch-absorber/), where Coll is an event and there are no running times. The same folder has Lemma 3. The rest is argued on paper: Lemmas 1, 5, 7 and 8, the first error of Theorem C1, Theorem C2, the sampler of Theorem D2, the times in Theorem B, and Theorems E and F1 to F3.
