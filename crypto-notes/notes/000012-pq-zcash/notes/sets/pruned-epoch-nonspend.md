# Proving non-spend over pruned epochs without a proving service

A shielded ledger stops double spends by having each spend publish a *nullifier*, a value derived from the note (the coin) that it spends. Validators that remember every nullifier need ever more storage, so [Tachyon](../../01-tachyon.md) lets them forget. A note has a new nullifier in each *epoch*, a fixed stretch of blocks, and the spender proves that its nullifiers for past epochs never appeared. That proof uses recursion on curves, and the wallet or a *sync service* keeps it and extends it as epochs pass ([Chapter 5](../../05-sets.md)). Can hashes and lattices do this job, for a wallet that relies on nothing but its seed and gives no server a list of its nullifiers?

Our answer is to prove the note's whole history afresh. Validators commit to the values of each closed epoch in a sorted Merkle tree, the *epoch tree*. To show that a nullifier is absent, it is enough to open the two neighbors that it would lie between. A year-old note needs 103 such openings, which the wallet fetches by private information retrieval (PIR). It proves them all in one *child proof*, which hides nothing and is never sent. Instead the payment's *value proof*, the zero-knowledge proof that its inputs exist and its amounts balance, verifies the child inside its circuit.

The child takes about 40 ms to make for a year-old note, and 0.3 s for a ten-year-old one. Verifying it grows the value proof from 39 to 73 kB, and that size covers four inputs of any age up to about ten years. Three ideas make this work:

- **Validators store half as much.** Each spend or output publishes two values, and it is enough to store one of them (section 2).
- **The prover pays for what it uses.** The child has one fixed verifier, sized for about forty note-years. We lay out its witness so that unused space makes the codewords periodic, and the prover skips the repeats (section 4).
- **A wallet can reject a false reply without showing what it asked.** Given a true 32-byte digest of a PIR table, a *checked* read tests the noise in the server's reply, which does not depend on the entries wanted (section 5).

Our proofs are for classical attackers, with ideal hashes. Verifying the child in a circuit costs one more use of the random-oracle heuristic. The proof's size hides a note's age, but its proving time does not. And someone has to supply the digests of the PIR tables. Our *base configuration* has no source for them, so a lying server can learn the ages of a wallet's notes, link payers, and hide incoming payments and change.

## Costs in brief

These figures are for 100 payments per second, each with two inputs and two outputs. Section 8 has more, with links to [the code](../../code/sets/pruned-epoch-nonspend/).

| Who | What | Cost |
| --- | --- | --- |
| Validator | Recent values, kept to catch duplicates | 7.9 GB, against 17.7 GB for two epochs of the nine values that a payment publishes |
| Validator | Building an epoch tree | 7 core-seconds during the epoch, and 12 at its close |
| Wallet | The child, once in each epoch in which it pays | about 40 ms for a year-old note, 0.84 s at full capacity |
| Wallet | The value proof | 73 kB and 0.09 s, against 39 kB and 0.03 s without the child |
| Wallet | PIR traffic for eight notes, computed | 2.2–4.9 MB per day unchecked, or 5.2–11.9 MB checked, beside 1.7 MB of headers |
| Server | Answering that wallet, computed | 4–9 core-seconds per day unchecked, or 0.8–1.8 checked |

The value proof's sizes rest on our *polynomial-multiplier test*, Theorem 1 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md), which spot-checks committed Reed–Solomon codewords after combining them with random polynomials rather than random numbers. It gives that proof 132 bits per round, where published bounds guarantee only 37 for the same protocol (section 6 of [the opening tests](../short-proofs/folded-tower-openings.md)). The child does not need it.

Each payment also needs a short session of private reads first, which we compute at 1.7 MB and 2 core-seconds of server time. The two PIR rows take payments with a 64-byte memo, and leave out the building of the tables. None of this includes *discovery*, the way in which a wallet finds the notes paid to it. The base configuration discovers them by scanning the whole chain, which at this load, and at 2,272 bytes per payment (section 5), is about 20 GB per day.

Some of Tachyon's features are lost. A service cannot [prove history without the note's key, or a step at a time](../../goals.md#r23), and epoch trees are built in consensus rather than [by anyone](../../goals.md#r24). Recursion brings back the service and the steps, as in [the recursive design's caches](../recursion/self-verifying-proof-relations.md#caching-history), if we assume extraction under recursion and let the service see lists of nullifiers. That design proves its cache lemma for its own circuits and ledger. The theorems here do not cover such caches, and on a ledger that accepts them, everyone's supply integrity also rests on the cache circuits and the service's proof, since an attacker may use these too. [Extending and merging non-spend proofs](absence-proof-merging.md) explores that direction further. The design also stops short of [Tachyon's scale](../../goals.md#r32), which is tens of thousands of payments per second. An epoch tree has room for 655 per second. The [blocks of the base configuration](../systems/tower-specification.md), of $2^{21}$ bytes, have room for 80 per second at 348 bytes each, or 12 per second if each payment carries the encrypted memo that delivers it to the payee.

## 1. Problem and games

The setting is [the tower design](../systems/tower-specification.md), a hash-based shielded ledger that stacks four fixed levels of proof. The child is the lowest level, and the other pages on that design call it the *history proof*.

A *word* is 32 bytes. An epoch has $E=4096$ blocks of 75 s, so a year has 103 epochs. The ledger keeps one tree of note commitments, and a note's position in it gives its *birth epoch* $b$. A note with key $\mathrm{mk}$ has, for each epoch $f$, the nullifier

```math
\mathrm{nf}_f=\mathrm{BLAKE3}(\mathrm{tag}\Vert\mathrm{mk}\Vert 0\Vert f).
```

A transaction's shielded part, its *bundle*, names one epoch $e$ and consists of *actions*, each a spend or an output. Every action shows a pair of words. A spend shows $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$, and an output shows two fresh words. A *group* of $C=4$ actions has a value proof $V$ and an authority proof, which shows that the owner approved and has no part in history. Together they make an upload of 145 kB, which strangers cannot merge with others.

An epoch has $n$ actions. At 100 payments per second, $n=1.23\cdot 10^8$. That falls to $0.92\cdot 10^8$ if change rides in the *fee note*, an extra note that returns what the fee leaves over and is not an action.

The security games are those of Appendix B of [the recursive design's specification](../systems/recursive-design-specification.md). History bears on double spending, on supply integrity (no value is created), on *freezing* (a stranger makes a note unspendable, the game `burn`), and on liveness, pruning and sync. The adversary may restore, clone or roll back a wallet's disk, drop transactions and reorganize the chain.

Appendix C of that page gives two lists of allowed leakage. The *strict* list lets a PIR server see that a session took place, with its epochs and counts. It lets a sync service see the session, its range of epochs, the values listed and, if asked for, the birth epoch. The *wide* list also allows, among other things, reads in the clear of the public data that a spend needs, and a server that spoils its replies and watches what happens. We apply both to a [stateless wallet](../../goals.md#r39), whose files are only a cache.

The results of sections 2 to 5 add up to the following. The child draws its challenges and builds its Merkle trees with a set of BLAKE3 calls that are *reserved* for it, and its witness is a *table* of openings.

**Main theorem.** Fix the epoch length and the lag of section 2.

(a) *Soundness.* Model the reserved calls by an ideal cipher, and suppose that a mechanical check of the circuits passes. After $T$ classical queries by all parties, the following holds except with probability about $T/2^{140}+T^2/2^{257}$. Every witness for the value circuit whose reserved calls were all queried has a valid table, which is the unique erasure decoding of its child's transcript. Suppose further that all the value and authority statements of an accepted chain have such witnesses, and that no transparent input or mint (a publicly created note) recurs. Then a double spend gives a collision, or a preimage of zero, of TurboSHAKE128 or BLAKE3, among the hash calls of the chain, the epoch trees, the witnesses and the tables.

(b) *Capacity and hiding.* For 1,023 epochs, with epoch trees of depth at most 14, any four notes have a table if none of their nullifiers has been shown or is 0 or all ones. A zero-knowledge value proof that draws its randomness as in Theorem 8 hides the table from anyone who sees only the proof's bytes, except that replayed randomness shows whether two witnesses are equal.

(c) *Lying servers.* Suppose that the wallet has the true headers, that no collision or preimage of zero is found, and that nobody shows a nullifier of one of the wallet's mined notes without spending that note. Then servers cannot make the wallet credit a note that is not in the note tree, mark an unspent note as spent, or accept a false opening. If one private read is checked against the true digest of its PIR table, then under the hypotheses of Theorem 9, which rests on key-dependent Ring-LWE and random oracles, neither the query nor the verdict shows which entry was read. Replayed randomness shows that a read is repeated.

Part (a) takes the witnesses as given, and does not bound the decoder's running time. Lean proves it for the one-word rule, trusting compiled code for the mechanical check. Lean also proves the capacity in part (b), and section 9 has the details.

## 2. The window rule and its limits

An epoch tree speaks only for the past, so validators must catch recent double spends themselves. The words that they keep for this are the *window*.

A spend shows two nullifiers because it may be mined in either of two epochs. Say that it shows $`(\mathrm{nf}_7,\mathrm{nf}_8)`$ and is mined in epoch 8, and that validators store $`\mathrm{nf}_8`$ alone. A later spend of the same note for epoch 7 or 8 also shows $`\mathrm{nf}_8`$, and is refused. One for epoch 9 or beyond has to prove $`\mathrm{nf}_8`$ absent from the tree of epoch 8, and cannot. One for epoch 6 or before has expired. So there was no need to store $`\mathrm{nf}_7`$.

To make this a rule, fix a *lag* $`L<E`$. We take $L=512$, and the recursive design takes 511. The lag keeps every tree that a spend needs more than $L$ blocks deep, where a shallow reorganization cannot change it. A *version* of a transaction is one proof of it, made against the state of the ledger at some block $h$, its *anchor*. The first word of each pair has the *date* $e$, and the second $e+1$. We write $F_f$ for the set of words stored under date $f$.

**One-word rule (the default).** A version anchored at $h$ has epoch $e=\lfloor(h-L)/E\rfloor$, or 0 if $`h<L`$. It can be mined at heights $t$ with $`h<t<(e+2)E`$. Action by action, it is refused if the first word is in $F_e$ or the second is in $`F_{e+1}`$, and only the word dated $\lfloor t/E\rfloor$ is stored. The set $F_f$ is *closed* at the end of epoch $f$, consulted for one more epoch, and then erased. A spend *owes* a proof that $`\mathrm{nf}_f\notin F_f`$ for each $f$ with $`b\le f<e`$. Because of the lag, $b=e+1$ is legal.

The window thus holds at most $2n$ words. [That is](../../code/sets/pruned-epoch-nonspend/ledger_sizes.py) 7.9 GB, or 8.4 GB with the data needed to undo blocks; with change in the fee note, the 7.9 falls to 5.9. A second rule trades storage for half as many openings.

**Two-word rule.** Here $e=\lfloor h/E\rfloor$ and $`t<(e+2)E-L`$. Both words are stored, and $F_f$ is closed when the versions of epoch $f$ expire. A spend owes each $f$ with $b\le f\le e-2$ such that $f$ is odd or $f=e-2$. At a steady load its window peaks at 18.7 GB, or 19.7 GB with undo data.

A *read* is the opening that shows one word absent from one epoch tree, and a *record* is the hash that chains the trees together. Section 3 defines both. A block is *final* once it lies deeper than any reorganization.

**Theorem 1 (the window rules).** Under either rule, with $E$ and $L$ fixed, the following hold on any branch of the chain.

(i) Let two accepted spends have the same key. Let the second come with passing reads under this branch's record, for a birth epoch $b$ no later than the epoch of the first spend's anchor block. Then we can compute a collision, or a preimage of 0, of the epoch trees' hash.

(ii) The window refuses a version only after its expiry, or for a word already shown under the same date, and epoch trees hold only words that were shown. So if only its owner can show a note's nullifiers, nobody can freeze it.

(iii) An absent word other than 0 and $2^{256}-1$ has a read, as long as the tree's depth and the number of reads are within the proof's capacity.

(iv) A validator may erase a set once the block that closes it and the last block that can consult it are final. It then decides exactly as one that erases nothing.

(v) A version with $h\ge L$ lives for between $E-L$ and $2E-1-L$ blocks, and every set that it owes was closed more than $L$ blocks below its anchor.

*Proof of (i).* Under the one-word rule, the first spend is mined in some epoch $y\ge b$, and stores $`\mathrm{nf}_y`$. Let the second have epoch $e'$ and be mined in epoch $y'\ge y$. If $`y<e'`$, it owes a read of $F_y$, and Lemma 3 gives the collision or preimage. Otherwise $e'\le y\le y'\le e'+1$. Then it shows $`\mathrm{nf}_y`$ while $F_y$ is still consulted, and is refused.

Under the two-word rule, the first spend has some epoch $x\ge b$, and stores the words dated $x$ and $x+1$. If $e'\ge x+2$, one of those two dates is owed. If $e'\le x-2$, the second spend has expired. Otherwise the two spends share a word whose set is still consulted. ∎

All five parts are proved in Lean (section 9).

The condition on $b$ would fail for a later copy of the note, with the same key and a later birth. The tower design excludes copies by giving each note a unique nonce. A version's epoch and expiry always come from its own anchor, even if a miner *lifts* the proof to a newer one. Liveness assumes that a version is mined in time.

Under the one-word rule, part (i) holds for any lag as long as anchors carry the right record, so this part survives a change of $L$ at an epoch boundary. A change at another height can leave a record stale or, under the two-word rule, let a version outlive the closing of its set. Either allows a double spend.

The one-word rule has a price. The pair has a public order, and we have not proved that the order leaks nothing. The epoch $e$ stays in the transaction's body. A word that repeats under another date passes, and the fee note's commitment is not stored. And the lag takes 512 blocks from a version's life, so one anchor in eight gives a version that expires with the anchor's own epoch.

### Could a rule do better?

We would like versions to live long, and reads to be few. We would also like a wallet that retries a dropped payment to be able to show unlinkable nullifiers soon. These wishes conflict in the following *lookup model*.

Double spends are excluded, and a read tests one word in one epoch tree. Every tree that a version owes is closed more than $L$ blocks below its anchor. Any action may be a spend, and every height may be an anchor. The words that a version shows and the reads that it makes depend only on its anchor $h$, and its last valid height $\mathrm{last}(h)$ is monotone in $h$. Two versions can be linked only by an equal word. Let $\tau$ be the shortest life of a version, and let $D$ be a distance between anchors from which versions share no word.

**Theorem 2 (limits).** In the lookup model:

1. Versions with anchors $h\le h'\le\mathrm{last}(h)+L$ share a word. So if some version lives for $2E-1$ blocks or more, and $D=2E$, then $L=0$.
2. If a spend shows two words, then $D\ge 2(\tau+L)$.
3. A note whose age at the anchor is $jD$ needs $j$ reads. Here $D$ need only separate anchors from the note's birth on.

Suppose also that a version anchored at $h$ has epoch $e=\lfloor(h-c)/E\rfloor$ for a fixed offset $c$, that spends show pairs dated $(e,e+1)$, that expiry depends only on $e$, and that $\tau+L=E$. Then:

4. The window reaches $2n$ words.
5. If validators build each tree from fewer than $3E-L-1$ blocks, a spend needs 2/3 of a read per epoch of age. If they consult only two epochs and build one tree per date, it needs one read per epoch. Both counts are up to $O(1)$ reads in all.

The proof is in Appendix A.1, and parts (1) to (3) are also proved in Lean, with both rules as instances of the model. Both rules have $D=2E$ for anchors from $L$ up, so by (3) a year-old note needs at least 51 reads. The one-word rule meets bound (2) for anchors from $L$ up, bound (4), and the last bound of (5). The two-word rule meets (2), and meets (3) to within one read.

## 3. Epoch trees and the record chain

Suppose that an epoch stored the five values 12, 20, 35, 41 and 58. Its tree has two leaves, $(0,12,20,35)$ and $(35,41,58,2^{256}-1)$. They overlap in one value, so that every gap between neighbors lies inside a single leaf. To show that 38 is absent, we open the second leaf and point to $`35<38<41`$.

The trees' hash $H$ is TurboSHAKE128 (RFC 9861) on one 167-byte block, with 32 bytes of output. That is one call of its permutation, twelve-round Keccak ([Bertoni et al.](https://eprint.iacr.org/2023/342)). The block holds a 32-byte *key* field, four words and a position. Leaves, nodes and records have separate domains.

In general, sort $F_f$ as $`z_1<\dots<z_n`$, and put $z_0=0$ and $z_i=2^{256}-1$ for $i>n$. For $0\le l\le n/3$, leaf $l$ hashes $`z_{3l},\dots,z_{3l+3}`$. A 4-ary tree of the least positive depth covers the leaves, and its missing nodes are 0. The top of the tree is the epoch's *record*, which also names an earlier record:

```math
c_f=H(c_{\mathrm{prev}},\ \text{the four top nodes},\ f,\ \mathrm{lo}).
```

The field $\mathrm{lo}$ tells a reader of the chain when to stop: it is the least birth epoch that owes no older tree. An anchor holds the newest owed record, $\mathrm{hist}$, and fixes $`\mathrm{lo}^{*}`$, the least birth epoch that owes nothing at all. With $`c_{-1}=0`$, the two rules set these as follows.

| Rule | $\mathrm{lo}$ | $\mathrm{prev}$ | $\mathrm{hist}$ | $`\mathrm{lo}^{*}`$ |
| --- | --- | --- | --- | --- |
| One-word | $f$ | $f-1$ | $`c_{e-1}`$ | $e$ |
| Two-word | $f-(f\bmod 2)$ | $\mathrm{lo}-1$ | $`c_{e-2}`$ | $e-1$ |

Only consensus ties $\mathrm{hist}$ to $e$, and an anchor with a stale record would let double spends be mined. A block header holds the anchor, which opens to a new record from $L$ blocks after its set was closed. Only then can a wallet check that tree.

A *read* of a word $g$ opens a record, a path, and a leaf with neighbors $`z_i<g<z_{i+1}`$. At 100 payments per second [it takes](../../code/sets/pruned-epoch-nonspend/ledger_sizes.out) 14 hash calls, with 1,284 bytes for the leaf and path and 164 for the record. A *run* is one note's sequence of reads. It starts at $\mathrm{hist}$, follows the chain of records backward, and in each reads $`\mathrm{nf}_f`$ for the $f$ that the record names.

**Lemma 3 (runs).** A run from the true $\mathrm{hist}$ that ends at a record with $\mathrm{lo}\le b$ shows all that a note born in epoch $b$ owes, or else gives a collision of $H$ or a preimage of 0. Every word outside $`F_f\cup\{0,2^{256}-1\}`$ has a read.

*Proof.* Descend from $\mathrm{hist}$. The output of each call is a value of the true structure, or the 0 that stands for a missing one. So its input is the true input, or collides with it, or maps to 0. Set the last two cases aside. The records then give the true $f$, $\mathrm{lo}$ and top nodes, and by the rule their chain lists the owed trees. The separate domains fix the length of each path, so the leaf is a true leaf, and no member of $F_f$ lies strictly between sorted neighbors.

Conversely, an absent word lies in some gap $`(z_i,z_{i+1})`$, and both ends of that gap are in leaf $\lfloor i/3\rfloor$. ∎

## 4. The hidden child proof

The value proof could check the reads itself, as ordinary constraints. But room for four inputs of up to a year old makes it 150 kB, and for four of up to five years 390 kB (section 7). So we move the reads into a separate proof $\pi$, the child, and put only its verifier into $V$. The child is [130 kB, and its verifier makes 2,212 BLAKE3 calls](../../code/sets/pruned-epoch-nonspend/child/child.out), whatever the notes' ages. It is part of the witness of $V$, so it need not hide anything itself.

### The statement

The nullifier's hash begins with two 64-byte blocks, $\mathrm{tag}\Vert\mathrm{mk}\Vert 0$, that do not depend on the epoch. Let $\chi$ be BLAKE3's chaining value after them. Each $`\mathrm{nf}_f`$ is then a single compression under $\chi$.

The child's statement has eight *ports* $`(\chi_j,\mathrm{lo}_j,\mathrm{on}_j)`$, the values that it shares with $V$ for up to eight notes. It also has $\mathrm{hist}$, and a nonce with which the prover retries after [a rare abort](../systems/honest-prover-completeness.md). It claims that for each $j$ with $`\mathrm{on}_j=1`$, there is a run under $\chi_j$ from $\mathrm{hist}$ to a record with $`\mathrm{lo}=\mathrm{lo}_j`$.

All of these are wires of $V$, which ties them to the payment. It tests that each $`\mathrm{on}_j`$ is a bit, and takes $\mathrm{hist}$ and $`\mathrm{lo}^{*}`$ from the anchor. For each spend it derives $\chi$ and the shown pair from $\mathrm{mk}$, and $b$ from the note's position. A spend with $`b<\mathrm{lo}^{*}`$ must pick a port, by a hidden bit, and picking port $j$ forces $`\mathrm{on}_j=1`$, $\chi_j=\chi$ and $`\mathrm{lo}_j\le b`$.

### The table

The child's witness is a table of $R=4096$ rows, with one read in each. Runs are laid end to end, so the inputs pool their capacity: one twenty-year-old note takes as much room as four five-year-old ones.

A row has 416 *limbs* of 64 bits. They hold the inputs of 15 Keccak calls (a leaf, 13 nodes and a record), 240 32-bit sums for the nullifier's BLAKE3 compression (of which 231 are used), two 256-bit borrow chains for the comparisons $`z_i<\mathrm{nf}_f<z_{i+1}`$, and selector bits. Every constraint has the form

```math
(\text{a bit})\times(\text{an affine form in the row and its calls' outputs})=(\text{a linear form in this row and the next}).
```

One further sum over all the rows ties the starts of the runs to the $`\mathrm{on}_j`$. Unused rows are zero, except that the row after the last read repeats the predecessor that this read names.

**Lemma 4 (tables).** At an anchor that holds the true $\mathrm{hist}$, a table that meets these constraints, together with the tests of $V$, gives the hypothesis of Lemma 3 for every spend with $`b<\mathrm{lo}^{*}`$. Conversely, take up to eight notes whose nullifiers have not been shown and are neither 0 nor all ones. If they owe at most $R-1$ reads in all, in trees of depth at most 14, then they have such a table.

The proof is in Appendix A.2. Every payment needs a child on the current $\mathrm{hist}$. Notes that owe nothing use an empty child, made once per epoch.

### The protocol

The child is a hash-based proof over binary fields ([Chapter 6](../../06-short-proofs.md)). The prover commits to the table as Reed–Solomon codewords under Merkle trees. Sumchecks then reduce all the constraints to one claim about the table, and the commitment is opened to settle it. Challenges lie in $`K=\mathbb{F}_{2^{192}}`$, the field in which $V$ multiplies.

0. The transcript absorbs a format constant, the statement, the mask $\mu$ described below, and the Merkle roots. One challenge gives the weights of all the constraints. The format constant does not digest every constraint, so a changed relation needs a new constant.
1. One zero check covers the wiring and the adders.
2. Twelve layers of sumcheck evaluate the twelve rounds of Keccak. Only its inputs are committed, and never its outputs.
3. Fifteen more rounds reduce everything to one evaluation of the table. The verifier computes all the weights itself.
4. The opening starts with a ring switch to 32-bit symbols, after [Diamond and Posen](https://eprint.iacr.org/2024/504). It then alternates *folds*, which take random combinations of the codewords, with two *code switches*, which commit to the folded message under a shorter code, after [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Each switch carries one out-of-domain value, and the last message is sent in the clear.

So there are three levels of commitment. At each, the evaluation points are split into $Q$ *strata* of $2^d$ points, and the verifier opens one point in each stratum. It receives the *column* there, which is the values of all the codewords at that point. Before the points are drawn the prover must *grind*, that is, find a short proof of work.

| Level | Dimension $k$ | Strata $Q$ | $d$ | Bits of grinding |
| --- | --- | --- | --- | --- |
| 0 | 26,624 | 44 | 15 | 20 |
| 1 | 2,048 | 32 | 14 | 16 |
| 2 | 128 | 24 | 13 | 18 |

### One verifier, and a prover that pays for use

The number $u$ of used rows is secret, so the verifier has to be the same for every $u$. But $u$ is usually far below $R$, and we would like the prover to do less work then. Unused rows are easy to skip in the sumchecks. The trouble is the commitment, because a message that is mostly zero still has a long, dense codeword.

An even polynomial shows the way out. If only even powers of $Z$ occur, the polynomial takes the same value at $Z$ and $-Z$, so half of its codeword is a copy of the other half. Over a binary field the same is true of a polynomial in $S(Z)=Z^2+Z$, which takes the same value at $Z$ and $Z+1$. We place the rows so that a half-empty table gives polynomials in $S(Z)$, a table that is three quarters empty gives polynomials in $S(S(Z))$, and so on.

Take a Cantor basis, with $\beta_0=1$ and $`\beta_i^2+\beta_i=\beta_{i-1}`$. An index $x$ with bits $x_i$ names the point $\omega(x)=\sum_i x_i\beta_i$. Let $S_i$ be the $i$-fold iterate of $S$, and write polynomials in the [Lin–Chung–Han](https://arxiv.org/abs/1404.3458) basis $`P_{\alpha}=\prod_i S_i^{\alpha_i}`$, where the $\alpha_i$ are the bits of $\alpha$.

The rows are dealt, 16 at a time, into four quarters of $2^{\rho}=1024$ rows. Each of 64 interleaved codewords over $`\mathbb{F}_{2^{64}}`$ takes 26 limbs from every row of one quarter. Its limb $l$ of row $i$ is the coefficient of $`P_{\alpha}`$ for $\alpha=l2^{\rho}+\mathrm{rev}(i)$, where $\mathrm{rev}$ reverses the $\rho$ bits of $i$. The reversal is the point of the layout: a small $i$ has zeros in its high bits, so $\alpha$ has zeros in its low bits.

**Lemma 5 (periodic codewords).** Let $r\le 6\le d$, and suppose that in each quarter the rows $i\ge 2^{\rho-r}$ vanish. Then the column at $\omega(x)$ depends only on $x\gg r$, the index without its $r$ low bits. The same holds after folds and code switches.

*Proof.* The map $S$ is $`\mathbb{F}_2`$-linear, kills $\beta_0$, and sends $\beta_i$ to $`\beta_{i-1}`$. So $S_r(\omega(x))=\omega(x\gg r)$, and $`P_{2^r\alpha}=P_{\alpha}\circ S_r`$. Every nonzero coefficient has an index divisible by $2^r$, so every committed polynomial is a polynomial in $S_r$. A fold combines codewords, which keeps that support. A code switch splits the message by the top bits of the index, so each part keeps it or is constant. ∎

That saves the encoding. To save the hashing too, the prover tells the verifier which copies to read. Each stratum $j$ has a Merkle tree that branches on the low bits first, so that a node at depth $i$ covers one class $x\bmod 2^i$, and every hash call is tagged with its place in the tree. The prover's first message holds a mask $`\mu<2^6`$. Put $M=\mu+2^d-2^6$, which is $\mu$ with all the higher bits set. Given a challenge $x$, the verifier walks the path and tags of $x\wedge M$, the bitwise AND, and takes the column that it finds as the value at $\omega(j2^d+x)$.

**Lemma 6 (masked trees).** For every $\mu$, the columns read in this way form one function on all $Q2^d$ points, with an erasure wherever nothing was hashed. Except for a collision or a guessed hash output, this function is fixed when the roots are absorbed. The challenge $x$ is uniform, and distinct places have distinct tags. Under the hypothesis of Lemma 5, the mask $\mu=2^6-2^r$ reads the true columns, and the trees need only a $2^{-r}$ share of their hash calls, plus $O(Qd)$.

*Proof.* The mask comes before the roots, so the walk of each $x$ is a function of the calls below the roots. Each tag holds its place. Under Lemma 5 the columns ignore $x\bmod 2^r$, and on the masked levels only the zero branch is ever walked. ∎

A dishonest mask thus only commits the prover to a periodic function, which is tested like any other. But the mask must apply to the path alone. If the verifier masked the *point* too, it would test only $Q2^{d-r}$ points, and these bind no polynomial once they are fewer than the dimension. At level 0 with $r=6$ they would be 22,528, against a dimension of 26,624.

In the code, a node of these trees is 8-ary and is made of two layers of ternary calls, tagged by class and slot. The verifier modeled in Lean walks the same nodes.

In outline, then, the prover does $O(u)$ work in steps 1 to 3. It does a $\max(64,2^{\lceil\log_2(u+1)\rceil})/R$ share of the encoding and hashing, and all of the grinding. Figure 2 in section 8 shows the measured times.

### Soundness

The child's oracle is BLAKE3's compression function on a reserved set of counters. Each call is a standard keyed hash, but the prover picks the key, so we assume that the cipher inside these calls is ideal. Splitting the nullifier's hash at $\chi$ is likewise a mode of our own, whose model we assume. [The page on hash modes](../systems/hash-modes.md) discusses both.

*Round-by-round* soundness bounds the probability that any one challenge rescues a prover that has no witness. It is the property that survives Fiat–Shamir, where the prover can retry a challenge with each query.

**Theorem 7 (soundness of the child).** For every $\mu$, the child is round-by-round knowledge sound in the sense of Definition 4.2 of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753). In the ideal model its error is $2^{-140}$ per query, with grinding counted.

The proof is in Appendix A.3, and Theorem 4 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) writes the rounds out. It needs *mutual correlated agreement* near the Johnson radius: for all but a few challenges, a fold of two functions agrees with a codeword on a large set only if both functions agree with codewords there. Lean proves that property at our sizes, and a weaker form of the theorem.

### The price of nesting

A proof that verifies another computes the inner proof's oracle in its circuit, which takes it outside the random-oracle model. The tower design deals with this one level at a time. With one level's calls ideal, and all other hashing treated as fixed code, Theorem 1 of [the short tower of proofs](../recursion/short-proof-tower.md) extracts that level's witnesses without rewinding. To apply this *composition theorem* to the child, we need the circuits to be what we say they are.

**Assumption (bytes).**

(a) The constraints of $V$ express the tests of the ports and the verifier of Appendix A.3. That verifier's public tables are those of the child's relation, and are evaluated correctly. On every accepted string, filler bytes aside, the constraints force the call inputs listed for the history proof in section 9 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md). This gives conditions (V1) to (V3) of [graded towers](../recursion/graded-proof-towers.md).

(b) Each counter constant and each format constant serves one shape of table.

(c) No hash call of a relation or of an honest party lies in the reserved set, except those that make or check a child, in $V$ or elsewhere. In particular the table's nullifier call lies outside it.

(d) The format constant is fixed before any reserved call and uses none, and provers cap their grinding.

In Lean, mechanical checks of the circuit files take the place of part (a), and [our circuits pass them](../../code/sets/pruned-epoch-nonspend/value/checks.out) (section 9). As [a test](../../code/sets/pruned-epoch-nonspend/value/faults.out), we also changed each word of a child and of its statement in turn, and $V$ refused every change. Parts (b) to (d) remain assumptions. They are duties of whoever fixes the constants and writes the programs around the circuits.

**Hypotheses of the composition theorem.** Under this assumption, the three conditions in section 4 of the short tower hold in the ideal model. Let the check on an extracted witness be that the table meets the child's constraints for its statement.

- Condition (i) asks for round-by-round extraction. This is Theorem 7, in the form of Theorem 4 of the inner protocols together with Theorem 1 of [the opening tests](../short-proofs/folded-tower-openings.md), with $\varepsilon=2^{-140}$ at $R=4096$.
- Condition (ii) asks for a decoder from tables to witnesses that pass the check. It is the identity. At a true $\mathrm{hist}$, Lemma 4 and the tests of $V$ then read the runs off the table.
- Condition (iii) asks that the constraints, the sets of bad challenges and the extractor not depend on the oracle. They are fixed gates and field arithmetic, and the hashes inside the constraints count as fixed code.

The theorem's conditions on the layout of hash calls are shown for this format in section 9 of the inner protocols and in Proposition 1 of graded towers. The mask does not disturb them, since it only prunes walks (Lemma 6).

The child's transcript starts from a constant that is fixed apart from the oracle, so we use the composition theorem in the form of Theorem 5 of the inner protocols. For one shape of table, the reserved calls are a share $\nu\le 2^{-208}$ of the cipher's states. After $T$ classical queries by all parties, extraction then fails with probability at most

```math
T\,(2^{-140}+2^{-208}+2^{-256})+T^2/2^{257}.
```

Passing from there to the real BLAKE3 is a use of the random-oracle heuristic, and the child raises the tower's count of these from three to four. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that the heuristic can fail for a circuit that is able to compute its own challenges. We cannot rule that out by size or depth, since the child's constraints contain BLAKE3's own code, and a short witness is committed in few calls. So we grant the heuristic only case by case, and for the child we rely on four properties. The relation is fixed, and interprets no program. The interactive verifier's tests are equations in a field, and compute no hash. The adders' sums are committed. And the nullifier call's counter, length and flags are wired in, so that no witness can move it into the reserved set. That last property is part of Assumption (bytes)(c), and [a symbolic check](../../code/sets/pruned-epoch-nonspend/child/slice_check.py) confirms it for our constraints.

The resulting bound for the whole tower is in sections 5 and 6 of the short tower, and is summed in section 7 of [the tower design's end-to-end analysis](../systems/tower-design-end-to-end.md). It covers supply integrity for the notes that the adversary names, and not a double spend of an unnamed note. The four uses of the heuristic together assume nearly as much as it concludes. Under three further assumptions, the two are within 2 bits of each other, counted in queries at success probability 1/2 (Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)). What the bound adds is a check on each level's protocol and parameters, against attackers who treat that level's hash as ideal.

For quantum queries, Theorem 1 and Proposition 1 of graded towers give extraction for the child's level alone, with no bound on time. Beside up to $2^{80}$ classical calls, that bound reaches 1 at $2^{68.9}$ queries for the round error $2^{-140}$, and at $2^{78.9}$ for the $2^{-160}$ of the 16,384-row format below. The same page estimates 58 to 63 bits of supply integrity for a graded tower. That takes the second format, and so a value proof of 79 kB. With the first, even at 8 honest attempts at each block's proof in place of 32, its range falls from 60.0–63.4 to 51.9–54.5 bits. The case that gives the 58, in which the reductions pay for explicit circuits, becomes vacuous (section 8 there). For the whole tower of the base configuration there is only [an estimate](../short-proofs/short-tower-block.md) (Appendix A there). It rests on guessed gate costs for the hashes, and at a quarter of the textbook costs it gives nothing useful against attackers who call the cipher, as the child's model allows.

### Hiding the age

A stateless wallet may be rolled back, and so may replay its randomness on a different witness. We therefore ask the prover of $V$ to follow the *mask rule*, named for the random masks that blind $V$ and unrelated to $\mu$. All of its random draws (these masks, its keys and its salts) are jointly a pseudorandom function of the parameters, the statement, the witness including $\pi$, and fresh bits, under a uniform secret key that is used nowhere else.

**Theorem 8 (hiding).** Let $V$ be zero-knowledge and follow the mask rule. Then it hides $\pi$, the ports and $\mu$, and replayed randomness shows at most whether two witnesses are equal. The proof's shape does not depend on the inputs' ages as long as the epoch trees have depth at most 14, the nullifiers are as in Lemma 4, and

```math
C\cdot(\text{number of records})\le R-1.
```

*Proof.* The child, the ports and $\mu$ are all part of the witness, which a zero-knowledge proof hides when its randomness is fresh. By the mask rule, distinct inputs get draws that look independent, while equal inputs repeat the same proof. Under the displayed bound, any $C$ inputs owe at most $R-1$ reads, so by Lemma 4 they fit one table. ∎

The bound allows 1,023 epochs, or 9.96 years, and 13.3 years at $C=3$. [Our prover](../../code/shared/wallet-proof/) hashes its draws from a secret word, a fresh word and a digest of the circuit and the witness, which holds the statement, as the rule asks. The runs of section 8 fix both words so that they can be repeated, and their value proofs therefore hide nothing. That honest proofs pass is sketched in Theorem 1 of [the page on completeness](../systems/honest-prover-completeness.md), whose Appendix A (rows 9 to 12) lists the ways in which our child provers can stop or fail.

Is $V$ zero-knowledge? [The analysis of two masked proofs](../zero-knowledge/masked-proof-hiding.md) treats $V$ and the authority proof, at the shapes of its section 3. Its Theorem 11 holds for any transcript hash and tree hash. It says that proofs on two witnesses of one statement can be told apart only by which inputs repeat, up to a PRF term, a collision term and a statistical term. Its Theorem 14(a) gives zero knowledge up to similar terms, for a simulator that is told which inputs repeat, if the proof's own hash is a random function that no relation computes. Both take a deterministic prover without faults, and a uniform secret word that is used nowhere else and cannot be derived from the witness.

In the tower, however, the level above $V$ proves real calls of that hash, so it cannot take in simulated proofs. For real proofs we assume hiding outright, and what Theorem 8 adds is that one shape serves every age within its bound.

**Assumption (hiding of proofs).** (i) Those two theorems hold for all the shapes of section 8, and a prover that follows the mask rule meets their hypotheses. (ii) Whoever exhibits an efficient adversary that wins a privacy game of this page on real proofs can also exhibit one that wins it about as often when each value proof and authority proof is replaced by its statement, its length, and which inputs repeat.

On real proofs, Theorem 8, part (b) of the main theorem, and Claims 12 and 13 depend on this assumption.

### What time shows

One child can serve all of an epoch's payments from up to eight notes whose ages sum to less than $R$ epochs. But the time and memory that it takes show that sum, or show that no child was cached. [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) demonstrate that remote observers can use the timing of anonymous payments. Delegating the work is no cure, since whoever makes a child learns every nullifier of its notes, which a keyless sync service does not. A delegated prover makes a fresh child for its own job.

A *release rule* can narrow the leak, where to *release* a proof is to hand it to strangers. Every payment has two outputs. For each release the wallet proves a fresh child while the user approves, and fills its table to

```math
(\text{actions}-2)\times(\text{closed epochs})+1
```

rows, for as long as that fits. Session starts, timers and later messages each add a uniform delay below 5 s. With filling, the prover pays for the chain's age rather than its notes' ages, and $\mu$ becomes public. By the times of section 8, any two inputs then cost 0.06, 0.3 and 0.6 s in years 1, 5 and 10 of the chain, plus 7.5 s of delays on average.

The rule is a sketch, and needs filler rows that meet the relation and cost what real rows cost. Take a payment by one wallet alone, with only ordinary spends and outputs and no locked inputs. If tables with equal row counts differ by $x$ seconds in proving time, a uniform delay below 5 s leaves an advantage of $x/5$ per message in telling them apart. [Our timings](../../code/sets/pruned-epoch-nonspend/child/times.out) of real tables with equal row counts differ by up to 5%. In year 10 that is an advantage of 0.6%, or 10% on a device that takes 10 s. That is on top of what leaks through the speed of the *host* (the computer that proves), the time taken to approve and the read session. Waiting for a sync, or overlapping with one, also tells fresh inputs from old.

The alternative is a *deadline*, set by the number of actions, the chain's age and the class of host. If all the work that depends on age comes before the deadline, only overruns show, though an attacker could load the host on purpose.

### Growing past ten years

Theorem 8 limits both the depth of the trees and the number of records. The limit on depth has to be enforced, since one deeper tree would leave every note born before its close without a table. The base configuration's block limit does so. An action takes at least 64 bytes, so under the one-word rule an epoch stores at most $2^{27}$ words, in a tree of [depth at most 13](../../code/sets/pruned-epoch-nonspend/sampler_terms.py). A larger block limit must keep every set below $3\cdot 4^{14}$ words.

Soundness never needs the limit on records, and nothing enforces it. Past it, old inputs need more groups, so the number of actions can show age. A note more than 4,095 epochs old, or 39.9 years, has to wait for a larger table. The verifier [grows slowly](../../code/sets/pruned-epoch-nonspend/verifier_calls.py) with the table:

| Rows | Round error | Verifier's hash calls | Years for four inputs |
| --- | --- | --- | --- |
| $2^{12}$ | $2^{-140}$ | 2,212 | 9.96 |
| $2^{13}$ | $2^{-140}$ | 2,336 | 19.9 |
| $2^{14}$ | $2^{-140}$ | 2,518 | 39.9 |
| $2^{14}$ | $2^{-160}$ | 2,797 | 39.9 |

The games give the chain a life of $2^{24}$ blocks, or 4,096 epochs. No spend in that time owes the last epoch, so four inputs need at most 16,380 reads, which $2^{14}$ rows just cover. The code has the first and last of these formats, and Theorems 1 and 2 of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md) give extraction for the last. It adds a further 5.3 kB to $V$, and a full table takes 3.5 s and 0.5 GB to prove. By Assumption (bytes)(b), formats that one ledger uses must not share counters. Ours put different constants, 0x332 and 0x333, in the top bits of theirs.

A ledger could also grow its table with the chain, by requiring the least of its fixed sizes with $`Ce<R`$. The size then depends only on the public $e$. Lean proves part (a) of the main theorem for our formats of 4,096 and 16,384 rows on one chain, even in one block and under any rule for choosing, with failure probability about $T(2^{-140}+2^{-160})+T^2/2^{256}$ in place of the theorem's. It trusts compiled code for the check of the circuits. We expect such a schedule to need no further use of the heuristic, but have not proved that. Each size is one more circuit for validators to keep.

The verifier can also be shortened. By Theorem 3 of [the page on multilevel Reed–Solomon proofs](../short-proofs/multilevel-reed-solomon-rows.md), combining the codewords with polynomial multipliers lets a code switch hand down one limb per coefficient in place of three. That page prices the change, which lies outside the base configuration and outside Lean.

## 5. Private reads

An epoch tree is too large for a light wallet to download, and asking a server for the gap around a nullifier would give that nullifier away. So the wallet uses PIR. Servers hold four kinds of *PIR table*, all of them functions of the chain:

- Segments of each $F_f$, which take 3.75 GB when coded by their gaps, as [160,000 entries of 23.4 kB](../../code/sets/pruned-epoch-nonspend/read_costs.out). One entry tells whether a word is present, and gives its read if it is not.
- An *index* of an epoch's words, by their top $\log_2n$ bits and a salted 40-bit fingerprint. A *lookup* in it finds the bundle that showed a word.
- Segments of the note tree.
- The bundles.

Entries can be verified, digit for digit, against a Merkle root. But verifying is not enough. A server can damage some of the entries and watch whether the wallet gives up, which tells it whether the wallet asked for one of them. This is known as *selective failure*.

### The checked pass

A *pass* is one batch of private reads from one table. In lattice PIR, the decrypted reply is a scaled copy of the wanted data plus noise. Once the client has decoded and verified its entries, it knows exactly what the scaled data should be, and can subtract it. What remains is the honest noise plus whatever the server added to the honest reply.

The client accepts only if this *residual* is small. If it is small, decoding succeeds whichever entries were asked for. If it is not, the client rejects even when its own entries came out right. So the verdict depends on the noise and on the server's deviation, and not on the entries. It could still leak something about the noise in the query, and the client blurs that with noise of its own. [Colombo et al.](https://eprint.iacr.org/2023/297) check PIR replies with a range test; we carry the idea to a stateless client under ring packing.

We use the one-level PIR with ring packing of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), with the degree 2,048 and the moduli $q=2^{32}-12287$ and $p=256$ of their Table 1. Put $\Delta=\lfloor q/p\rfloor$.

One query selects a set $I$ of at most $m\le 8$ entries, and the reply holds their sum. To let the client separate them, the table holds several *slots* for each entry $X_i$, and slot $j$ is $\xi_i^jX_i$ plus a pad. With two entries, for example, the client removes the pads to get $X_1+X_2$ and $\xi_1X_1+\xi_2X_2$, and solves for both. The arithmetic is in a Galois ring of degree 32 over $`\mathbb{Z}_p`$, and the $\xi_i$ are distinct mod 2, so this Vandermonde system can always be solved. The pads are derived from the hash of the last block that the table covers.

The client draws a fresh secret $\mathbf{s}$ and an error $\mathbf{e}$ from discrete Gaussians with parameters $\sigma_0$ and $\sigma_e$, where the parameter $\sigma$ gives $x$ the weight $\exp(-x^2/2\sigma^2)$. It uploads

```math
\mathbf{w}=-W\mathbf{s}+\mathbf{e}+\Delta 1_I.
```

The matrix $W$ is hashed from the parameters. Its lower rows hold the gadget for the packing keys, so that part of $\mathbf{w}$ encrypts functions of $\mathbf{s}$ under $\mathbf{s}$. This is why we need a *key-dependent* form of Ring-LWE. The query part of $\mathbf{w}$ is rounded to 27 bits, the keys are sent whole, and replies are rounded to 12 bits.

The honest reply is $B\mathbf{w}$. Here $B$ is an integer matrix made from the table, with $BW=\mathrm{Rot}(\mathbf{a})$, the matrix of multiplication by some ring elements $\mathbf{a}$. The client can therefore remove $\mathbf{s}$ from the reply knowing only $\mathbf{a}$. We write $B^{\circ}$ for $B$ centered by a fixed shift, which the client can account for without knowing $B$. A 32-byte *digest* of the table fixes $\mathbf{a}$, the Merkle root, the block that gives the pads, and all the *routing data*, which tell a client which entry it needs.

On a reply, the client adds Gaussian noise $\mathbf{z}$ with parameter $\sigma_z$ on the multiples of $1/2$, decodes, solves for its entries and verifies them. It then encodes them again, summing signed digits over the integers. It accepts exactly if every coordinate of the residual mod $q$ is smaller than $\Delta/2-m$, and any failure aborts the pass.

Each secret is used once, here and in the default mode below. The vectors $\mathbf{s}$, $\mathbf{e}$ and $\mathbf{z}$ come from one seed, which is fixed before the upload. It is a hash of fresh bits, a key derived from the wallet's seed, the parameters, the digests (or, without digests, the $\mathbf{a}$ that the server claims), the set $I$ and all earlier messages.

**Theorem 9 (the checked pass).** Fix the shape of the pass, and model its hashes as random oracles. Suppose that:

- the digest is that of the chain's table, and is fixed before the query, though the table may depend on $W$;
- no row of $W$ is used twice under one $\mathbf{s}$;
- the table has at most $2^{21}$ entries, which is $2^{10}$ ring samples of 2,048 rows each;
- $\Vert B^{\circ}\Vert_2\le\theta$ and $\sigma_0^{-2}\ge 2(\sigma_e^{-2}+\theta^2\sigma_z^{-2})$;
- $\sigma_0$ is at least $\sqrt{2}$ times the smoothing parameter, in the same units and at the error of Appendix A.4.

Then for any reply, the entries that the client accepts are true, unless the binding of a hash is broken. The advantage in telling the upload and verdict for $I$ from those for the empty set is at most the sum of: twice the advantage against key-dependent Ring-LWE, with $2^{70}$ more running time; $2^{-118}$; the probability of breaking that binding; and the probability of guessing the seed or its input.

Appendix A.4 has the proof, and states the assumption. Its Lemma 10 gives $\theta\le 1.85\cdot 10^5$ for the first three kinds of table, if they have $2^{15}$ to $2^{18.3}$ entries in at most 64 blocks and there are fewer than $2^{40}$ valid headers. Smaller tables are filled up with entries that hold only pads. An epoch tree with eight slots [fits](../../code/sets/pruned-epoch-nonspend/noise.out) up to about 140 payments per second. The bound fails with probability $2^{-126}$, plus $2^{-63}$ once over the choice of $W$. It does not cover the tables of bundles.

The theorem takes the Gaussians to be exact and $W$ to be uniform mod $q$. A sampler at distance $\eta'$ adds $2\eta'$ per draw. The largest table of Lemma 10 [needs](../../code/sets/pruned-epoch-nonspend/sampler_terms.py) fewer than $2^{19}$ draws, so $\eta'\le 2^{-138}$ keeps this term below $2^{-118}$. Our code draws $W$ by rejection. But it draws $\mathbf{s}$ and $\mathbf{e}$ from tables of 63-bit thresholds, at distances of about $2^{-61}$ and $2^{-59}$, and for $\mathbf{z}$ it rounds normal variables made from 53 bits, so it does not reach that distance.

If the wallet's seed, the derived key and the pass's seed have 256 bits and are used only inside oracle inputs, the guessing term is at most $T2^{-254}$ after $T$ classical queries by all parties. The reduction stores a covariance matrix of up to about $2^{42}$ entries. A shape chosen after $W$ is known costs nothing if every shape uses the first rows of one stack of masks, as in our code. Otherwise the Ring-LWE term is summed over the shapes, as in Lemma 14.

At $\theta=1.85\cdot 10^5$, the parameters 3.2, 11.7 and $2^{19.8}$ for $\mathbf{s}$, $\mathbf{e}$ and $\mathbf{z}$ [meet the conditions](../../code/sets/pruned-epoch-nonspend/noise.py), and 3.2 is the least value, in tenths, that meets the last one. Ignoring key dependence, the core-SVP estimate [gives this instance](../../code/sets/pruned-epoch-nonspend/lattice_sizes.py) a block size of 746, against 624 for ML-DSA-65 and 863 for ML-DSA-87.

### Where a digest could come from

The theorem needs the true digest, and a false one leaks more than having none. [Dietz and Tessaro](https://eprint.iacr.org/2023/1804) study PIR under such malicious digests. A plain Merkle root will not serve, because a client cannot check $\mathbf{a}$ against it, and neither will a header field that consensus does not check. Here are four possibilities. None is part of the base configuration, and this page proves none of them secure. The costs are from [our cost model](../../code/sets/pruned-epoch-nonspend/read_costs.py), at 100 payments per second and without any tables for discovery.

- **Validators compute it.** This puts PIR arithmetic in consensus. It costs each validator 2.1 µs per payment for epoch trees, or 5.9 µs for three tables built once per epoch. Refreshing the open epoch's tables every 64 blocks adds 130 µs, and every 8 blocks 1,060 µs.
- **A quorum signs it.** Each signer does the same work, which is 0.11 of a core with a refresh every 8 blocks. The wallet trusts the quorum.
- **A proof ties it to the chain.** [Private batch lookup](../delivery/private-batch-lookup.md) develops this idea, for its own pass. Payments stop if nobody proves, or if junk swells a table past the shapes for which proofs exist.
- **No digest, but two fixed servers, one of them honest.** The wallet reads in the default mode below from both, at twice the traffic and work. It cannot check routing data, so it routes each server's reads by that server's own. If the two entries differ, it keeps one that verifies and holds what it asked for, and goes on as usual, since giving up would expose it to selective failure. Either server can stall it by not replying. An index answer cannot be verified, so the wallet follows a hit from either server, and a liar can plant hits but not hide them.

A digest for the epoch trees alone removes only lies about $F_f$. Removing all the lies of Claim 13 below takes digests for every table.

### The default mode

The checked pass is our *checked mode*. Without digests we use the *default mode*, a two-level PIR that Appendix A.4 specifies. It is unchecked, and spends a separate secret on each read. Its ring parameters and its Gaussian width $\sqrt{\pi/2}$ are those of Sabhnani and Wu's Table 1, while the rounding and the two levels are ours. They chose the degree and the width as the smallest that give at least 128 bits of classical security under the lattice estimator. The core-SVP estimate gives a block size of 599, which counts [the primal attack alone](../../conventions.md#the-two-formulas). A coefficient of the secret is 0 [with probability 0.79](../../code/sets/pruned-epoch-nonspend/sampler_terms.py). That is sparser than any secret that our conventions price against hybrid attacks, and those attacks on it are not priced here.

Its index is different too. The chain's tip and the word are hashed to three 8-byte cells, which sum to a mask plus the word's position. Any other sum is a miss.

### A sync session

A *session* strings passes together. [The code](../../code/sets/pruned-epoch-nonspend/reads/) has single passes in both modes, and the session is specified here and in Appendix A.5.

The wallet takes the target height from its clock and picks a server at random. It keeps a *cursor*, the first epoch that it has not finished, and does the following for each epoch $f$ from there on.

1. It looks up $`\mathrm{nf}_f`$ in the index, for each unspent note.
2. It fetches the bundles and note-tree leaves for any hits, and for *receipts*, the notes that discovery hands over. It *credits* a note once it has seen its commitment in the note tree, and *marks* it spent once it has seen the spend.
3. It fetches its reads of $F_f$. In the default mode it waits until 704 blocks after the set was closed, though a wallet that wants to pay reads it from 512.

If these steps turn up new notes, it takes another *turn* of them. A pass's requests are padded with dummies, to 8, 4 or 2 according to their kind and beyond that to a power of two, and the dummies are verified like real requests. In the default mode a payment has a session of its own, of public range and size, which tests only its inputs, in the open epochs and the newest tree.

The next three results are for the one-word rule, and share these hypotheses. Headers are true, there is no double spend, and no collision or preimage of zero is found. Nobody shows a nullifier of one of the wallet's mined notes without spending that note. (We prove this for [the tower design](../systems/tower-specification.md), leaving out its option of *virtual actions*, the valueless ones that a payment protocol may add.) Reorganizations are shallower than 100 blocks. The wallet's clock is within 40 blocks of the truth, and the adversary cannot set it. Proofs are hiding, and releases hide their work by a deadline. Change goes into the fee note.

So the analysis does not cover the release rule, which blurs time in place of a deadline and makes change an ordinary output. There, change would be a receipt like any other, which a server could hide until a rescan, and the shown pair alone would mark a spend.

**Theorem 11 (sessions).** (a) No servers can cause a false credit (of a commitment that is not a leaf), a false spent mark or a false read. When the wallet loads its cache, every spend of a credited note below the cursor is marked, and its change in the fee note is accounted for. Above the cursor, in the default mode, a finished session can leave a credited note that was spent unmarked and free of debts (Appendix A.5) only if the spend is less than $E+744=4{,}840$ blocks old.

We sketch two more parts. They take Assumption (discovery) of Appendix A.5, five conditions on the payment protocol, as a hypothesis.

(b) A session on true tables ends with the wallet's exact state at their last block, except for receipts that were hidden earlier and notes that discovery hands over late. A payment's session on true tables passes no spent input.

(c) With one honest server that answers each retry with positive probability, and in the checked mode a source of digests, every note is eventually served, though a receipt that was hidden earlier only after a rescan, and the wallet can pay once it has synced.

Appendix A.5 proves (a), and gives the sketches of (b), (c) and the next two claims.

**Claim 12 (leakage; sketch).** Suppose that every private table is checked under its true digest, including those of discovery, for which we have no norm bound. Or suppose, in the default mode, that every reply is true or missing. Then beyond what the ledger and the payment protocol leak, all other parties together learn:

- the wallet's network endpoint, the time, and its clock offset;
- the block and the range of headers that it reads, the kind of session, and its epochs;
- aborts, forks, and the release that each of them delays;
- whether it repeats both its randomness and its requests, and whether it reads before a first payment;
- its counts of requests by kind, and its number of turns, where these exceed the padding;
- in the default mode, whether a payment's inputs had been credited.

The error has a Ring-LWE term for each round and shape, terms for the PRF, hiding and binding, the $2^{-118}$ of Theorem 9 for each checked pass, the $2^{-126}$ and $2^{-63}$ of Lemma 10, and a timing term for releases, which is the probability of overrunning the deadline. With the release rule in place of a deadline we would expect that term to be the advantage per message of section 4, which would dominate the others. The checked mode adds $2^{-40}$ for each lookup, each discarded block, and each word that an attacker grinds into the lookup's bucket. Samplers that are not exact add the terms given after Theorem 9 and before Lemma 14. The default mode adds about $2^{-34}$ per read (Lemma 15) and $n2^{-64}$ per lookup, which is $2^{-37}$ at 100 payments per second.

Everything here beyond endpoint, time, epochs and counts exceeds the strict list. When the server lies to a wallet in the default mode, it learns more.

**Claim 13 (lying servers in the default mode; sketch).** Suppose that uploads are private (Lemma 14), and that no word is released for the first time in the middle of a read. Then an index lookup of a word that the adversary cannot compute adds nothing to what that word's read in $F_f$ shows, up to an error of $n2^{-64}$, with $n$ taken from the headers. Everything else leaks through the wallet's visible reactions. If these can take $v$ values, an efficiently decidable event has probability at most $v$ times the sum of its probability on simulated uploads and the error of that simulation.

So within the padding, $j$ sessions leak $\log_2(j+1)$ bits about each entry that the wallet wants. The bits add up over entries, and start afresh with each payment, rollback, restore or reorganization. Given enough of those, a server finds any position in a table of $N$ entries in $O(\log N)$ rounds.

Here is what a lying server can do with this.

- **Testing for a nullifier it knows.** The server corrupts the single entry of $F_f$ that would hold the word. The wallet's cursor then halts at $f$ if and only if that entry was requested by the wallet or by one of its dummies. For nullifiers it has not seen, it can corrupt part of the tree, and a pass of eight requests then reveals one bit about all eight together.
- **Learning ages and spends.** Each session draws new dummies, but a real request is repeated until it succeeds. Corrupting the same part of $F_f$ across several sessions therefore reveals whether some note of the wallet owes a read there, and repeating this for several values of $f$ dates the notes. If the server denies every index hit, each spend by the wallet itself first appears as a member of $F_f$, which forces another turn in that epoch.
- **Delaying funds.** By denying hits the server also leaves change in the fee note uncredited. The spend appears in the read of $F_f$ within 4,840 blocks (4.2 days), but the bundle is reached only through a hit, so the change must wait until a server answers. Receipts never handed over by discovery remain hidden until a rescan. A planted hit on a word known to the server delays any payment from that note.
- **Identifying a payer.** It denies that a spend happened, and breaks off syncs before they reach the tree that holds it. A wallet that lacks the mark may spend the note again until it owes a read of that tree, which is at most $E+L=4{,}608$ blocks after the first spend. The new version repeats a nullifier of the mined one, which ties the two payments together for the payee and anyone else who sees it. For a wallet that has been offline since the spend, lying in the one session before its next payment can be enough.

We expect all of this to be of the kind that the wide list allows, but have not proved it.

Two questions remain. Must every rule for paying that makes few lookups on a public schedule, and lists nothing in the clear, show whether an input's age passes some threshold? And if every table has a true digest and discovery hands over all of the wallet's own notes, can a session of one padded batch per epoch stay within the lists of section 1? Ours exceeds the strict list in its reading of a block, its separate session for a payment, its grouping of requests and its discovery. Waiting for a fresh note, payments that are planned but not sent, words that are never mined, unpadded time, age past capacity and aimed dust (tiny payments made to probe a wallet) can add to the excess, and there may be more.

Strangers can raise costs as well. The tables' sizes follow the largest bundle or index bucket, which affects every wallet. And dust adds to its victim's traffic, which is linear in the notes held: [our cost model](../../code/sets/pruned-epoch-nonspend/read_costs.py) gives 130–250 MB per day of checked reads for 1,000 notes.

### Doing without private reads

A *scanning wallet* downloads every block body anyway, in order to find its payments, so it can build the epoch trees itself. A process without keys fetches blocks on a clock, checks every anchor but no proof, and hands the blocks over. The wallet takes its own paths and reads from them, and checks each before use. Its requests carry only a public cursor.

At one payment per second, with bodies of 2,272 bytes, a day brings [198 MB of bodies and headers](../systems/payment-layer-costs.md), and a restore reads 72 GB of bodies per year of age, from an archive. [The part that builds the trees](../../code/sets/pruned-epoch-nonspend/streaming/) takes [0.2 core-seconds](../../code/sets/pruned-epoch-nonspend/files/times.out) per epoch at that load, far less than [trying the memos](../delivery/trial-decapsulation.md). [Its tests](../../code/sets/pruned-epoch-nonspend/streaming/wallet_test.out), on toy headers and short epochs, found no wrong read after 700 false blocks, 498 reorganizations and 956 forced crashes.

Scanning has leaks of its own. The fetching process shares a host with the wallet, and a note costs its owner more work than a stranger's entry does. So small delays in the requests can show that a payment arrived, the more surely the more of them a server averages. A wallet that falls behind its declared pace shows it outright, so dust can link an address to a client. Rescans show, and a crash can show the wallet's birthday, the height from which it scans. A wallet that checks no proofs also believes any blocks that carry work. A server that mines a private fork, in which an invalid block spends the inputs of a pending payment, can make it pay the same debt again from other notes, and both payments are valid on the true chain. (Validating blocks in full stops this, but in some cases a fork of valid blocks has the same effect.) Under the wallet rules of [the recursive design's specification](../systems/recursive-design-specification.md) ten private blocks are enough, or one after a restore. Its Appendix G argues these faults from the rules, and adds that dust can fill the disk.

## 6. Bounds in other models

Theorem 2 counts reads. Two conjectures ask how cheap a read can be, first for the verifier and then for the wallet.

**Hash calls.** Suppose that the verifier ties one hash call to another only by copying its 32-byte output, as in a Merkle tree. We conjecture that a read with soundness error $n2^{-256}$ then needs about $`\log_{167/32}n`$ calls of 167 bytes. That is 11 at $n=0.92\cdot 10^8$, against our 14. Theorem 1(b) of [the lower bounds for absence](absence-oracle-floors.md) proves an asymptotic bound with the same base, for deterministic verifiers.

**Private status without public-key tools.** Suppose that a wallet wants to learn whether its note is spent, and that all the servers together must not be able to tell which bundle spent it. We conjecture that statistical privacy needs an average download of $1/\ln 2\approx 1.44$ bits for each bundle of every epoch, and that a random oracle still leaves that cost for one epoch. Theorem 13(b) of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md) proves the first of these for one epoch and perfect privacy, if no spend is missed and false alarms tend to zero. Our lattice PIR lies outside both models.

## 7. Alternatives

The child can be compared with four other ways to prove history. For the first two we take [the size of $V$](../../code/sets/pruned-epoch-nonspend/designs.py) from the shortest shape that fits the *blocks* of its table. A block holds one BLAKE3 call or, in the second way, 78 limbs of the child's rows. Past about 3,500 blocks the proof takes [wider shapes](../../code/shared/wallet-proof/) than its theorem and Lean's verifier cover.

![The value proof's size against the age that it can hide. Two alternatives grow with age and pass the child within the first year, while the child stays at 73 kB with 4,096 rows and 79 kB with 16,384.](figures/pruned-epoch-nonspend-1.svg)

*Figure 1. Ages are for four inputs. The level lines end at the reach of each table.*

**Reads as ordinary constraints.** This needs no further use of the random-oracle heuristic. With epoch trees under BLAKE3, the hash that $V$ proves, a read takes 33 calls. [We built](../../code/sets/pruned-epoch-nonspend/value/proofs.out) $V$ with 64 and with 96 reads, at 70.6 and 81.0 kB, so this way is larger than ours past two months of age. Built for ages of 1, 5 and 10 years, it has 150, 390 and 630 kB, and [takes](../../code/sets/pruned-epoch-nonspend/value/times.out) 0.4, 1.6 and 3.3 s to prove with GFNI. Part of that growth is due to the format's 16-bit symbols, which cap the length of the code. Growth with the square root of the number of blocks would give 140, 290 and 400 kB.

**Uncommitted layers in the value proof.** Here $V$ does what the child does: it commits only to the inputs of the Keccak calls, and proves their rounds by sumchecks, now masked. This too avoids the extra use of the heuristic. We estimate 86, 153 and 227 kB at the same ages, which is larger than our design past half a year.

**Posted facts.** A wallet could record its progress on chain. A hidden action of value 0 proves $\kappa$ reads and posts "the same note, unspent up to epoch $f$", and a later spend starts from there. But an age past $\kappa$ shows in the number of actions, unless everyone pads. Whether chains of such facts compose soundly with the ledger is open.

**No oracle inside any circuit.** Validators could derive every challenge, the child's included, outside the circuit, from one digest per round kept on chain, as in [the logged design](../systems/logged-design.md). Anchors then have to stay on chain too. Rewinding might prove supply integrity against classical attackers, as it does in [a related ledger theorem](../systems/ledger-theorem-no-oracle.md), but for the tower that is open, and so is how to merge or lift such proofs.

## 8. Measurements and estimates

### The proofs

Times are for one core of a Xeon 8488C, in two builds: *GFNI* (AVX-512 with the GFNI instructions, the default) and *AVX2*.

The value and authority proofs are those of Appendix B of [the page on the tower's block proof](../short-proofs/short-tower-block.md), with $C=4$. [Our program](../../code/sets/pruned-epoch-nonspend/value/) compiles their circuits, fills them from sample payments and proves them, for these [sizes](../../code/sets/pruned-epoch-nonspend/value/proofs.out) and [times](../../code/sets/pruned-epoch-nonspend/value/times.out). The ledger fixes the second circuit and the last.

| Proof | kB | Hash calls to verify | Seconds to prove: GFNI, AVX2 |
| --- | --- | --- | --- |
| Value proof without history | 38.7 | 386 | 0.03, 0.11 |
| Value proof with the child | 73.3 | 670 | 0.09, 0.28 |
| The same, with the 16,384-row child | 78.6 | 715 | 0.10, 0.31 |
| Authority proof | 72.0 | 653 | 0.09, 0.28 |

The 16,384-row child is itself 168 kB.

[The times](../../code/sets/pruned-epoch-nonspend/child/times.out) of [the child's two provers](../../code/sets/pruned-epoch-nonspend/child/) are warm medians on synthetic paths of full depth. The provers are not constant-time.

![The child's proving time against the summed age of its notes. It grows almost linearly, from 0.04 s at one year to 0.84 s at forty with the fast prover, and is a little over twice that with AVX2.](figures/pruned-epoch-nonspend-2.svg)

*Figure 2. The child's proving time. The curves bend because the encoding rounds up to powers of two.*

The fast prover takes 14 ms for an empty child, 39 ms for one note-year, 0.30 s for ten, and 0.84 s and 0.14 GB for a full table. With AVX2 these become 27 ms, 83 ms, 0.65 s and 1.9 s. The reference prover takes 18 ms, 46 ms, 0.37 s and 1.2 s. A process's first proof takes the fast prover up to about 30 ms more, or 50 ms with AVX2. In the 16,384-row format the fast prover takes 0.01, 0.27, 1.1 and 3.5 s at 0, 10, 40 and 160 note-years. So four times the capacity costs nothing at ten note-years, and a third more at forty.

With a full 4,096-row child, a group's three proofs add up to about 1 s.

### Whole chains

[The tower design's ledger](../../code/systems/tower-specification/) runs chains from genesis under the one-word rule, with real proofs at all four levels. In [a chain of 9.9 years](../../code/systems/tower-specification/chain_10_years.out), one group spends four notes from the first epoch, with 4,068 reads. In [a chain of 13.0 years](../../code/systems/tower-specification/chain_13_years.out), three such notes take 4,008 reads, and four no longer fit in one group. Old notes or new, a group uploads 145 kB, and the block proof takes about 95 kB.

Spends are mined after drops, reorganizations, raised fees and a restore from the seed. Second spends by clones, expired versions and proofs on false witnesses are refused, and a wallet that is served a false path or read releases nothing. In each chain one epoch is filled at 80 payments per second, with 98 million words, and the others are small. The blocks that fill them carry no proofs. Wallets read the trees in the clear and get their notes from a common mailbox, so these runs leave out private reads, sessions and discovery. A header is reduced to its three words for the ledger, and no proof is lifted.

### The epoch trees

A validator sorts an epoch's words as they arrive, in runs of $2^{20}$ that need two buffers of 34 MB. It keeps the runs on disk, and merges them into the tree at the close. At 100 payments per second [this takes](../../code/sets/pruned-epoch-nonspend/files/times.out) 7 core-seconds during the epoch and 12 at its close with AVX-512, or 14 with AVX2. Words ground to share their top 24 bits take about as long.

### The private reads

Here is a day's traffic for a wallet with eight notes that syncs one to three times, its own bundles included. The server's core-seconds are in parentheses, and headers add 1.7 MB.

| MB per day, by payments per second | 1 | 100 |
| --- | --- | --- |
| [Default mode](../../code/sets/pruned-epoch-nonspend/default_costs.py) | 1.5–3.5 (1.5–3.2) | 2.2–4.9 (4–9) |
| [Checked mode](../../code/sets/pruned-epoch-nonspend/read_costs.py) | 1.6–3.8 (0.02–0.05) | 5.2–11.9 (0.8–1.8) |

Both lines come from cost models. They use measured speeds of the server, with 32 queries sharing each scan of a table in [the checked mode](../../code/sets/pruned-epoch-nonspend/reads/server_rates.out), and 64 in [the default mode](../../code/shared/wallet-reads/real_reads.out), where the processor is a Xeon 8375C. A query served alone costs five to eleven times as much. The server's seconds leave out building the tables, and those of the open epoch are built again at each refresh.

Both models take bundles of 412 bytes, with a 64-byte memo. The 2,272-byte payments of section 5 would make the tables of bundles more than five times as large, and would not fit one entry of the default mode. Without the bundles, which Lemma 10 does not cover, the checked figure at 100 per second is 3.7–8.3 MB.

[At full size](../../code/sets/pruned-epoch-nonspend/reads/full_size.out), reading 14 entries from one epoch tree takes 3.3 MB and 5.2 s of unshared server time in the default mode, where the model, which spends more memory on narrower blocks, gives 2.8 MB. The checked mode, with simplified samplers and four queries sharing each scan, takes 4.1 MB and 2.3 s, against the model's 3.7 MB. Building the tree's tables took 39 s in the default mode and 72 s checked, and the wallet's queries and decoding took 19 and 26 ms.

The same models also yield the figures below, all at 100 payments per second:

- **A year asleep**, with eight notes, costs 310 MB of private reads, or 650 MB checked, and 631 MB of headers. In the clear, one note's 103 reads would be only 149 kB.
- **A restore** of up to eight notes after ten years costs 3.1 GB and 5,800 s of server time in the default mode, beside 6.3 GB of headers. Discovery by scanning adds 7 TB per year of age. [The payment layer's costs](../systems/payment-layer-costs.md) compare that with payment protocols that discover notes by private reads, which we have not composed with these sessions.
- **A server's storage** grows each year by 0.4 TB of epoch trees, and by 5 TB of checked tables (without the bundles) or 9 TB of tables for the default mode, unless they are rebuilt on demand. Nothing in the protocol pays for this.

## 9. What Lean proves

[This page's Lean folder](../../lean/sets/pruned-epoch-nonspend/) proves Theorem 1, Lemma 3 and parts (1) to (3) of Theorem 2. It does so for both rules, with the trees, records and hash of section 3 on bytes (`oneWord_double_spend`, `twoWord_double_spend`). The kernel also checks the hash against the RFC's test vectors and our code, runs sample chains, and finds a double spend when a rule or a record is weakened.

[The shared ledger](../../lean/shared/recursive-ledger/) treats the child's relation. A table that meets the constraints and the tests of $V$ admits no second spend, in the sense of Theorem 1(i), unless $H$ collides or gives 0 on inputs from the table and the epoch trees (`end_bytes`). Honest reads for up to eight notes, in trees of depth at most 14, fill any table that has one row more than there are reads (`child_complete`). That gives the capacity in the main theorem (`cap_table`), and our folder has an instance with four notes and 1,023 epochs (`full_table`).

[The tower's history folder](../../lean/shared/tower-history/) proves part (a) of the main theorem, trusting compiled code for the mechanical check. Except with the probability stated there, a witness whose reserved calls were all queried has exactly one accepted transcript among the queries, with one erasure decoding (`history_extract`, with `HiddenChild.run_one` from the shared ledger), and the result is one of at most 33 tables near the first commitment (`list33`, `mca_hcChild`). Given witnesses, `imageBase_endK` carries this to the ledger under the one-word rule. The decoder is a relation, with no program or cost. The check is a Boolean test of the circuit files, which [the page on the tower's machine checks](../systems/proof-tower-machine-checks.md) describes. The theorem on two sizes of table (`epoch_know`, section 4) has the same form, and [its tests pass](../../code/sets/pruned-epoch-nonspend/value/checks.out).

For private reads, Lean has [the algebra of the checked pass](../../lean/delivery/private-batch-lookup/) (`syndrome`, `verdict`). The shared ledger has a model of sessions without dummies, pointers, a clock or late notes. There no servers cause a false credit, mark or read (`ReadSession.safeK`), which is Theorem 11(a) without its bound of 4,840 blocks, and true servers give the exact credits (`ReadSession.scanK`). The model is handed the true roots and fork point, counts any stored nullifier as a spend, and stops an epoch after $2E+2$ turns, which is enough for `scanK`. It assumes true and complete discovery, birth before spend, bounded sizes, and no double spend, collision or preimage of zero. Its instances are toy chains: one meets these hypotheses in the kernel (`SmallChains.safe_met`, `scan_met`), and one is run as compiled code.

None of these proofs covers leakage, quantum attackers, or the acceptance of honest proofs.

## 10. Related work

Zcash's nullifier set comes from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose the evolving nullifiers that let validators prune it. [Lee et al.](https://eprint.iacr.org/2013/317) use a pair of tags and two live sets for anonymous subscriptions, much like our window. [Buldas, Laud and Lipmaa](https://eprint.iacr.org/2000/027) study proofs of absence in hash trees. [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) describe earlier designs that prove absence under every root since a note's birth, crediting design notes for [Miden](https://polygon.technology/blog/polygon-miden-state-model) and [Aztec](https://forum.aztec.network/t/global-state-epochs/2704), and avoid the need with accounts. [Cachin and Wicht](https://eprint.iacr.org/2025/1124) instead put outputs in bins, and prune a bin once all of it is spent.

[Kim et al.](https://eprint.iacr.org/2025/767) wrap an incremental proof to hide its length, and [Thomas et al.](https://eprint.iacr.org/2025/1969) weigh padding, posting progress and folding when a long list must be checked privately. Several provers pay only for what they use: those of [Choudhuri et al.](https://eprint.iacr.org/2023/902), [Arun and Setty](https://eprint.iacr.org/2024/1605), [Hemo et al.](https://eprint.iacr.org/2025/917), and [Kothapalli, Sridhar and Zapico](https://eprint.iacr.org/2026/2143). [Xie et al.](https://eprint.iacr.org/2019/317) prove uncommitted layers in linear time, and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) verify such a proof of hashing inside an outer proof, as we do.

Theorem 9 combines the range test of [Colombo et al.](https://eprint.iacr.org/2023/297) with the analysis of leaked errors by [Döttling et al.](https://eprint.iacr.org/2023/404) and by [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623). A client with storage can check the server's linear map instead, as in the schemes of [de Castro and Lee](https://eprint.iacr.org/2024/341), [Rathee, Lee and Popa](https://eprint.iacr.org/2025/1714), and, under this packing, [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2026/1934). [Lu, Li and Wang](https://eprint.iacr.org/2026/1077) and [Guskind et al.](https://eprint.iacr.org/2026/1651) verify tables that change, and [Falk, Mishra and Shtepel](https://eprint.iacr.org/2024/964) put a coded table under a Merkle root. Our recovery of several entries from their sums is related to the ciphertext compression of [Fleischhacker, Larsen and Simkin](https://eprint.iacr.org/2022/1413) and of [Bienstock, Patel, Seo and Yeo](https://eprint.iacr.org/2024/215). In the spirit of section 6, [Haitner, Hoch and Segev](https://eprint.iacr.org/2007/351) prove a linear lower bound on communication for a class of black-box PIR schemes from trapdoor permutations, and [Dujmovic and Hajiabadi](https://eprint.iacr.org/2024/694) prove one on public-key operations for PIR without preprocessing.

## 11. Open points

- **Digests.** Can any source of section 5 be proved secure, at a cost near that of the reads? Without one, a wallet has to live with the leaks of Claim 13, or scan.
- **Timing.** The release rule has no proof, and tying releases to a public clock would link them.
- **The session.** How does it compose with the ledger's rules for light wallets, and with change as an ordinary output?
- **The mask.** Is Lemma 6 worth its trouble? A tree whose calls were not tagged by place could repeat subtrees with no mask at all, and the tags gain only 0.1 bit in the classical bound.

## Appendix A. Proofs

Letters introduced here are local to their subsection.

### A.1 Theorem 2

*Proof.* (1) Mine the version with anchor $h$ at height $\mathrm{last}(h)$. Every tree owed at $h'$ was closed before then, so only a shared word can refuse the second spend. With a life of $2E-1$ blocks and $L\ge 1$, this applies to $h'=h+2E$, so $D>2E$.

(2) Put $\delta=\tau+L$, and suppose that $`D<2\delta`$. Say that two anchors *meet* if their versions share a word. By (1), anchors at most $\delta$ apart meet, while anchors at least $2\delta-1$ apart do not. Let $h\ge\delta$ meet $h+\delta$ in the word $g$. The other word of $h+\delta$ must be the one that it shares with $h+2\delta$, and $h+1$ is too far from there to show it. So $h+1$ meets $h+\delta$ in $g$. It needs its other word to meet $h+1-\delta$, which is too far from $h+\delta$ to show $g$. So it meets $h+1+\delta$ in $g$. By induction $g$ is shown forever, a contradiction.

(3) Take $j$ anchors, spaced $D$ apart from the note's birth on. A version at any of them may have been mined. They share no word with each other or with the present version, and a read tests only one word.

For (4) and (5), shift the heights by $L-c$, so that the anchors of epoch $e$ are $eE+L,\dots,(e+1)E+L-1$. The last of them has the shortest life, so $\tau+L=E$ makes their last valid height $(e+2)E-1$.

(4) A word stored at height $t$ is in no tree that anchor $t+L$ reads, so it must stay in the window until that version expires. That anchor has epoch $\lfloor t/E\rfloor$, and its version expires at the end of the next epoch. So at the last height of epoch $e+1$ the window holds a word of every action mined in epochs $e$ and $e+1$.

(5) Call a date *unread* if a late spend reads no tree on it. A version of epoch $e$ stores only words dated $e$ or $e+1$, so two adjacent dates cannot both be unread. If $f$ and $f+2$ are unread, the trees on date $f+1$ must hold a word from every mined version of epochs $f$ and $f+1$. These can lie at any of the $3E-L-1$ heights from $fE+L+1$ to $(f+3)E-1$, so if a tree spans fewer blocks, two are needed. A gap of $j$ between consecutive unread dates thus costs $\max(2,j-1)\ge 2j/3$ reads.

Now let only two epochs be consulted, with one tree per date. Versions of epoch $y+1$ live into epoch $y+2$, when epoch $y$ is no longer consulted. So whatever versions of epochs $y-1$ and $y$ store during epoch $y$ must lie in trees that the first anchor of epoch $y+1$ reads. Those trees are closed by the end of epoch $y$, on dates in $`\{y-1,y\}`$ and $`\{y,y+1\}`$ respectively. They hold words stored in epoch $y$, so they are closed in that epoch. Every epoch thus closes at least one such tree, and with one tree per date, epochs 1 to $N$ close at most $N+2$. So all but two epochs close a single one, whose date is then $y$. It alone records the versions of epoch $y-1$ that were mined at the end of epoch $y$, so every late spend reads it. ∎

### A.2 Lemma 4

*Proof.* Write $+$ for XOR. Each row has a *live* bit, and we first show that a live row is a read.

The adders' constraints force their carries, so the row computes $`\mathrm{nf}_f`$ under its chaining value $\chi$. In the Keccak inputs the capacity is 0, and the domains, the padding and the key fields of leaves and nodes are constants times the live bit. The record's key field names its predecessor, and $f$ and $\mathrm{lo}$ are fixed three-byte fields of its input.

Calls are linked by constraints (selector) × (output + an input word of another call) = 0, so an odd sum of selectors forces at least one equality. A call has selectors that point up, to the next call, and one that points to the record. Together they sum to the upward selectors of the call below, or at the leaf to the live bit. The first call whose upward sum is even therefore links to the record, and there is one, since the last node has no upward selectors. Likewise three bits that sum to the live bit pick neighbors $`(z_i,z_{i+1})`$ in the leaf. Both borrow chains start at 0 and end at the live bit, so $`z_i<\mathrm{nf}_f<z_{i+1}`$.

Next we chain the reads into runs. Row $i$ has bit vectors $\mathrm{id}(i)$, $\mathrm{st}(i)$ and $\mathrm{en}(i)$, whose bit $j$ says that the row is inside, starts or ends run $j$. With row $R$ taken as zero, they obey

```math
\mathrm{id}(i+1)+\mathrm{st}(i+1)=\mathrm{id}(i)+\mathrm{en}(i),\qquad\sum_i\mathrm{st}(i)=\mathrm{on}.
```

Bit $j$ of $\mathrm{id}$ forces a live row with $\chi=\chi_j$. Bit $j$ of $\mathrm{st}$ forces that bit of $\mathrm{id}$ and the record $\mathrm{hist}$, and bit $j$ of $\mathrm{en}$ forces $`\mathrm{lo}=\mathrm{lo}_j`$. A live row's record is either $\mathrm{hist}$ or the predecessor named in the row before. If $`\mathrm{on}_j=1`$, run $j$ has a start. From its last start, bit $j$ of $\mathrm{id}$ stays 1 until an end, which must come before row $R$. From the last $\mathrm{hist}$ among these rows, they form a run that ends at $`\mathrm{lo}_j`$. The tests of $V$ tie that run to the spend.

Conversely, lay the notes' runs end to end in rows 0 to $u-1$. Every row $i+1$ holds a copy of the predecessor named in row $i$, whether it is live or not. In a row that is not live, no other constraint reads that copy or the row's own predecessor field. So let row $u$ hold the copy and zeros, and let all later rows be zero. This needs $u\le R-1$. ∎

### A.3 Theorem 7

**The rounds.** Write $`\mathbb{F}_{2^{64}}=\mathbb{F}_2(X)`$ and $`K=\mathbb{F}_{2^{64}}(Y)`$. In steps 1 and 2, a round starts from a claim $v=\sum_jw_jg(n_j)$ about a polynomial $g$ of degree $a\le 6$, with nodes $n_j$ and weights $w_j$ that sum to 1. Put $p_i=\sum_jw_jn_j^i$. The prover sends coefficients $h_1,\dots,h_a$, and the claim fixes $h_0=v+\sum p_ih_i$. The verifier draws $y$, and the new claim is $h(y)$. The steps of section 4 are then as follows.

0. A challenge $`\zeta\notin\{0,1\}`$ gives the weights. The 12 bits of a constraint's row and the 8 bits of its place in the row get the powers $\zeta^{2^i}$. The limbs at a place get $Y^j\zeta^{2^{20}i}$ for $`i,j<3`$, and their bits get $X^i$.
1. The rounds have degree 2, and terms that involve the next row or the sum over rows carry public tables. At the end both factors are sent, and one challenge merges them.
2. A layer has rounds of degree 2 on the 12 + 4 bits that name a row and a call, then seven of degree 3 and one of degree 6. Five values are sent and merged by one challenge, and the weights are pulled back through Keccak's linear map.
3. Each of fifteen quadratic rounds sends $h_0$ and $h_2$, and the claim fixes $h_1$. The folds do the same. A test against the table of weights follows.
4. Each 64-bit symbol is read as two over $`\mathbb{F}_{2^{32}}`$. The prover sends 32 values. The verifier maps them by a fixed Moore matrix to $`y_0,\dots,y_{31}`$, and one challenge $\sigma$ batches these as $\sum_j(\sigma y_j)^{2^j}$. The levels have 7, 4 and 4 folds. At a code switch the prover sends the next roots, receives a point, and sends the value there and a grinding nonce; then come the queries and a batching challenge. The clear message is followed by a nonce, queries, seven quadratic rounds and a test.

**The sizes.** A level has $\nu=Q2^d$ points, and its codewords split the message above exactly, since $26624=13\cdot 2048$ and $2048=16\cdot 128$. Call a message *near* a level's function if its codewords agree with it on

```math
A=\lceil\sqrt{\nu(k+1)}\,(1+1/j)\rceil
```

points. With $j=10$, 12 and 8, the three levels have $A=215521$, 35508 and 5666. By the Johnson bound there are at most $`\Lambda=\nu(A-k+1)/(A^2-\nu(k-1))<2^9`$ near messages, and at most 33 at level 0.

A challenge is *bad* for two functions if their fold agrees with a codeword on some $A$ points on which the two do not both agree with codewords. Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) bounds the bad challenges by $2^{35}$ to $2^{37}$ at our sizes, and Lean proves fewer than $2^{34}$ (`mca_hcChild`). A fold combines up to 64, 8 or 8 pairs, and even after a union over them the sizes leave room for $2^{45}$. Let $\varepsilon$ be the share of challenges that are bad for some pair.

*Proof.* The statement, $\mu$ and the roots come before $\zeta$. By Lemma 6, each level is a fixed function and each query is uniform in its stratum. For each message near level 0 that is not a valid table, we follow one violated constraint, and show that the message's claim stays false.

The weights $X^iY^j$ are independent over $`\mathbb{F}_2`$, and every bit of every constraint, the sum over rows included, has its own index. So a nonzero table of errors gives a nonzero polynomial in $\zeta$, of degree below $3\cdot 2^{20}$. In a round, the true value of the claim is $g_0+\sum p_ig_i$, so a false $v$ forces $h\ne g$. The term that is linear in the row passes through all the layers, with degree 1 in the rounds on row bits and degree 0 in the others. False values leave a nonzero polynomial in the challenge that merges them. Its degree is at most 5, or $2^{31}$ at the ring switch, whose Moore matrix is invertible. That switch applies because the points lie in $`\mathbb{F}_{2^{32}}`$ and each $`P_{\alpha}`$ has bit coefficients, so that near messages have 32-bit coefficients. Each of these rounds has an error of at most its degree times $\Lambda/\vert K\vert$, which is at most $2^{-152}$.

At a fold, except with probability $\varepsilon+2\Lambda/\vert K\vert$, every near message is the fold of a near *parent*, and its claim is false if the parent's is. At a code switch, at most one near message has the out-of-domain value, except with probability $\Lambda^2k/\vert K\vert$, for the $k$ of the level above. If that message has no parent, it agrees with the folded function above it on fewer than $A$ points. By the AM–GM inequality over the strata, the queries after $`g'_0`$ bits of grinding then miss this with probability at most

```math
2^{-g'_0}\big(((A-1)/\nu)^Q+(Q+1)\Lambda/\vert K\vert\big),
```

which is $2^{-140.6}$, $2^{-140.2}$ and $2^{-140.8}$ at the three levels, for these $A$ and the $Q$, $d$ and grinding in the table of section 4. Below the last level, the only candidate is the clear message.

Bad challenges were counted for each near message separately. So if the verifier accepts and no challenge was bad, the ancestors of the clear message have true claims all the way up, and the first of them is a valid table. The extractor finds each parent by erasure decoding, as [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) do: it interpolates from the points where the known fold agrees with the folded function. ∎

[Our extractor](../../code/sets/pruned-epoch-nonspend/child/reference/extractor.h) uses additive FFTs to interpolate on an aligned coset that holds $k$ such points. Its [cost](../../code/sets/pruned-epoch-nonspend/child/decode_times.out) on the log of a full table in which all but $A$ points of each level are spoiled is $2^{29.6}$ products in $`\mathbb{F}_{2^{64}}`$, or $2^{31.4}$ at 16,384 rows. Indexing the queries is not counted. It is not tied to Lean's decoder.

**Other parameters.** Lean's count of bad challenges holds for all of a fold's pairs at once, with no union; [Jo](https://eprint.iacr.org/2026/891) proves a general result of this kind. For a chain with two sizes, Lean takes $A=217727$, 35734 and 5800 for the smaller one, with 30 near messages at level 0 and 140.0 bits.

The 16,384-row format has $k=106496$, 8192 and 512, with $Q=56$, 36 and 25, $d=16$, and $A=640793$, 147456 and 31084. It grinds 19, 16 and 17 bits before the queries, and 8 bits before the ring switch and each fold, as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) do for folds. Level 0 has at most 99 near messages, and a fold has fewer than $2^{40}$ bad challenges. [We compute](../../code/sets/pruned-epoch-nonspend/round_errors_table.out) that this count just gives 160 bits. A union over the 64 pairs would cost 6 bits, or 3 with $A$ retuned.

### A.4 Theorem 9, Lemma 10 and the default pass

Both modes rest on the following assumption, after Definition A.5 of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), who adapt it from [Menon and Wu](https://eprint.iacr.org/2024/270). Their adversary may ask for any scaled automorphisms, and ours gets only the packing keys.

**Assumption (key-dependent Ring-LWE).** Draw $\mathbf{s}$ and all errors independently from the mode's discrete Gaussian, which has parameter $\sigma_0$ in the checked mode. Give the adversary real encodings, under $\mathbf{s}$, of the scaled automorphisms of $\mathbf{s}$ that make up the mode's packing keys. Then $2^{10}$ further Ring-LWE samples under $\mathbf{s}$ are pseudorandom.

#### The checked pass

Let $\varphi=2048$ be the ring's degree. Let $B_1$ be the padded table, with a column of digits for each entry, and call $\varphi$ of its rows a *block*. The matrix $W_1$ is a stack of negacyclic matrices, hashed from the parameters. The packing of Sabhnani and Wu's Figure 1 runs on each block of $B_1W_1$, with exact signed digits in base 16, or base 256 for the last key. It yields $\mathbf{a}$, and matrices $B_2$ and $B_3$ built from those digits, such that $BW=\mathrm{Rot}(\mathbf{a})$ for

```math
B=[B_1,B_2,B_3],\qquad W=[W_1;\ \text{key masks}-\text{gadget}].
```

So the lower rows of $\mathbf{w}$ are the packing keys. To get $B^{\circ}$ we add $1/2$ to each digit of the table and of the packing. The client's Vandermonde system is solvable because $\prod(\xi_i-\xi_j)$ is nonzero mod 2, and hence a unit.

*Proof of Theorem 9.* We first show that the verdict is a function of the server's deviation and of one noisy hint about $\mathbf{e}$. Then we simulate the hint, following section 6 of [Döttling et al.](https://eprint.iacr.org/2023/404)

Give the adversary $\mathbf{w}$ unrounded, so that it knows the deviation $\mathbf{d}=\mathbf{b}-B\mathbf{w}$ of its reply $\mathbf{b}$. With $\mathbf{y}$ for the true sums of slots, the client forms

```math
\mathbf{v}=\mathbf{b}+\mathrm{Rot}(\mathbf{a})\mathbf{s}+(B^{\circ}-B)\mathbf{e}+\mathbf{z}=\mathbf{h}+\mathbf{d}+\Delta\mathbf{y},\qquad\mathbf{h}=B^{\circ}\mathbf{e}+\mathbf{z}.
```

If $`\Vert\mathbf{h}+\mathbf{d}\Vert_{\infty}<\Delta/2-m`$, every step succeeds, because $q\bmod p=1$ and $`\Vert\mathbf{y}\Vert_{\infty}\le mp/2`$. Conversely, if the client accepts, then its entries are true or break the binding of a hash, and with true entries its residual is $\mathbf{h}+\mathbf{d}$. So the verdict is that test.

Now give the adversary $\mathbf{h}$ too. Since $B^{\circ}$ and $\mathbf{z}$ both lie on the multiples of $1/2$, every $\mathbf{e}$ is consistent with $\mathbf{h}$. Given $\mathbf{h}$, the error is a discrete Gaussian with covariance $\Sigma$ and center $\mathbf{c}$, where

```math
\Sigma^{-1}=\sigma_e^{-2}+B^{\circ T}B^{\circ}\sigma_z^{-2}\le\sigma_0^{-2}/2,\qquad\mathbf{c}=\Sigma B^{\circ T}\mathbf{h}/\sigma_z^2.
```

The reduction programs $W_1$ from the challenge samples and the key masks from the encodings, and so holds a vector $`\mathbf{w}_0`$ whose error has parameter $\sigma_0$ in every coordinate, the keys' included. It runs the adversary until $B$ and $I$ are fixed, and draws $\mathbf{h}$ itself. It then draws $\mathbf{t}$ with center $\mathbf{c}$ and covariance $\Sigma-\sigma_0^2\ge\sigma_0^2$, and sends $`\mathbf{w}_0+\mathbf{t}+\Delta 1_I`$.

A sum of two discrete Gaussians is $2\eta$-close to a single one if the harmonic sum of their covariances is above smoothing at error $\eta$ (Lemma H1 of [fixed-size merging](../recursion/capped-fixed-size-merging.md), after [Peikert](https://eprint.iacr.org/2010/088)). We take $\eta=2^{-121}$. So real samples give the real game, where sampling adds another $2\eta$ and time $2^{70}$. With uniform samples the query part is uniform, and the keys, $\mathbf{t}$ and $\mathbf{h}$ do not depend on $I$. We make this step once for $I$ and once for the empty set. A replay either repeats $(\mathbf{w},\mathbf{h})$ or has a new secret. ∎

The pads are there to make $B^{\circ}$ behave like a random matrix, whatever an attacker has put on the chain.

**Lemma 10 (the norm).** Let the table have $N\ge 2^{15}$ entries, with $\varphi\mid N$, and $J\le 64$ blocks under one set of keys. Put $\gamma_0=0.6267$ and $\Gamma=168$, which allows for $2^{40}$ headers and shapes. Except with probability $3\cdot 2^{-128}$, and $2^{-63}$ once over $W_1$, we have $\Vert B^{\circ}\Vert_2^2\le\theta_1^2+\theta_2^2+\theta_3^2$, where

```math
\theta_1=\gamma_0\tfrac{p}{2}\big(\sqrt{J\varphi}+\sqrt{N}+\sqrt{1.39\Gamma}\big),
```

```math
\theta_2=8\gamma_0\sqrt{\varphi}\big(\sqrt{J\varphi}+\sqrt{8\varphi}+\sqrt{24J+2.8\Gamma}\big),
```

```math
\theta_3=128\gamma_0\sqrt{\varphi/2}\big(2\sqrt{J}+7.8+\sqrt{2.8\Gamma}\big).
```

So $\theta\le 1.85\cdot 10^5$ for up to $2^{18.3}$ entries.

*Proof.* The matrix $B^{\circ}B^{\circ T}$ is the sum of three terms $B_i^{\circ}B_i^{\circ T}$, so it is enough to show that $\Vert B_i^{\circ}\Vert_2\le\theta_i$.

(i) The pads come from a hash that binds the table, so the entries of $B_1^{\circ}$ are independent and uniform.

(ii) In the convex order, the uniform distribution on $l$ centered points is below that on $[-l/2,l/2]$, which is below $\mathcal{N}(0,(\gamma_0l/2)^2)$. For the second step, the gap between the stop-loss functions $\mathbb{E}(x-t)^+$ vanishes with its slope at $t=0$, is convex and then concave, and is positive at $l/2$. The order extends to independent entries, and $\exp(\lambda\Vert\cdot\Vert_2)$ is convex. So the Gaussian tail bound holds: in units of $\gamma_0l/2$, the norm exceeds $\sqrt{\text{rows}}+\sqrt{\text{columns}}+x$ with probability at most $\exp(-x^2/2)$. This gives $\theta_1$.

(iii) A row of $B_1W_1$ is a sum of $N/\varphi$ ring products. In each product, two independent vectors of digits agree on $i$ given NTT slots with probability at most $p^{-i}$, by Vandermonde and $`p<q`$. So on average over $W_1$, a row collides at most $\exp(\varphi q/p^{N/\varphi})$ times as often as a uniform one. Call this ratio $r(W_1)\ge 1$. Given $W_1$ the rows are independent, so the ratio for all of them together is $r(W_1)^{J\varphi}$. Markov's inequality, applied to $r(W_1)-1$, gives $r(W_1)\le 1+\ln 3/J\varphi$, and hence a joint ratio below 3, except for a share $J\varphi(\exp(\varphi q/p^{N/\varphi})-1)/\ln 3\le 2^{-68}$ of the $W_1$. That leaves room for all shapes within the stated share. An event that has probability $x$ for uniform rows then has probability below $\sqrt{3x}$.

(iv) Take the rows to be uniform. A block maps bijectively to its components under the automorphisms, and the packing chain is triangular. So the values that get decomposed into digits are independent and uniform mod $q$, which is within a ratio $\exp(12J)$ of uniform mod $2^{32}$.

(v) A block of $B_2^{\circ}$ is a sum of digits times the $\varphi^2$ matrices (rotation) × (automorphism). By a count of traces these are orthogonal, with Frobenius norm $\sqrt{\varphi}$. So with Gaussian digits the block is dominated by a matrix with independent entries, which gives $\theta_2$.

(vi) The matrix $B_3^{\circ}$ depends only on the $J\varphi$ values decomposed under the last key, which are within a ratio $\exp(0.006J)$ of uniform mod $2^{32}$. A unitary change of basis splits it into $\varphi/2$ complex $J\times 4$ matrices. With Gaussian digits, the real and imaginary parts of their entries are independent, with deviation $128\gamma_0\sqrt{\varphi/2}$. In those units each matrix has norm above $\sqrt{2}(\sqrt{J}+2)+x$ with probability at most $\exp(-x^2/2)$, and a union over them gives $\theta_3$. Each of the three bounds fails with probability at most $2^{-\Gamma}$ for one header and shape. ∎

An honest reply can be rejected, if the noise is large. [We estimate](../../code/sets/pruned-epoch-nonspend/noise.py) the rate by treating digits and rounding errors as independent and uniform. It is $2^{-22}$ for the largest table of Lemma 10 with the parameters of section 5. With $\sigma_e$ and $\sigma_z$ fitted to each table, it is below $2^{-34}$ for our three tables at 100 payments per second. Tables of more than $2^{18.3}$ entries need $p=128$.

#### The default pass

The default mode reads in two levels. The first level answers the query on every block of the table. The second treats those answers as a new table, and privately selects the one that the client wants. This is the shape of the DoublePIR of [Henzinger et al.](https://eprint.iacr.org/2022/949), whose reply [Menon and Wu](https://eprint.iacr.org/2024/270) pack into ring elements in YPIR. YPIR also shares one scan among the queries of many clients, as our cost models do. [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352) also use dropped digits, partial packing and a second level, and our three-cell index is like the keyword PIR of [Celi and Davidson](https://eprint.iacr.org/2024/092).

There are two forms. The *long form*, which is in [the code](../../code/shared/private-read/), reads one entry from the epoch trees, the note tree or the bundles. The *short form*, [also built](../../code/shared/wallet-reads/short_read.c), reads routing data, or the sum of three entries of the index. The table's letters are defined below.

| | Long form | Short form |
| --- | --- | --- |
| Bytes in an entry | 1,638 | 192 |
| Rows $\gamma$; mask bits $\alpha$ | 2,048; 16 | 256; 18 |
| Key $`\mathbf{w}_2`$ and its gadget | $X\mapsto X^5$; $2^8,2^{16},2^{24}$ | $X\mapsto X^{625}$; $2^{12},2^{22}$ |
| Key $`\mathbf{w}_3`$ and its gadget | $X\mapsto X^{-1}$; $2^{10},2^{21}$ | None |
| $n_2$; $n_3$ | $8\cdot 10^{10}$; $2\varphi\cdot 1025^2$ | $1.1\cdot 10^{11}$; 0 |
| $\sqrt{n_0}$ | $\sqrt{2.9\cdot 10^{10}}+512\sqrt{\varphi}$ | $\sqrt{9\cdot 10^{11}}$ |

Keep $\varphi$, $q$, $p$ and $\Delta$, and put $\kappa=2^{32}/q$. Let $\mathcal{D}$ be the distribution on $\mathbb{Z}$ proportional to $\exp(-2x^2)$. To *dither* a real $x$ is to round it at random, as $\lfloor x+(y+\frac{1}{2})2^{-20}\rfloor$ for a uniform 20-bit $y$. All arithmetic is exact.

**One level.** A block $B_1$ now has $\gamma$ rows and $N$ columns of digits in $[-128,127]$, with $\varphi\mid N$ and $N\le 2^{16}$. Each column holds an entry, and rows that the entries do not use are zero. The matrix $W$ is as above, with $W_1$ hashed from the parameters, the kind of table, the level and $N$, and the key masks hashed from the parameters.

*Packing* is any fixed algorithm that maps $(B_1,W)$ to a ring element $a$ and integer matrices $B_0$, $B_2$ and $B_3$, with $`BW+B_0=\mathrm{Rot}_{\gamma}(a)\bmod q`$ for $\gamma$ fixed rows $`\mathrm{Rot}_{\gamma}`$ of $\mathrm{Rot}$. We use the packing above with its low digits dropped: a key switch writes a ring element as $d_0+\sum g_kd_k$ for the gadget $(g_k)$, and $-d_0$ times the automorphism goes into $B_0$. In the short form the chain runs only over the powers of 625 mod $2\varphi$, the 256 residues that are 1 mod 16. Averaging over these keeps $X^i$ only for $256\mid i$, so $`\mathrm{Rot}_{\gamma}`$ is the first 256 rows.

The block's *mask* is $a'=\lfloor 2^{\alpha}a/q\rceil$, sent mod $2^{\alpha}$, with rounding error $\rho=2^{\alpha}a/q-a'$. A block is *small* if $\Vert\rho\Vert^2\le 190$, and the rows of $B_1$, $B_2$, $B_3$ and $B_0$ have squared norms at most $6100N$, $n_2$, $n_3$ and $n_0$. A set $I$ of at most three entries is read as follows.

1. The client draws $\mathbf{s}$ and $\mathbf{e}$ from $\mathcal{D}$, and forms $`\mathbf{w}=(\mathbf{w}_1,\mathbf{w}_2,\mathbf{w}_3)=-W\mathbf{s}+\mathbf{e}+\Delta 1_I`$ in $[0,q)$. With $\ell=24+\lceil\frac{1}{2}\log_2(N/\varphi)\rceil$, it sends $`2^{\ell}\mathbf{w}_1/q`$ dithered and reduced mod $2^{\ell}$, the keys $`\mathbf{w}_2`$ and $`\mathbf{w}_3`$ whole, and a 256-bit nonce.
2. The server multiplies the first part by $2^{32-\ell}$ to get $`\hat{\mathbf{w}}_1`$, and dithers $`\kappa\mathbf{w}_2`$ by a hash of the nonce to get $`\hat{\mathbf{w}}_2`$. It forms $`\mathbf{x}=B_1\hat{\mathbf{w}}_1+B_2\hat{\mathbf{w}}_2+\lfloor\kappa(B_3\mathbf{w}_3\bmod q)\rceil`$, and answers $\mathbf{b}'=\lfloor\mathbf{x}/2^{22}\rceil\bmod 2^{10}$.
3. The client forms $`\mathbf{v}=2^{\alpha-10}\mathbf{b}'+\mathrm{Rot}_{\gamma}(a')\mathbf{s}`$, and outputs $\lfloor\mathbf{v}/2^{\alpha-8}\rceil\bmod p$. The true value is $\mathbf{y}=B_11_I\bmod p$.

**Two levels.** A table is a list of blocks on one $W$. A *request* is a pair $(I,j)$, where the block $j$ lies in a public list, the *cover*. The second level has its own $W_1$, a column for each first-level block, and the query $`\{j\}`$, under the same secret and keys. Columns past the last block are zero, and their part of the query is not sent. This level has two kinds of block.

- The *static* blocks hold the bytes of the mask $`a'_j`$ in column $j$. Their own masks come with the table.
- The *online* block holds, in each column $j$ of the cover, the first level's answer $`\mathbf{b}'_j`$ on the rows that entries use. Its other columns are zero. The answer is packed four values to five bytes and filled up to $\gamma$ bytes. A pad is added mod $p$, hashed under another tag from the nonce, $j$ and a counter. The server takes the first counter below 4 that makes the block small, and sends no reply if there is none. For this block it rounds $`\kappa(B_2\mathbf{w}_2+B_3\mathbf{w}_3\bmod q)`$ in one step.

The server replies with all the second level's answers, the online mask and the counter. The client decodes $`a'_j`$ and $`\mathbf{b}'_j`$, and from them the entry. A reply is *true* if it is computed in this way from the chain's table, and every block is small. To make the other blocks small, a table's builder adds hashed bytes to the entries, or refills a block of the index, under the least counters that work. These counters come with the table.

Each request has its own *randomness*, namely $\mathbf{s}$, $\mathbf{e}$, the dithers and the nonce. It is hashed from the request's position in the pass and from the seed of section 5. Here that seed also hashes all the requests of the pass, the number of blocks, the cover, the header that fixes the table, and the *shape* $\sigma$, which is the form, the kind of table and both sizes $N$. The order of the requests, and the dummies, are hashed from the seed under their own tags.

In the next two lemmas all hashes are random oracles. Let $`\mathrm{Adv}_{\sigma}`$ be the advantage against key-dependent Ring-LWE with secret and errors from $\mathcal{D}$, the keys of $\sigma$, and one sample for each ring element of its two matrices $W_1$. Let $\varepsilon_g$ be the probability that two inputs give the same seed or nonce, or that the adversary hashes a seed, a seed's input or a nonce not yet sent. A sampler at distance $\eta'$ from $\mathcal{D}$ adds $\eta'$ per draw to both bounds.

The code's table of 63-bit thresholds [has](../../code/sets/pruned-epoch-nonspend/sampler_terms.py) $\eta'\approx 2^{-62}$, and a request of the cost model draws at most $2^{16.3}$ values. So this term is at most about $2^{-46}$ per request, and a wider table would shrink it. Suppose that the seeds, the nonces, the derived key and the wallet's seed have 256 bits, and that all but the nonces are used only inside oracle inputs. Then $\varepsilon_g\le(Q^2+2QT+2T)2^{-256}$ for $Q$ requests of one wallet and $T$ classical queries.

A *simulated* upload has the keys of a fresh secret, a uniform nonce, and dithered uniform values mod $q$. It depends only on the shape, the number of blocks and the cover, and is repeated whenever the seed's input and the position repeat.

**Lemma 14 (upload privacy).** Let tables, shapes and requests be chosen adaptively, and number the new pairs of seed input and position in order. Suppose that a game reads the randomness of one pair only through its upload. Then simulating that upload changes the probability of any event that the game decides by at most $`\sum_{\sigma}\mathrm{Adv}_{\sigma}+\varepsilon_g`$, with the advantages taken at the game's running time. If this holds for $Q$ pairs in turn, all are simulated within $`Q\sum_{\sigma}\mathrm{Adv}_{\sigma}+\varepsilon_g`$.

*Proof.* Give each pair to be simulated fresh randomness that the oracles have not seen, at a cost of $\varepsilon_g$ in all. Split the event by the upload's shape, which is fixed before it is sent. For shape $\sigma$, the reduction programs both $W_1$ and the key masks from its challenge, where they are uniform, and runs the game, making the other uploads itself. If the upload has another shape it outputs 0, which is equally likely in both worlds. Otherwise no mask serves twice under this secret. So it can send the encodings as keys, a uniform nonce, and the samples plus $\Delta 1_I$ and $`\Delta 1_{\{j\}}`$, reduced and dithered with its own bits. Real samples give the real upload, and uniform ones the simulated one. ∎

**Lemma 15 (true replies).** Let the table, the cover and the requests be fixed before the seed's input is first hashed; they may depend on $W$. Put $u=2^{32-\alpha}$ and $t=2^{\alpha-9}-2^{\alpha-11}-0.1$, and at the worse of the two levels put

```math
4\varsigma^2=\frac{6100N(\kappa^2+4^{32-\ell})+(\kappa^2+1)n_2+\kappa^2n_3}{u^2}+\Big(\frac{\kappa\sqrt{n_0}}{u}+\sqrt{190}\Big)^2.
```

If the wanted bytes depend on $n'$ decoded bytes of the two levels, then the probability that the reply is true and gives a wrong one is at most

```math
2n'\exp(-t^2/2\varsigma^2)+\varepsilon_g.
```

At the worst $N$, [we compute](../../code/shared/private-read/failure_bound.py) the first term as $2^{-38.2}$ for an entry of the long form. In the short form it is $2^{-33.9}$ for a whole entry, and $2^{-34.0}$ for a lookup whose three cells lie on the same 8 rows.

*Proof.* Except with probability $\varepsilon_g$, the client's randomness, the server's dithers and the pads are independent of each other and of the table, the request and $W$.

Take first one small block that is independent of the randomness and the dithers. Write $`\hat{\mathbf{w}}_1=\kappa\mathbf{w}_1+2^{32-\ell}\delta`$ and $`\hat{\mathbf{w}}_2=\kappa\mathbf{w}_2+\delta'`$. Since $B$ is integral and $\kappa q=2^{32}$, we have $\mathbf{x}=\kappa B\mathbf{w}+2^{32-\ell}B_1\delta+B_2\delta'$ mod $2^{32}$, up to a rounding of at most $1/2$. Substitute $`B\mathbf{w}=-\mathrm{Rot}_{\gamma}(a)\mathbf{s}+B_0\mathbf{s}+B\mathbf{e}+\Delta B_11_I`$ mod $q$, and note that $q=p\Delta+1$ gives $\kappa\Delta/u=2^{\alpha-8}(1-1/q)$. Then mod $2^{\alpha}$,

```math
\mathbf{v}-2^{\alpha-8}\mathbf{y}=(\kappa B\mathbf{e}+2^{32-\ell}B_1\delta+B_2\delta')/u+(\kappa B_0/u-\mathrm{Rot}_{\gamma}(\rho))\mathbf{s}+\mathbf{r}',
```

with $`\Vert\mathbf{r}'\Vert_{\infty}\le 2^{\alpha-11}+1/(2u)+384\cdot 2^{\alpha-8}/q`$. A byte is right if its error is below $2^{\alpha-9}$.

Given $\mathbf{s}$ and $\mathbf{e}$, the entries of $\delta$ and $\delta'$ are independent. Each takes two values at distance 1, and has a mean of size at most $2^{-21}$. The means add at most $2^{-21}(128N2^{32-\ell}+\sqrt{3\varphi n_2})/u$, which together with $\mathbf{r}'$ is below $2^{\alpha-11}+0.1$. Once centered, each entry $x$ has $\mathbb{E}\exp(\lambda x)\le\exp(\lambda^2/8)$, by Hoeffding's lemma. So does a draw from $\mathcal{D}$: completing the square gives $\exp(\lambda^2/8)$ times the ratio of a shifted Gaussian sum to the centered one, which is at most 1 by Poisson summation.

Average over the dithers, and then over $\mathbf{s}$ and $\mathbf{e}$. A row of $\mathrm{Rot}(\rho)$ has norm $\Vert\rho\Vert$, so the squared coefficients in a byte's error sum to at most $4\varsigma^2$, and Chernoff's bound gives $2\exp(-t^2/2\varsigma^2)$. Rounding both key terms in one step only removes $\delta'$.

Block $j$ and the static blocks are functions of the table and $W$, so this applies to them. The four candidates for the online block are padded, so they are jointly uniform on the cover, and independent of the randomness and the dithers. The test for smallness reads only them and $W$. So given the four candidates, the chosen one is a fixed block, which is small if the reply is true. If no byte read at the second level is wrong, the client holds the true $`a'_j`$ and the values of $`\mathbf{b}'_j`$ that it uses, and a union bound finishes the proof. A replay repeats the same execution. ∎

An honest server stays silent when all four candidates fail. That event depends only on the padded candidates and $W$, so its probability does not depend on the request, and a retry draws new pads. Treating the digits as independent and uniform, [we estimate](../../code/sets/pruned-epoch-nonspend/noise.py) it at below $2^{-54}$.

### A.5 Theorem 11, Claims 12 and 13

**The session's state.** A note is *credited* exactly when its commitment is a leaf under a header. It is *marked* exactly when a bundle, proved under a header, shows $`\mathrm{nf}_f`$ as its word dated $f$, and that bundle's fee note is *met*: found as a leaf, and credited if the bundle's memo opens it. The wallet *holds* a note until its mark is 100 blocks deep.

**A turn** in epoch $f$ has three steps.

1. Look up the held notes that were born by epoch $f$, and run discovery.
2. Fetch the leaves and bundles that these point to.
3. If $F_f$ is available, read it for the held notes and the new ones. Otherwise look the new ones up.

The wallet always takes a fixed number of turns, with dummies if need be. Beyond those, it takes another turn exactly when the last one found a hit in the index, a *member* (a nullifier found in $F_f$), or an entry that gives discovery new keys. A *debt* is a failed private read, an unmarked member, an unmet receipt or fee note, or a missing read for an unmarked note. A hit whose bundle lacks the word is no debt. The cursor never passes a debt or an unread tree.

**The cache** is authenticated under the wallet's keys, parameters and mode, and a bad tag means a restore. Each cached fact names a block hash, and is dropped if that block is. On loading, the cursor falls back to the first epoch with a debt. It also falls back one epoch if the hash of the last synced height is gone, in the same write that stores the new height. Discovery's cursor stays on a failed entry, and falls back at a fork.

**In the default mode** there are further rules, which limit what the wallet's reactions can show.

- Only finished passes are kept, and a missing reply aborts the session.
- A request whose answer is cached is replaced by a dummy. But a cached member forces a turn, and a payment's session asks again.
- A chain of pointers, such as that from a hit to its bundle, is followed to its end.
- After a failure, the wallet takes no more than the fixed number of turns.

**A payment** waits if its session aborts, if the last synced height is off the chain, or if an older tree since the wallet's birthday is untested. It also waits if an input is uncredited, marked, hit in the index, or missing a read. Its session stores no cursor or height, and its proof is released as in section 4.

We leave the payment protocol abstract, and ask the following of its discovery.

**Assumption (discovery).** Discovery has tables that are functions of the chain, a cursor of its own, and a deterministic map from keys and entries to *finds*. A find is a note with its position, a further key, or a further entry to read.

- (D1) Adding keys or true entries removes no find, and on true tables repeating the map comes to an end.
- (D2) Entries, including the memos of fee notes, have bounded size and verify under a header, and true entries never fail. A note found from true entries has its commitment as the leaf at its position, whoever wrote them.
- (D3) Start from the seed's keys and all the finds that true tables give below the cursor, and read true tables up to some block until no find is new. This hands over all of the following that lie between the cursor and that block: the wallet's mints, its change outside fee notes, and every note that a payer following the protocol paid to an address shown by any copy of the wallet.
- (D4) The cursor passes no unread or failed entry. At a fork it falls to the fork point or below, and the finds above it are dropped. At a restore or rescan it falls to the birthday.
- (D5) Each fetch is either in the clear and the same for all wallets on that range, or a request in a pass of section 5 whose table, shape and cover follow from the epochs, the height and the padded counts. Anything else that discovery shows counts as the payment protocol's leakage.

These conditions are hypotheses. Whether a given payment protocol, such as [the fee-note channel](../wallets/fee-note-channel.md), meets them is a question about that protocol, which this page leaves open. Theorem 11(b) and (c) use (D1) to (D4), and (c) needs a rescan for receipts that were hidden earlier. Claims 12 and 13 use all five. Theorem 11(a) uses none, because the fee note's commitment and memo lie in the transaction's body, under the header.

*Proof of Theorem 11(a).* Credits and marks rest on leaves and pairs proved under a header, and reads open under $\mathrm{hist}$. A credited note is thus mined, so by hypothesis its nullifier is shown only by a spend. A spend mined in epoch $f$ has epoch $f-1$ or $f$, so it stores $`\mathrm{nf}_f`$ in $F_f$, and by Lemma 3 a read of that word excludes it. By the rule for loading, each credited note has one of two things for each epoch $f$ from its birth to just below the cursor. Either it has a read of $F_f$, and so was not spent in $f$. Or it has a mark of its one spend (Theorem 1), and that mark came with the fee note.

For the last sentence, take a spend mined in epoch $f$ and at least $E+744$ blocks old. The chain is then 744 blocks past the close of $F_f$, so the wallet's clock shows at least 704, and the session reads $F_f$. For the spent note that read fails or finds a member, and either is a debt until the note is marked. ∎

*Proof sketch of (b) and (c).* Induct on $f$, and then on height. The notes still to be tested get younger with each turn, so the loop ends, at the least fixed point. For a payment, let an input have a spend mined in epoch $f$, which stores $`\mathrm{nf}_f`$ in $F_f$. The payment waits until the input has a read of every tree that is available, from earlier sessions or, for the newest tree, from its own, and by Lemma 3 no read of $F_f$ passes. If $F_f$ is not yet available, the payment's session looks the word up in the index, where true tables give a hit. Either way the payment waits. Epoch trees are final, so cached reads stay true, and a note whose spend can still be undone stays held. For (c), absent words have reads, and a false fingerprint creates no debt. Entry sizes and routing data follow the largest item, and counts have no cap. ∎

*Proof sketch of Claim 12.* Make each seed uniform, and replace the rounds one at a time. The challenger can compute the requests from the chain, and no secret outlives its round. In the checked mode each step is Theorem 9. In the default mode true results can be computed without the secret, and Lemma 14 simulates the uploads from their sizes.

Now the wallet's state is a function of its keys, the chain, the cursor and the aborts. The tables follow from the epochs and the height, and the sizes from the counts. We never assumed that a request was unknown to the adversary, so drops, reorganizations and later spends add nothing. Stop the game at a false fingerprint, which is unlikely because the salt comes after the words. A payment's verdict is then the ledger's, in the default mode for credited notes. Finally, simulate the proofs and make the shown words uniform. ∎

*Proof sketch of Claim 13.* Compare two executions that have the same leakage when failed requests are left unanswered, the same positions, the same words read in epoch trees, and the same computable words looked up in the index. A lookup of a word that the adversary cannot compute misses whatever the server sends, up to the stated error, because the adversary never hashed that word. So nothing reads that lookup's secret, and we can swap such uploads between the executions, from last to first. The other requests behave alike in both, so states and schedules agree, and we finish as for Claim 12.

For the second statement, guess the wallet's reactions. The event together with a right guess implies the event in an execution that follows the guess. There we can simulate the uploads from last to first, since each secret then feeds only requests that are already gone. To bound the leakage about one entry, empty only the requests for it. Once its answer is cached the wallet stops asking, so only the first success shows, and $j$ sessions give $v=j+1$. ∎
