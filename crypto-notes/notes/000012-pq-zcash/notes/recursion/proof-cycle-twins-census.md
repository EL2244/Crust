# Measuring, testing and extending the twins of a hash-based proof cycle

This page continues [the main page on twins](proof-cycle-twins.md). That page studies the cycle of sixteen circuits in our [recursive design](../systems/recursive-design.md), whose hash-based proofs anyone can merge. These circuits compute the hash that draws their own challenges, which takes them out of the random-oracle model. A *twin* of the cycle gives up succinctness to get back inside it.

A twin cuts certain hashes, its *gates*, out of the circuits. Each proof travels with a *record* of their inputs and outputs, or *pairs*, which the twin's verifier TV checks against a random oracle $O$. A *light* twin cuts out the proof system's hashes, and a *full* twin every use of BLAKE3. A *hashed* twin binds a record to its proof by a digest $\lambda$, while a *committed* twin sends the whole witness, or *table*.

The main page's Theorem 1 assumes correct circuits and a classical attacker. It says that accepted proofs *unfold*: the log of oracle queries reveals the tables beneath them, all the way down. The exceptions are four rare events. B1 is a collision, or an answer equal to a digest already used as an input. B2 is a challenge that rescues a cheating prover, B3 is a correctly guessed hash output, and B4 is a preimage of zero or of $\tau$. That public constant is the target of the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Whoever found a preimage could forge proofs. But a preimage would be a 256-bit key, while $\tau$ is 512 bits of SHAKE256 output on public data, so if SHAKE256 acts as a random function, there is almost surely none.

Part B counts the gates of the real circuits. They have room for the twins, and every hash but the nullifier's comes out whole. Part C looks for a fifth event by attacking small models of the twins, and accounts for each of more than 90,000 failures. Part D gives the proofs that the main page defers, of Lemmas 1(b) and 7, and sketches some extensions. Notation, numbered sections and results are the main page's, except that Proposition 1 and Corollary 2 are here.

## A. Departures from the BCS transform

[Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) make an interactive oracle proof noninteractive with Merkle trees and a chain of hashes. [Our format](self-verifying-proof-format.md) departs from their transform in many small ways. A mistake could hide in any of them.

| In our format | In the twins |
|---|---|
| Soundness is stated by sets of bad challenges, the extractor reads a finished transcript, and provers grind nonces. | (R1) has this form. A nonce is part of a message, so each try costs a query. |
| Classes of hash have keys related by XOR. Circuits derive them from the *registry key*, which names the cycle. | Distinct keys give distinct oracle inputs, and $\delta_K$ pays for equal ones. Deriving a key is a recorded hash, and a proof's header fixes the registry key. |
| Inputs are long, and circuits compute the challenge hash. | A hash of any length is one query. Its inner values in a circuit are ignored. |
| Challenges overlap the transcript's state and run on into further output blocks. | One query draws them all, and a union bound joins B1 and B2. |
| Messages are absorbed in the clear, at most 124 words in each hash, or *step*. | They are read from the steps' inputs. Only a message's last step has a bad set. |
| A *cap* hashes the digests of $2t_l$ subtrees, in place of a Merkle root. | Columns are read from the cap down. Lemma 2 charges weight $t_l$ for caps and 2 for tree nodes. |
| A matrix chosen by the prover masks the leaves. Columns are opened in mid-proof and are not absorbed. | The matrix is sent with the first cap. Bad sets depend on the committed columns, which openings match by Lemma 5(a). |
| The prover chooses the statement $x$, and circuits share keys. | The extractor walks back to step 1, and then parses by the circuit's id in $x$. |
| Step 1 names the circuit only by the registry key and the id. | Circuits are fixed in advance (T5), and the verifier uses its own copy of their matrices. |
| A proof does not hash its *hints*, values whose checks are deferred. | The *fold*, which merges deferred claims, covers $v_1$ and $v_2$. TV checks $v_0$. |
| History proofs, that a nullifier is absent from past epochs, have tags, chosen keys, masked indices and unused rows. | (R3) gives their layout. In full twins a row yields a pair if its live bit, which is also recorded, is set. |

## B. A census of the real circuits

The sixteen circuits of the 81 kB variant are made of *blocks*, each of which computes one BLAKE3 compression. The gates of a light twin follow from the hash format alone, and [a script](../../code/recursion/proof-cycle-twins-census/light_gates.py) counts them. Verifying one proof of the hiding shape takes 942 pairs and 1,800 blocks, apart from its header, and a history proof takes 2,797 of each. The closing circuit, which has no other hashes, comes to 1,000 pairs in 1,957 blocks.

For the rest, [a census](../../code/recursion/proof-cycle-twins-census/census.py) reads the matrices of the circuits that [our prover](../../code/shared/recursive-proof/) lays out. It finds the same light gates in all sixteen. Circuits of the hiding and closing shapes, for mergeable proofs and block proofs, use 1,957 to 3,901 blocks. In a full twin they have 1,000 to 3,798 pairs, which fill 181 to 496 kB. The widest merge has 118,111 blocks and 61,566 pairs, or 11.1 MB.

**There is room.** A twin circuit reads each hash's output, of 256 or 512 bits, from spare 64-bit words, and every circuit has at least 1.5 times as many of these as its full twin needs. Hashed twins also need three matrices to pack the record, and $M_4$ to $M_7$ are zero. At least 8,900 rows for products are free for each child. The digest $\lambda$ fits in the two blocks that step 1 already uses, and the circuits that check history proofs have a block to spare for it.

**One hash is split.** With one exception, every use of BLAKE3 is a whole, standard evaluation. The constraints fix every length, flag and padding word, and every counter outside the history formats. Each of the ledger's hashes starts from a constant chaining value, or from one of two that a bit selects, which a full twin reads as standing for its first block.

The exception is the nullifier. Its inner chaining value $\chi$ is passed on, so other proofs need to run only the final block. In the two circuits that check a payment's values, $\chi$ leaves its hash once for each of the four actions in a group. That final block appears by itself in the circuit binding a service's facts to a key, in 8 lanes of 116 epochs, and in the rows of one history format. The nullifier [could instead be computed whole](../short-proofs/plain-hash-calls.md), though its values would then differ.

**Chosen keys cannot imitate the proof system's hashes.** In a few places a prover chooses a hash key, and could set it to the key of a step or a tree. Lengths keep these hashes apart. The trapdoor's function $\mathsf{F}$ takes 33 bytes and a link in the service's hash chain takes 40, so both are at most five words long. Steps [take 7 to 128 words](../../code/recursion/proof-cycle-twins-census/light_gates.py), and the cycle's other keyed proof hashes [take 8 to 1,896](../../code/recursion/proof-cycle-twins-census/call_lengths.py). None takes 9 words, as the signer's PRF does. The remaining chosen keys are in history proofs, whose hashes have output block numbers of their own.

From these counts we [compute](../../code/recursion/proof-cycle-twins-census/sizes.py) how large the records would be. The payments here have one group of four actions, and the ranges run from an empty history table to a full one.

| Proof of | Twin | Records | Real proof |
|---|---|---|---|
| a payment | light, hashed | 0.6 MB (3,800 pairs) | 81 kB |
| a payment | full, hashed | 0.8 to 2 MB (from about 5,600 pairs) | 81 kB |
| a block of 910 payments | full, hashed | 0.9 to 2 GB (from $2^{22.5}$ pairs) | 60 kB |

Committed twins are larger still, at 12 MB or more for each proof of the hiding shape.

## C. Toy experiments

Call it a *failure* when a proof is not rejected, and yet proves something false or does not unfold. The argument for Theorem 1 rests on the order of queries, so we also count a proof that unfolds with a child or a pair that entered the log too late. Apart from its count of probabilities, that argument holds for any answers that the oracle might give. So we can test it by making failures common, and looking for one that no event explains.

[Three toys](../../code/recursion/proof-cycle-twins-census/README.md) do this. Each simplifies the pattern of hashing and replaces the proof's algebra by an abstract test. The first has digests of 10 to 14 bits and draws challenges from small sets, so that attackers get lucky. Its fold hashes the claims themselves, in place of the children's last states. The other two hash the last states, as the cycle does, and let the attacker program the oracle and choose the order of queries.

The toys watch for B3 either at a proof's last step, as the main page does, or at its record, as Part D sketches. The second choice gives children and pairs an earlier deadline. *The game* is the main page's experiment in which a judge reads the log in place of records.

| Toy | What it models | B3 at | Failures |
|---|---|---|---|
| short digests | three of the twins, the game, and Theorem 4's simulated proofs | records | 18,513 |
| programmed oracle | all four twins, with two history formats | records | 37,362 |
| programmed oracle | the same | last steps | 12,409 |
| query orders | hashed and committed twins, and the game | last steps | 25,266 |

Every failure came with an event or, where a hash stayed inside the circuits, with a collision in that hash. Of the 36,000 runs with simulated proofs, 118 ended early, all inside the attackers' own programs.

Such a result means something only if the test can fail. So we also ran *mutants*, which each weaken the scheme in one place or drop one case from the events. Our attackers broke all but four, which the code's README names and explains. Some of the attacks show why the definitions are as they are.

- If $\lambda$ is absorbed late, the prover sees the challenge first. It then assembles a record of true pairs with whatever hint $v_0$ it needs.
- If a committed twin skips its test of the message $\beta$, the prover puts two tables under one cap. It proves with the one that lies about a hash, and shows the other.
- If TV remembers visited proofs by their headers, an attacker who programs the fold's challenges can give a parent its child's header. TV then skips the child, along with its false pairs.
- If B1 overlooks the children's last states in a fold, and B3 is at last steps, then a proof that is its own child passes with no event.

A fourth toy keeps the algebra. It is a full hashed twin with tables of $2^{11}$ wires, whose circuits really do verify and fold one another's proofs. A chain of 200 rerandomizations unfolds to 201 nodes. Merging a proof with itself 60 times over makes a tree of $2^{61}-1$ proofs, which unfolds to just 61.

It also shows that the largest collision term of Lemma 2, $\frac{t+1}{4}Q^2p$, is nearly tight as a bound on B1. Here $p$ is the probability of guessing a digest. Spend a quarter of the $Q$ queries on caps of $2t$ random digests, a quarter on steps that absorb those caps, and half on tree nodes, hoping to hit one of the digests. With 20-bit digests, $t=16$ and $Q=200$, an event fired in 15.5% of [1,500 runs](../../code/recursion/proof-cycle-twins-census/recursion/tests.py), where the term gives 16.2%. At the cycle's own $t=237$, with $Q=60$, it was 17.2% against 20.4%. Such a hit is not yet a false proof, since it frees only half of one of a level's $t$ ranges of columns. And the term counts a cap as one query, though hashing it takes at least $t$ compressions. Theorem 3(a) of [the format page](self-verifying-proof-format.md), which counts compressions, has $\frac{3}{2}Q^2p$ for one proof.

The toys test the order of hashing and the list of events. They do not run the real circuits, the real history formats or the ledger's games.

## D. Proofs and extensions

### A fingerprint for committed tables

A committed twin must know that the table in a record is the one that the extractor Ext finds. The first commitment narrows it only to a list $\Lambda_0$ of at most $\mathcal{J}=979$ tables. But a later message $\beta$ claims a randomly weighted sum of each of the table's 64 bit planes, and this serves as a fingerprint. Lemma 1(b) says that in an accepted transcript with true claims and no bad challenge, $\beta$ is true of Ext's table, and any other member of which it is true differs only in the *zone*, the blocks that hold masks. We must enlarge the bad sets to ensure this, while keeping their density within $2^{-132}$.

*Proof of Lemma 1(b).* [The format page](self-verifying-proof-format.md) proves soundness by following each member's *defects*, the amounts by which claims about it are wrong. Outside the bad sets a defect persists, and each round's density already allows for every member. So we may take the same bad sets for a member that satisfies the circuit, from the moment that a message is false of it. A false $\beta$ is such a defect, and Ext's table ends with none.

Now consider the weight $\gamma(u,j)$ that $\beta$ gives to word $j$ of block $u$. Outside the zone it is a product of eq factors, each linear in its own challenge, one for each bit of $u$ and $j$. In the wide shapes, ten bits of $u$ instead select a constant $`\phi_{\nu}`$ and a Lagrange polynomial of degree 255, evaluated at a challenge $\zeta$. On the zone, $\gamma$ has a later challenge $\mu$ as a factor. The format page calls these challenges $z$ and $\lambda_2$.

Let two members differ outside the zone, and so in some bit plane $i$. The difference of their $\beta_i$ is the weighted sum of a nonzero table of bits, plus $\mu$ times a sum over the zone. Sum out the factors one at a time, and call a challenge bad if it makes what is left of that table vanish. The constants $`\phi_{\nu}`$ go first and cannot do so, being linearly independent over $`\mathbb{F}_2`$ by the trace identity in Section 3 of the format page. The challenge of an eq factor has at most one bad value, and $\zeta$ has at most 255. We are left with a nonzero sum, which at most one value of $\mu$ cancels.

Add these values to the bad sets for every two members. With $p'=2^{-192}$, a round gains density at most $`255\binom{\mathcal{J}}{2}p'<2^{-165}`$, and the rounds concerned had density below $2^{-172}$ (Appendix A of the format page). ∎

### From the cycle to a twin

The bytes of a real proof mean nothing to a twin. What the two share is the *derivation* beneath them, the finite acyclic graph of statements and the data that justify them. On the real side we can read it from a *good graph* (Section 7 of the format page), a finite acyclic graph of proofs, given with their committed columns, in which no challenge is bad.

**Proposition 1 (maps).** Fix any function $O$.

- (a) Suppose that provers are complete and that correct computations fill satisfying tables, for twin and real circuits alike. Then a derivation whose applications and history rows hold with $O$ in the twin's gates gives a twin proof that TV accepts, with one run of the prover for each node. If $O$ is BLAKE3, with $O_1$ and $O_2$ read as the chaining value and the last block of the nullifier's hash, it also gives a real object with the same id and root.
- (b) Let $O$ be BLAKE3, and assume that the real circuits are correct, which is Hypothesis (F) of the format page. Then a good graph whose top object passes Check, together with satisfying tables for its history proofs, gives a derivation of that object's id and root, a collision of headers or a preimage of $\tau$. As in Section 3, an application holds up to a collision between two openings of one tagged hash.

*Proof.* (a) Go up the graph. At each node fill the table by querying $O$, prove it, and keep the record. If $O$ is BLAKE3 in this sense, the ledger's hashes are the real ones in every twin, so the applications and history rows of the derivation hold for the real circuits. Go up the graph again with the real provers, whose tables compute the gates. Each node gets a real object with its id and root. Part (b) is Theorem 4 of the format page. ∎

So under these hypotheses an honest prover for the cycle becomes one for a twin on BLAKE3, where mergers must pass on their inputs' records. So does any prover whose hashes decode to a good graph and history tables as in (b), barring the collisions and the preimage named there. We have tested the hypotheses of (a) on the real circuits only. No theorem relies on these maps, which a twin that sent bare witnesses would have too.

### Another proof at the top

No circuit verifies the block proof, so we are free to make it with [a different proof system](../short-proofs/commit-first-block-proof.md). The twins need little from its format.

**Corollary 2 (another closing proof).** Keep the hypotheses of Theorem 1, and let the closing circuit, with a hashed record $R$, be proved in a format with these properties.

1. It has the layout (R3), with output block numbers that no gate and no other class uses.
2. Further challenges come from *squeezes*, hashes keyed by a step's digest and tagged with its number.
3. For every $(x,R)$ it satisfies (R1), less the clause on $\Lambda_0$ and with a round error $`\epsilon_{\mathrm{c}}`$ of its own, and Ext's table has the gate words that $R$ lists. The bad sets depend on $R$ only from the step that absorbs $\lambda$ onward.

Then Theorem 1(b) holds with one more term like a history format's, $`Q\epsilon_{\mathrm{c}}+\frac{1}{2}Q^2p`$, and with this format's number $k$ of queries in a check. It also holds if TV is instead given the closing circuit's words, tests (N1) to (N4) on them under the registry key, decides acc and visits the children. The top of the graph then has no node in the log, and $k$ counts all the cells that these tests query.

*Proof.* In all four twins the top proof is bound by its hashed record, so Lemma 5(a) serves it in the hashed form, with the third property in place of Lemma 1(a). Draw a step's squeezes when the step is queried. A squeeze queried earlier names its key as a digest of that step, so it bars one value in the count of Lemma 2. No record lists this format's hashes, so only clause (2) of a good object (Section 6) changes, and only at the top. If TV is given the words, (N2) and (N3) hold on logged queries outright. These queries take the place of Check's in Lemma 4. ∎

Wires that such a format leaves uncommitted are among the twins' blind spots (Section 9).

### Three extensions in sketch

**Children before the first challenge.** Theorem 1 makes a child older than its parent's last step. We can make it older than the parent's first challenge, by watching for B3 earlier. In a hashed twin, watch the first unasked pair when the record is hashed, which adds $Qp$ to the error. Otherwise do so at step 2, for each member of $\Lambda_0$, which adds $\mathcal{J}Qp$. Part C calls either form *B3 at records*.

**Circuits chosen late.** Theorem 1 fixes the circuits first, and lets the registry key be a bare string. That would not do if the attacker could choose circuits later. Suppose that a proof tests $MW=0$ on one random combination of the constraints. Adding a multiple of one constraint to another leaves the relation unchanged, yet an attacker who has seen the challenge can pick the multiple so that its errors cancel. [Our toy of this test](../../code/recursion/proof-cycle-twins-census/checks/matrices_after_coins.py) accepts a false table in 500 runs of 500, and in none once the key hashes the matrices. This is a form of weak Fiat–Shamir, which [Bernhard, Pereira and Warinschi](https://eprint.iacr.org/2016/771) show to be unsound when provers choose their statements adaptively, and which [Dao, Miller, Wright and Grubbs](https://eprint.iacr.org/2023/691) study in modern proof systems.

So let the registry key be a digest under $O$ of the matrices, ids, shapes, ranks and slots, of how records are bound, and of where the gates are. Let the parties try $n_R$ sets of sixteen circuits of these shapes, at any time. Each set must satisfy (R2), (F\*) and (Z), with constants that are true and logged. The constant $\tau$, the function $\mathsf{F}$, the class app and the history formats stay fixed. The marks by which TV remembers visited proofs must now include the key, since B1 does not bar equal last states under two keys.

Make the 80 key derivations right after each registry key is hashed. With all queries counted in $Q$, those derivations and the keys that they give are new except with probability

```math
n_R\left(2^{17}Q+2^{33}n_R\right)p.
```

The matrices then precede every challenge under their keys, and Theorem 1 holds with this term in place of $\delta_K$. A set costs 81 queries, so $n_R\le Q/81$ and the term is below $2^{20.4}Q^2p$, against $66.25\,Q^2p$ for the collision terms with fixed circuits. But the attacker makes only one of those 81 itself. With $q$ queries of its own it can try $q$ sets, and the term is about $2^{33}q^2p$. The bound then [reaches 1/2](../../code/recursion/proof-cycle-twins-census/sizes.py) near $q=2^{111}$, while with fixed circuits it is still below 1/2 at $2^{124}$.

**Compressions as gates.** A twin might list single compressions, in place of whole hashes. At that level the nullifier is no exception. The hash format enters the proof only through Lemma 3(a) to (c) and the bound on B1 and B2. Theorem 3 of the format page supplies these in its model of BLAKE3's cipher, for the cycle's own proofs and, separately, for folds. Theorem A of [the machine checks](../systems/recursive-machine-checks.md) has the same form, for one step on an ideal cipher. To reach a twin from the format page, we would have to treat proofs and folds in one game. The model would also have to take in key derivations, history proofs, the hashes of records and, for a full twin, the ledger's hashes.

### The applications as ledger moves

The main page's theorems on the ledger need each node of an unfolding to be read as a *move*, one of the steps that Section 2 of [the pruned ledger](../systems/recursive-pruned-ledger.md) allows. Lemma 7 says that a fixed program, the *reader*, does this, given (F\*) and (A). We prove it by going through [the sixteen applications](self-verifying-proof-relations.md), in the terms of those two pages. The argument is that of Lemma 2 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md), for real circuits, and uses no property of the hash beyond cleanness.

Recall the moves. *Pay* and *val* output $\mathrm{it}(D,a)$, the hash of a value statement's digest and an anchor, given a witness. *Copy* outputs 0 or a child's output. *Mix* has an anchor $a$, and opens children as $\mathrm{it}(y,a_0)$, where $a_0$ is $a$, is 0 or lifts to $a$, or is arbitrary if $y$ is a count. It outputs $\mathrm{it}(y',a)$ for a word $y'$ that it *takes*. It takes 0, its children's words, joins (hashes under sn or ls) of taken words, the arguments of taken joins and, given a witness, counts and the digests $f$ of signature statements. *Sync*, *serve*, *bind* and *update* output caches.

*Proof of Lemma 7.* The reader lists the nodes from oldest to youngest, so that children come first, and keeps a list $\mathcal{D}$ of the ledger hashes met so far, indexed by value. It starts with the circuits' constants, among them the eight hashes that define an empty cache tree and the start of trails. At each node it adds the hashes at the positions that (A) names. Suppose that $\mathcal{D}$ stays clean. Then a value fixes its tag and arguments, and no listed hash gives 0.

In an unfolding no table uses the trapdoor branch, so each node's root is the digest $d'$ that its relation gives. The root that a parent holds for a child is the one in that child's table (Lemma 6). Where two parts of a circuit open one tagged hash, the openings agree. So each table meets its relation on the roots of earlier nodes, and by induction these are outputs of earlier moves. Lemmas 9 and 11(c) of the pruned ledger, which need only a clean list, apply to the moves made so far. We also keep an invariant: for each cache that a move outputs, $\mathcal{D}$ holds its whole tree, of depth 8, and each leaf is 0 or a fact that the move gives.

*History.* Let a circuit verify a history or service proof. The unfolding has a table for it, on the statement in the circuit's wires, whose live rows hold with $O$ in the gates. For each port in use, Lemma 1 of [the analysis of the inner proofs](../short-proofs/recursive-inner-proofs.md) gives a run of consecutive live rows, from the record that hashes to the history root down to the port's epoch. The reader finds it by scanning the flags. That lemma reads no output of a dead row, and holds for any function in place of the compression. A run is what the ledger calls a *sweep*. In a history proof, it reads the words $\varphi(\chi,f)$ for the port's key $\chi$, where $\varphi$ is the last block of the nullifier's hash in a light twin and $O_2$ in a full one. In both, $nf_f=\varphi(\chi,f)$ for the $\chi$ of the note's key. In a service proof, the run's links form a trail that ends in the port's word.

*Spending.* In `pay` and `val`, the spend relation gives a witness of V1 to V7, and each spend with birth epoch $`b<e`$ picks a port $(\chi,l)$ in use with $l\le b$. In `pay`, the sweep of that port covers the epochs from $b$ to $e-1$, which is V8. In `val`, the child's anchor is the spend's or lifts to it, and its tree holds a fact $\mathrm{un}(l',e,\chi)$ with $l'\le l\le b$. These are the moves pay and val.

*Caches.* `hs` and `hv` open their anchor on the history root, lead to it by lifts, and give one fact for each port in use. By the sweeps above they are sync and serve. Their trees consist of one page and of empty subtrees, which are in $\mathcal{D}$.

In `bd`, the first lane starts afresh, and a lane that continues another keeps its key, its epoch $e$ and its trail. So a lane in use ends a trail of the words $\varphi(k,f)$ for $`l\le f<e`$, with the last value $L$. It climbs from $\mathrm{sg}(l,e,L)$ to the child's tree by eight listed hashes, so by the invariant that fact is a leaf there. This is bind. (If $l$ has passed below 0 and wrapped around, the interval is empty, and bind asks nothing of it.)

`up` opens one page of the old tree, or of the empty one, by a path of five steps. On a clean list that path runs inside the known tree, so its siblings are known subtrees. The new tree is the old one with that page replaced, and its hashes are in $\mathcal{D}$. An entry that is kept or extended opens as a fact, and so is a fact of the old child. An entry that is taken from the new cache, or that extends an old one, is a leaf of that cache, as in `bd`. The conditions on intervals and anchors are those of update.

*Taken words.* Three patterns recur. A pick in a taken word $u$ lies below $u$ on a path of listed joins, so it is taken, as an argument of an argument. A chain from a taken word through taken words is a sequence of joins. And a join of a list of taken words is taken, level by level, whether a pair is hashed or its left word is kept. Hence `mg`, `wr` and `wc` are mix moves.

In `mv`, the words $A$ and $B$ are taken. A step that takes $v$ off one of them opens it as $\mathrm{ls}(r,v)$, so $r$ and $v$ are taken. Every kept $v$ is of this kind, and what is left of $y'$ at the end is 0 or the rest of $A$ or $B$. Read backward, the kept steps build $y'$ from that rest by joins with the kept words.

*Counts.* Signature checks on a word $x$ either start from the policy's quorum $t\ge 1$ and no seats, or continue $x$, which they open as a count. An active check has a key that climbs to the policy's tree from an unused seat, and a signature on the message. It lowers the number needed, which is at least 1. This is the ledger's step on counts, provided that $x$ is taken and that the policy is opened. The circuit omits that opening only if it continues $x$ with no active check. But a taken count is true, so by Lemma 9 it has a witness in $\mathcal{D}$, and the reader looks the opening up. The mask may become full without a signature, which the ledger allows.

`null` cannot continue the word 0, since no listed hash gives 0. It is a mix without children at the anchor 0, or a copy if it outputs 0. If `sgx` starts afresh, the reader leaves out its child, and has a mix without children at the output's anchor. If it continues $x$, its child's output is $\mathrm{it}(x,a_0)$. The mix has the anchor $a_0$ or 0, and may open this child in either case, as $x$ is a count.

`rl` opens its child, and its picks $x$ and $u$ are taken. Its check ends in a count, which the table need not hash, so the reader evaluates it. Call $u_i$ *kept* if the bits of the join never drop it. Going down from $u$, each node of the join is either a listed join, whose arguments are taken, or equal to its left word. So the kept $u_i$ are taken. If group $i$ is selected, the count has no signature left to ask for, and has the group's message and policy. With S1 and S2 this is a witness for $f_i$, which is therefore taken, and so is $\mathrm{sn}(u_i,f_i)$ for a kept $u_i$. If $u_0$ turns into $f_0$ instead, that word is taken already. The output joins the new words with the same bits, so it reads only those at kept positions.

*Copies.* `dn`, `imp` and `seal` output their child's output. ∎

[The ledger's Lean](../../lean/systems/recursive-pruned-ledger/) covers the free anchor of a count and the copy moves (`roots_free`, `trapdoor_chain`), for supply integrity (`supply_chain`) and for spend authority (`owners_derived_chain`). For its own model of the relations, [the recursive design's library](../../lean/shared/recursive-ledger/) proves the invariants that these moves keep (`RecursiveSoundness.truth`, `CachedHistory.Der.tr`) and turns a cached history into a whole one (`val_rows`), and `endLedger` (Section 10) applies them to the tables of light twins.

### What the signed branch costs

Section 8 describes a trapdoor that also asks for a signature on the *root*, the digest of what is proved, so that showing the preimage of $\tau$ is no longer enough to forge. It adds no bytes to a proof. As a circuit of its own, [we compute](../../code/recursion/proof-cycle-twins-census/call_lengths.py) that it takes 1,688 of the 3,903 blocks available: 1,663 to verify [the signature](../signing/recursive-hash-signer.md), 23 for the header and 2 for the function $\mathsf{F}$. It also adds its matrices to those of the other sixteen. Inside `null`, which already has two signature checks, we [estimate](../zero-knowledge/proof-cycle-node-completeness.md) that it takes one more hash call. The other hiding circuits lose their trapdoor and save a call.

The signature binds the root, and [our signer's bounds](../signing/recursive-hash-signer.md) allow for $2^{64}$ roots. It does not bind the id, the accumulator or the proof's bytes. So, as under Theorem 4, anyone can still rerandomize, merge and cut simulated proofs, or move a group's digests into another tree.

The loss is that the simulator must start from the one circuit that keeps the branch, say `null`, and reach the others by honest steps that pass a child's root on. The first of these steps opens the root, so the simulator must know its opening, and for a partial quorum made by `sgx`, that of its count too. No such steps lead to `pay`, `val` or the four circuits of a wallet's cache, whose proofs keep only witness indistinguishability.

### Two questions

Theorem 4 gives extraction beside simulated proofs in the light hashed twin, for a circuit without children. Does it also hold for a full hashed twin that leaves $\mathsf{F}$ inside the circuits, and for every hiding circuit, if children that use the trapdoor count as requests? We expect so. The first toy of Part C models such a twin, and simulates a circuit with one honestly proved child.

Theorem 1 lets a header appear below itself, which does no harm because TV marks proofs by their last states. But a header holds the accumulator, which depends on the fold's challenges. With a few more bad challenges, Lemma 4(a) of the format page shows that no child has its parent's accumulator. Is a repeated header also rare along longer paths?
