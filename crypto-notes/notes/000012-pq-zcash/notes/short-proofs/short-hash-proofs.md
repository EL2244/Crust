# Short hash-based proofs, and what they cost

## 1. Summary

[Tachyon](../../01-tachyon.md) allows one proof to vouch for all the payments in a block. Because it works over curves, its proofs are very short: [as of 1 December 2026](../../code/shared/tachyon-sizes), a wallet's proof is 6.2 kB and the block's is 17.7 kB. The aim is to see how close to these sizes a hash-based proof can come.

We start from [the recursive design](../systems/recursive-design-specification.md), which checks sums and signatures inside hash-based proofs that anyone can merge. We take its 81 kB variant, named for the size of a mergeable proof. There a block ends in a final proof of 60 kB, made by the same proof system. We call it the *plain block proof*. Most of its bytes are openings of Merkle trees.

Two ideas shorten it. The first is to open fewer positions, by using a very redundant code and a test that gets more soundness from each one. This gives our *commit-first proof*, of 28 to 31 kB. The second is not to send the openings at all, and to prove instead that they exist. This gives a stack of two or three proofs, a *terminal*, of 15 to 18 kB. So a terminal is about as short as Tachyon's block proof, and a commit-first proof is under twice its size.

The bytes have a price. On one core, the plain block proof takes 0.60 s to make, the commit-first proof 1.1 s at 30.8 kB or 3.0 s at 28.8 kB, and a terminal 2.4 to 7.7 s. Section 3 compares them all. The short proofs also keep every assumption of the plain one. They add a coding theorem of our own, and they lean further on the random-oracle heuristic.

The trade runs backward too. The plain proof already needs another coding theorem of ours, and at 66 to 212 kB it can use simpler or published ones (Section 4). The same ideas also shorten the proofs of [the tower design](short-tower-block.md), which stacks four fixed levels of proof. Its proofs for blocks of 512 to 12,288 payments fall from 95–138 kB to 14–24 kB, and a wallet's proofs from 145 kB to 60–74 kB (Section 5).

## 2. Two ideas

### Fewer queries

Our proofs have the shape of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover lays its witness out as a table. It reads each row as a polynomial of degree below $k$, evaluates it at $n$ points, and commits to the resulting columns in a Merkle tree. The rows are now Reed–Solomon codewords of *rate* $k/n$. A few rounds of sumcheck reduce the statement to a claim about a combination of the rows. The prover sends that combination, and the verifier compares it with some columns chosen at random.

Each such *query* costs a whole column and a Merkle path, so we want few of them. Suppose that we can extract a witness whenever the combination agrees with at least $a$ columns. A cheating prover then passes a query with probability below $a/n$, and the query is worth $\log_2(n/a)$ bits of soundness. The usual analysis stops at the *Johnson radius*, where $a\approx\sqrt{kn}$ ([Chapter 6](../../06-short-proofs.md)). We can make a query worth more by lowering the rate, which costs the prover a larger tree, or by finding an analysis that works with a smaller $a$. We do both.

Here are the numbers for [a 28 kB proof of ours](flat-wallet-proof.md#appendix-a-shapes), for a test circuit of 1,532 hash calls. It has $k=1{,}165$ and about 1.5 million columns. The Johnson radius asks for agreement on about 42,000 of them, which makes a query worth 5.2 bits. Our analysis needs only 2,582, which makes it worth 9.2 bits. We aim for 132 bits, and get 22 by *grinding*, a proof of work that the prover must do before it sees the queries. The other 110 take 12 queries in place of 22, at about 1.3 kB each.

The difficulty is that so little agreement no longer identifies a table. Our bound on the number of candidates is exponential. So, straight after the commitment, the verifier asks for combinations of the rows at points outside the code's domain, about two hundred of them in our example. Such *out-of-domain samples* come from the DEEP-FRI of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). The answers single out at most one candidate, and the sumcheck has to be sound only for that one. At the end, one short message lets the verifier test the answers, the final claim and the agreement together. This is [our projected-quotient test](projected-quotient-testing.md), stated in Appendix A.1. Our example, the *flat wallet proof* of Appendix B, ends in this test and is sent as it is, with no other proof on top. The commit-first proof does the same for a block.

### Hidden layers

Even a dozen columns are long, and so are the combinations that they are compared with. But look at what the verifier does with them. Once the challenges and a few short messages are fixed, it only hashes them and checks linear equations. That is a simple job to hand to another proof.

A *hidden layer* is a proof whose openings and long messages are never sent. The layer above it proves that they exist, match their digests and pass the checks. A terminal has one hidden layer that proves the statement, perhaps a second that proves the openings of the first, and a last layer that is sent in full. [The page on terminals](recursive-backend-block-proof.md) specifies them.

The catch is that a hidden layer is analyzed with its hash as a random oracle, while the layer above computes that same hash in a circuit. A circuit cannot call an oracle. So we analyze the outermost layer with its hash ideal, assume that the real hash does as well, and then start afresh on the layer below. We call each such use of the random-oracle heuristic a *heuristic step*, and count the steps as part of a proof's price. Appendix A.4 makes them precise.

Throughout, attackers are classical unless we say otherwise, and bounds treat hashes as ideal. For BLAKE3 this includes [our assumption](../systems/hash-modes.md) that calls under public keys or counters act as a random oracle. We size every round of a proof to err with probability at most $2^{-132}$, so that $2^{128}$ tries find a bad challenge with probability at most $1/16$.

## 3. Shorter block proofs for the recursive design

To finish a block, the *block prover* takes the merged proof of all its payments and rerandomizes it, which makes it unlinkable to the original. It then proves a *block circuit*, which verifies the fresh proof. Nobody merges the result again, so it can come from any proof system that validators are willing to run.

Opening fewer positions gives two such proofs, which differ in how they treat the additions inside the circuit's BLAKE3 calls. The commit-first proof commits to every carry, and makes its own trees and challenges with BLAKE3 too. The *four-layer proof* commits to every fourth carry, recomputes the others in four layers of gates, and uses SHAKE128. Neither has a hidden layer. [Their page](commit-first-block-proof.md) specifies both, and calls the plain proof the *seal*.

On small blocks, the options compare as follows. Timings, taken on a single core of a Xeon Platinum 8375C, are medians for [the first five rows](../../code/short-proofs/commit-first-block-proof/block/times.out) and for [the terminals](../../code/short-proofs/recursive-backend-block-proof/recursive-design), except that the terminals' verification times are means. Proving times cover about 0.3 s of rerandomization as well. The final two columns tally what each proof assumes on top of the plain proof, which uses no hash function but BLAKE3.

| Block proof | kB | Time to prove, s | Time to verify, ms | Added steps | Added hash functions |
|-|-|-|-|-|-|
| [Plain](../recursion/self-verifying-proof-format.md) | 59.8 | 0.60 | 9 | 0 | 0 |
| Commit-first, fast | 30.8 | 1.1 | 13 | 1 | 0 |
| Commit-first, middle | 28.8 | 3.0 | 13 | 1 | 0 |
| Commit-first, short | 28.1 | 7.5 | 14 | 1 | 0 |
| Four-layer proof | 27.7 | 3.0 | 13 | 1 | 1 |
| Terminal of two layers, faster | 17.7 | 2.4 | 31 | 2 | 2 |
| Terminal of two layers, shorter | 17.0 | 4.7 | 31 | 2 | 2 |
| Terminal of three layers | 14.6 | 7.7 | 51 | 4 | 2 |

A terminal brings in SHAKE128, which is built on Keccak, for its hidden layers, and BLAKE2b for its last. Each layer costs a step. The three-layer terminal pays a fourth to save sending the recursion's *accumulator*, a deferred claim that validators check directly. A short hashed argument stands in for it (Section 5 of [the page on options for terminals](terminal-proof-dials.md)).

Some of the gain comes simply from working longer. Retuned to take about as long as the fast and middle commit-first proofs, the plain proof shrinks to 52.7 and about 48 kB. At equal time, then, the commit-first proof saves 19 to 22 kB.

**What committing first buys.** The commit-first proof is slightly longer than the four-layer proof, but it brings in no new hash function, and it commits to more of its computation. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail when the uncommitted part of a circuit is deep enough to compute the proof's own challenges. Once all the carries are committed, every wire of a hash call is an XOR of committed bits and constants. The other short proofs leave several levels of gates uncommitted. Committing is a precaution, and we have no theorem that it suffices.

**What is proved.** All the short proofs need our analysis of the projected-quotient test to reach their 132 bits per round. Published coding bounds, composed in our own way, guarantee at most 47 bits for the weakest round of the commit-first proof, and 39 for the four-layer proof. These are weaker guarantees for the same protocols. For terminals we have no figure from published bounds alone.

Theorem 10 of [the commit-first proof's page](commit-first-block-proof.md), and the proposition after it for the four-layer proof, extract a satisfying assignment of the block circuit when the proof's own hash calls are ideal and the verifier's files are correct (Section 6 below). Both results assume that no circuit and no other code makes hash calls with the proof's tags. Outside the circuits this is only a convention, and for the four-layer proof, where it asks that no registered circuit compute Keccak-f, it is untested. Theorem 10 also takes an assumption on how to count a known symmetry of BLAKE's rounds, which appears when all the words of a message block are equal (see [Guo et al.](https://eprint.iacr.org/2013/467), and Appendix A of [the one-proof design](../systems/one-proof-design.md)). Both results bear on supply integrity, that no value is created, and not on theft. For terminals, Theorem 11 and Lemma 15 of [their page](recursive-backend-block-proof.md) give such an assignment, with one heuristic step for each layer. Their hypotheses include that the verifier's files conform in the sense of that page, that its program imports the block circuit, and that no other code makes hash calls with the terminal's tags. Deciding the accumulator by a hashed argument takes one more step.

An assignment is not yet a valid block, because the circuit verifies another proof, which verifies others in turn. The recursive design [assumes](../../07-recursion.md) that this whole tree can be extracted from an accepted plain proof (Section 7 of [its proof format](../recursion/self-verifying-proof-format.md)). To reach that assumption, we run the plain prover on the extracted assignment. This reduction needs the assumption to cover the reduction itself, and one more heuristic: that on a malicious assignment, the plain prover's attempt still succeeds at least half the time. That is Assumption (Cb) of [the page on the plain proof's completeness](seal-completeness.md), whose Theorem AS gives the reduction for terminals, for events that public data decide on a chain that spans no upgrade. It also assumes five facts about the code and files, (t1) to (t5), and Assumption (apart): signing devices send no proofs and do not query the terminal's hashes, and validators hold no secret and use those hashes only for the terminal. Section 6 of [the commit-first proof's page](commit-first-block-proof.md) gives it for that proof.

The commit-first proof allows a second reading. Following [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646), one can conjecture that a recursive proof is as secure as a non-succinct twin that lives in the random-oracle model. Section 6 of [the commit-first proof's page](commit-first-block-proof.md) shows how our adaptation of that conjecture covers the proof with no added step. Proposition 11 there proves extraction for its twin, given correct twin circuits, a layout that passes the checker, and bounds on the round errors and the layout of hash calls. The commit-first and plain proofs then rest on two instances of one conjecture, and neither instance is known to imply the other.

**Privacy.** None of these block proofs shows more than the mergeable proof inside it, but we do not rely on them to hide that proof. Whoever holds it can recompute the commit-first proof, for example, and so link the two. That is why the block prover must rerandomize first, and keep the fresh proof to itself. Validators do not check that it has.

**Whole blocks.** A longer proof can still make a smaller block. Without memos, each of our two-input payments adds [352 bytes](../systems/recursive-design-specification.md) to the chain, and [Tachyon's](../../code/shared/tachyon-sizes) adds 755 to a merged block. So [our block is the smaller](../../code/short-proofs/short-hash-proofs/sums.out) from 3 payments with the shortest terminal, 28 with the middle commit-first proof and 105 with the plain one. If Tachyon's payment creates a third note and adds 947 bytes, the counts are 3, 19 and 71. (One or two payments are shorter unmerged, under Tachyon's wallet proofs.) A post-quantum memo reverses the comparison. With ML-KEM-1024 it brings our payment to [about 2.3 kB](../systems/recursive-design.md), and Tachyon's large blocks are then smaller, as long as its own memos average under 1.5 kB per payment, or 1.3 with the third note.

## 4. Longer proofs from simpler coding theorems

The recursive design's own proofs repeatedly *fold* their committed rows, replacing two words $u$ and $v$ by $u+zv$ for a random $z$. The 81 kB variant ends this process early with another test of ours that works past the Johnson radius, the polynomial-multiplier test (Theorem 1 of [its page](reed-solomon-polynomial-multipliers.md)). In this test, most of the 132 bits rest on our theorem. At the same parameters, the unique-decoding bound of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) guarantees 31 to 43 bits, and a finer analysis in Section 6 of [the page on folded openings](folded-tower-openings.md) raises this to 44 to 47. These are weaker guarantees for the same protocol.

What would it cost to do without our test? The prover can send its last folded row in the clear. Each fold then needs one fact, *mutual correlated agreement*: for all but a few $z$, if $u+zv$ agrees with a codeword on a large set of points, then $u$ and $v$ each agree with a codeword on that same set.

The larger the sets, the easier this is to prove and the less each query is worth. At rate $\rho$, the Johnson radius takes sets holding just over a fraction $\sqrt{\rho}$ of the points. The cube-root bound needs just over $\rho^{1/3}$. That radius comes from DEEP-FRI, and [Gao, Kan and Li](https://eprint.iacr.org/2024/1810) and [Zeilberger](https://eprint.iacr.org/2024/1843) prove mutual correlated agreement at it. Unique decoding needs $(1+\rho)/2$. At rate $1/64$, a query is worth about three bits, two bits and one bit in turn. We built [a variant for each radius](self-verifying-proof-coding.md), all with at least 132 bits per round. [Times](../../code/short-proofs/self-verifying-proof-coding/times.out) are on one core, as multiples of the 81 kB variant's.

| Coding theorem | Mergeable proof, kB | Block proof, kB | Wallet's time | Block prover's time |
|-|-|-|-|-|
| Polynomial-multiplier test | 81 | 60 | 1 | 1 |
| Johnson radius | 104 | 66 | 1.2 | 2.8 |
| Cube-root bound | 128 | 107 | 2.3 | 1.9 |
| Unique decoding | 270 | 212 | 1.65 | 1.6 |

The 104 kB variant can rest on Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), or on Lemma 5 of [the page on folded openings](folded-tower-openings.md). Its block proof looks nearly free, but the prover works harder for it. At equal time in [our cost model](../../code/short-proofs/self-verifying-proof-coding/search.out) it takes 78 kB, 31% more than the plain one. A commit-first proof brings it down to [30 to 33 kB](../../code/short-proofs/commit-first-block-proof/block/johnson.out), though that brings back a coding theorem of ours, the projected-quotient test.

The 128 kB variant rests on the cube-root bound as stated in Lemma 4(i) of [the page on these variants](self-verifying-proof-coding.md), where the proof takes a few lines. The 270 kB variant rests on Lemma 5 there, which follows from Theorem 4.1 of Ben-Sasson et al. Longer proofs are also more work to verify in a circuit. So the widest merge takes 32 or 16 proofs in place of 64, and merging 500 payments costs 1.9 or 3.5 times as much. The 270 kB variant also exceeds the design's limits on the size of small relayed items.

Only the coding theorem changes down the table. The rest of the analysis is our own in every variant, and each assumes extraction, so none has an overall security level. Hiding for the three larger variants is Proposition B of [their page](self-verifying-proof-coding.md), for provers with true randomness and under three assumptions on the circuits and provers, which Section 4 there lists. The coding theorems of the first three rows are proved in Lean, in the forms that our pages state, as [`basic_powers_form`](../../lean/short-proofs/reed-solomon-polynomial-multipliers), [`johnson_count`](../../lean/short-proofs/folded-tower-openings) and [`Cube.cube`](../../lean/shared/unseeded-recursion/TowerProofs/CubeRootAgreement.lean).

## 5. The tower design

The tower design replaces unbounded recursion by four fixed levels. A payment is a *group* of four actions, the slots in which it spends or creates notes, as Zcash calls its coins. The wallet makes two hiding proofs for it, a *value proof* and a *signature proof*. The value proof verifies a *history proof*, never sent, that the notes have stayed unspent. A miner *absorbs* many wallet proofs by proving their verifier in a *batch proof*. Last, a *top proof* verifies the batches. It also hides each payment's anchor, the state of the pool that the payment refers to, and drops payments that a rival block has taken.

History, wallet, batch and top make four heuristic steps. We call the design's own wallet proofs the *base wallet proofs*. The table shows what the two ideas do to these and to the top proof. A terminal of two layers replaces the top proof, so it adds only one step. A terminal may instead sit over an *inner top proof*, which is still made, since the terminal verifies it, but never sent: it has no mask, so the block prover must make it with a fresh, secret salt and keep it private. Then every layer adds a step.

| What is proved | Baseline, kB | Short form | kB | Added steps |
|-|-|-|-|-|
| A block of 512 payments | 95 | Terminal of two layers | 17.7 | 1 |
| | | Terminal of three layers, over an inner top proof | 14.3 | 3 |
| | | [Tagged layers](../../code/zero-knowledge/hidden-proof-layers/blocks-times.out) | 21.6 | 0 |
| A block of 12,288 payments | 138 | Terminal of two layers | 23.6 | 1 |
| | | Terminal of three layers, over an inner top proof | 14.7 | 3 |
| One payment | 145 | Flat wallet proofs | 60–74 | 0 |
| | | Flat product proof | 33.6 | 0 |
| | | Wrap | 26.7 | 1 |
| | | Double Wrap | 18.4 | 2 |

**Blocks.** A terminal of two layers takes [11 to 24 core-seconds](../../code/short-proofs/recursive-backend-block-proof/blocks-times.out) to make, where the top proof takes 0.9 to 6.9. It takes 71 to 110 ms to verify, against 3.4 to 4.4, and a rival block means proving it again. Sections 2 and 7 of [the page on terminals](recursive-backend-block-proof.md) have the measurements, also for two other ways of merging the tower design's proofs. A terminal must also hide what the top proof hid. So its lowest layer is masked, from 32 fresh bytes for each attempt. For a true witness and classical queries, Theorem 16 there simulates all that the upper layers read of that layer, if its hashes are ideal and the first block of each of its columns holds 256 bits from the rows of data. We have no simulator for the whole proof, since the upper layers prove real Keccak calls where the simulator has programmed them. So hiding uses the random-oracle heuristic too.

A *tagged layer* is a hidden layer that costs no step. Its prover is forced to pass an encoding of its witness through the last layer's oracle, where an extractor can read it (Appendix D). Soundness then rests on rewinding a classical attacker, and on an assumption about the mean time needed to find collisions in SHAKE256. Hiding has a proof on paper, for classical attackers and for provers that mask the lowest layer, add random pads to the tagged rows and keep three rules on nonces, keys and salts. It programs the last layer's oracle, and assumes that a keyed mode of SHAKE256, of our own design, is a pseudorandom function (Theorem 11 of [the page on tagged layers](../zero-knowledge/hidden-proof-layers.md), with the remark after it).

**Wallet proofs.** The flat wallet proof of Appendix B halves what a wallet sends. A pair takes 0.6 to 2.1 s to make in place of 0.2 s, and 1.1 to 1.8 times as long for a miner to absorb (Section 2 of [its page](flat-wallet-proof.md)). Published coding bounds guarantee its weakest round at most 39 bits, or 47 with three trees, much as they give the base proofs 37 to 39 (Section 6 there). The rest of the 132 bits comes from Theorem A1. A *product proof* sets the value and signature circuits side by side in one proof, and nearly halves the bytes again. But whoever makes it sees the account's verification key and signature, and must wait for the signature to exist. So it gives up [private delegation of proving](../../goals.md#r4), and [signing and proving in either order](../../goals.md#r6).

**Wraps.** Anyone who holds wallet proofs can shorten them, by proving that their verifier accepts. The *wrapping layer* of Appendix C does this for a verifier written as a program of Keccak calls and field arithmetic. It comes in two forms. *Compress* gives a final proof. *Wrap* gives a proof whose verifier is again such a program, so it can be wrapped once more or absorbed. These wraps are public functions of the proofs inside, and so are linkable to them. None of our hiding block proofs takes a Wrap as input. Appendix F.2 has their sizes.

## 6. What the proofs cover

The appendices analyze one layer at a time. They show that a layer is sound as an interactive oracle proof, and Appendix A.4 says when that carries through Fiat–Shamir with the layer's hash ideal. No theorem composes the layers, since a heuristic step lies between each and the next. When Appendix F.1 adds up their errors, the sum only checks that the parameters are consistent. Appendix F.3 says which parts are proved in Lean.

Any soundness claim about a compiled proof presumes that the *circuit files*, the fixed data from which a verifier loads its circuit and parameters, are correct. Our loaders make no such guarantee. Remove two constraints from a circuit below the commit-first proof and that proof's files still load, while [a forged proof](../../code/short-proofs/commit-first-block-proof/block/forge.out) passes verification under them. A separate check against the registered circuits has to keep such files out (see Section 7 of [that proof's page](commit-first-block-proof.md)). Wraps and terminals trust the inner circuit too, as they prove no more than that its verifier accepts (Section 7 of [the page on terminals](recursive-backend-block-proof.md)).

So validators must fix the digests of both sets of files, the short proof's and the inner circuit's, and the checks must be repeated whenever either changes. They must derive the list of payments from the chain's own data, and cap the length of a proof. No identifier may depend on a proof's bytes, since one statement has many proofs.

A hiding prover has a duty too, which is to draw fresh randomness on every run. Ours expand a seed, with SHAKE128 or BLAKE2b assumed to be a pseudorandom function. They leak information about the witness if they run twice on the same randomness and a fault disturbs one of the runs. This is the differential fault technique that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) apply to deterministic signatures.

The tests that come with the code flip single bits of a proof, and run provers that cheat at one step and adjust the later messages. On small circuits the verifiers refuse all 11,650 flips for [the commit-first proof](../../code/short-proofs/commit-first-block-proof/tests/run.out), all 720 for [toy terminals](../../code/short-proofs/recursive-backend-block-proof/toy.out) and all 1,677 for [the flat wallet proof](../../code/short-proofs/flat-wallet-proof), and they refuse every cheat that takes effect. Shorter runs on the real block circuit, for [commit-first proofs](../../code/short-proofs/commit-first-block-proof/block/run.out) and [terminals](../../code/short-proofs/recursive-backend-block-proof/recursive-design/tests.out), and those for [the wraps](../../code/short-proofs/short-hash-proofs/wrap/test.out), give the same result.

## 7. Open problems

Can a hash-based proof reach the 6.2 kB of Tachyon's shortest proof? Our prototypes reach 9.9 to 11.6 kB when their trees use twelve rounds of Keccak in place of SHAKE128's 24. That is the permutation of the TurboSHAKE of [Bertoni et al.](https://eprint.iacr.org/2023/342) The shortest of these proofs has only 128 bits per round and a far slower prover (Appendix F.2). Appendix E proves lower bounds, but only for two narrow classes of layered proofs and a prover of limited work, so they leave the question open. We evaluate them at 6.5 to 7.5 kB for SHAKE128, with 132 bits per round and budgets of $2^{27}$ to $2^{31}$ calls for each tree and each grinding. For twelve rounds, at $2^{30}$, they fall to 5.6 and 6.0 kB, below Tachyon's figure.

Quantum attackers are the next question. Theorem A5 has a quantum clause, but we have not carried it over to the hash layouts used here. For the flat wallet proof there is a sketch, after Proposition 15 in Section 5 of [its page](flat-wallet-proof.md).

Last, can the checks on circuit files derive the inner circuit from its source, so that the registered circuits need not be taken on trust, and cover every use of BLAKE3 in the ledger?

## Appendix A. Common tools

The flat wallet proof, the wraps and the layers of a terminal share a plan. The prover P commits to a table. Short rounds (A.3) reduce the statement to one linear claim about it. A fold (A.2) puts that claim in a form that the verifier V can give to the projected-quotient test (A.1). Fiat–Shamir then removes the interaction (A.4).

We write "→ $x$" when V draws a challenge $x$. A protocol is *round-by-round (RBR) knowledge sound* if two things hold. Before each challenge, the transcript so far fixes a *bad set* of its values, whose density is at most that round's *error*. And an extractor that reads the committed oracle and the whole transcript finds a witness in every accepted run with no bad challenge. Letters are local to an appendix.

### A.1 The projected-quotient test

If a polynomial $f$ has $f(\xi)=y$, then $(f(x)-y)/(x-\xi)$ is a polynomial in $x$ of lower degree, and V can evaluate it at any opened column. Every out-of-domain sample gives such a quotient, and so does the final claim. They have values in large extension fields, and sending them all would be costly. So V chooses a random linear projection down to the small field of the table, and P sends only the projected polynomial.

This economy lets more than polynomials through. A table of values $g(x)/p(x)$, with $p$ linear, can pass if the projection happens to cancel the pole. For one projection to a 32-bit field, that has probability $2^{-32}$, far too large to ignore. So the theorem extracts a *fraction* with a denominator of small degree, and the protocols that use it are built to be sound for fractions.

**Parameters.** Let $F\subset K$ be finite fields, with $Q=|F|$ and $D=[K:F]\ge 2$. Fix the following integers.

| Parameter | Role |
|-|-|
| $w\ge 1$ | The number of rows |
| $k\ge 2$, with $d=k-1$ | Honest rows have degree below $k$ |
| $\ell\ge 1$ and $w'\ge 1$ | The number of samples, and of exponents used in each |
| $\eta\ge 1$ | The number of projections, or *test rows* |
| $n\le Q^{\eta}$ | A bound on the number of columns |
| $a$, with $m=a-d$ | The agreement at which we extract |
| $s_0\ge 0$ | A bound on the norm, defined below, of the extracted fraction |
| $D'\ge 2$ | A lower bound on the degree of the final claim's point |
| $1\le t_0\le m$ | A cutoff used only in the analysis |

Fix also reals $\mathsf{e}=\exp(n/Q^{\eta})$, $\alpha>0$ and $`0<\mu\le\tau\le\mathsf{e}`$, such that $\omega=Q^{-\eta D}\mathsf{e}/\tau\le 1$. The oracle defines at most $n$ *points* $(x,v)\in F\times F^w$, each a position with a column. A set of points is *transversal* if its positions are distinct.

**Samples.** Row $i$ has an exponent $`0\le e_i<w'`$ and a constant $\beta_i\in K$. Rows that share an exponent have constants that are linearly independent over $F$. For $j=1,\ldots,\ell$, V draws $(\xi_j,a_j)$ uniformly from $A_j\times K$ and puts $`\varphi_j=(\beta_ia_j^{e_i})_i`$. P answers with $y_j\in K$. For honest rows $f$, the answer is $\langle\varphi_j,f(\xi_j)\rangle$.

There are two ways to choose the sets $A_j\subset K$. In *class sampling* they are disjoint sets of elements of degree $D$ over $F$, each closed under conjugation. In *one-set sampling* they are all one such set $A$. (V may instead draw from all of $K$, and reject a value that lies in a proper subfield.) Put

```math
\mathcal{E}(\delta,c)=\frac{\big((\delta+c\sum_j|A_j|)/\ell\big)^{\ell}}{\prod_j|A_j|}\qquad\text{or}\qquad\mathcal{E}(\delta,c)=\prod_{i=0}^{\ell-1}\Big(\frac{\delta+Di}{|A|}+c\Big)
```

for class or one-set sampling, and put $c_0=(w'-1)/|K|$ and $c_1=w'/|K|$. Then $\mathcal{E}(\delta,c_0)$ bounds the probability that a fixed nonzero vector of polynomials over $F$ of degree at most $\delta$ answers zero to every sample.

**The claim and the test.** At any later time a final claim $\langle\psi,f(\theta)\rangle=y'$ is fixed. It consists of a finite commutative $F$-algebra $\mathcal{R}$, weights $\psi\in\mathcal{R}^w$, a value $y'\in\mathcal{R}$, and a point $\theta\in\mathcal{R}$ whose minimal polynomial has only irreducible factors of degree at least $D'$. The quotients at a point of the oracle are

```math
\mathsf{q}(x,v)=\bigg(\Big(\frac{\langle\varphi_j,v\rangle-y_j}{x-\xi_j}\Big)_j,\ \frac{\langle\psi,v\rangle-y'}{x-\theta}\bigg).
```

V draws a uniform $F$-linear map $\gamma:K^{\ell}\times\mathcal{R}\to F^{\eta}$. P sends $`z\in F[X]_{<d}^{\eta}`$, which *agrees* at $(x,v)$ if $z(x)=\gamma(\mathsf{q}(x,v))$.

**Fractions.** A pair $(p,g)\in F[X]^{1+w}$ stands for the rows $g/p$. Its *norm* is $\max(\deg p,\deg g-d)$, so honest rows $(1,f)$ have norm 0. Its *defect* is $\Delta=\langle\psi,g(\theta)\rangle-y'p(\theta)$, which vanishes when the pair meets the final claim. It is a *fraction* if $p$ is monic and its $1+w$ entries have no common factor. For a transversal set $E$ of $a$ points, let $N(E)$ be the space of pairs of norm below $m$ that fit everything: $g(x)=p(x)v$ on $E$, $\Delta=0$, and $\langle\varphi_j,g(\xi_j)\rangle=y_jp(\xi_j)$ for all $j$. An extractor can compute $N(E)$ by linear algebra.

**Counts.** The samples can fail in two ways. First, two likely fractions may give the same answers. The number of fractions of norm $s$ that fall $u$ points short of the agreement $a$ is bounded by $\Lambda(s,u)$. We weight each by $\mathsf{w}(s,u)$, a bound on its probability of passing, capped at $\tau$:

```math
\Lambda(s,u)=\min_{s<m'\le\min(2s+1,m-u)}\frac{Q^{2s+2-m'}-1}{Q-1}\binom{n}{d+m'}\Big/\binom{a-u}{d+m'},\qquad\mathsf{w}(s,u)=\min\Big(\tau,\ Q^{-\eta(s+u)}\,\mathsf{e}\,\frac{n^u}{u!}\Big).
```

Second, a set $E$ may be *split*, meaning that $N(E)$ holds two pairs that are not multiples of one fraction. We have two bounds for the split sets that pass with probability $Q^{-\eta\rho}$. The *basic* one, for $n\le Q$, is

```math
\mathsf{s}_{\rho}^0=\binom{n}{2}Q^{2\rho}\,\mathcal{E}(\rho,c_0)\binom{n}{d+\rho}\Big/\binom{a-\rho}{d}.
```

The *sharp* one is for one-set sampling. For any $m'$ with $\rho+2\le m'\le m$, and with $\mathsf{x}=\max(\rho,3\rho-m'+2D^2-2D+1)$, it is

```math
\mathsf{s}_{\rho}^{+}=\bigg(1+\binom{m'+1}{2}\bigg)(\ell+1)\Big(\frac{Q}{Q-1}\Big)^{\ell+2}Q^{\mathsf{x}}\,\mathcal{E}(m',c_1)\binom{n}{d+m'}\Big/\binom{a-\rho-2}{m-m'}.
```

**Theorem A1 (the test, in basic and sharp forms).** For each $`\rho<t_0`$, fix in advance $`\mathsf{s}_{\rho}`$ to be $`\mathsf{s}_{\rho}^0`$ (if $n\le Q$) or any $`\mathsf{s}_{\rho}^{+}`$ (under one-set sampling). At $\rho=m-1$, where there is no sharp form, it may be 0. Put

```math
\varepsilon_1=\mu^{-2}\sum_{s+u<t_0}\ \sum_{s'+u'<t_0}(\Lambda\mathsf{w})(s,u)\,(\Lambda\mathsf{w})(s',u')\,\mathcal{E}(d+s+s',c_0+\omega)+\alpha^{-1}\sum_{\rho<t_0}Q^{-\eta\rho}\mathsf{s}_{\rho},
```

```math
\varepsilon_2=Q^{-\eta t_0}\binom{n}{d+t_0}\Big/\binom{a-t_0}{d}+\alpha+\mu+Q^{-\eta\min(s_0+1,D')}\,\mathsf{e}.
```

Outside a set of samples of density at most $\varepsilon_1$, a fixed rule takes the points, the samples and the answers $y$, and names either one fraction $`\pi^{*}`$ or none. For every $y$ and every final claim, the following then holds outside a set of maps $\gamma$ of density at most $\varepsilon_2$. If some $z$ agrees on a transversal set $E$ of $a$ points, then $`\pi^{*}`$ exists, has norm at most $s_0$, and satisfies $`\Delta(\pi^{*})=0`$ and $`0\ne N(E)\subset F[X]\pi^{*}`$.

*Proof.* This is Theorem 1G of [the page on the test](projected-quotient-testing.md) with larger constants. We may assume that $n\ge a$. With cutoff $t_0-1$, that theorem and Lemma 6 there give $\varepsilon_2$ and the first sum of $\varepsilon_1$ as written. They also give one term for split sets for each $\rho\le\min(t_0-1,m-2)$, and it is enough to bound that term by $`\mathsf{s}_{\rho}`$.

For the sharp form, Theorem 4 there, for one set and packed rows, gives $`\mathsf{s}_{\rho}^{+}`$ with $\rho+2$ in place of its first factor. That factor exceeds $m'\ge\rho+2$.

For the basic form, take sets of $d+\rho+2$ points. The term is then $`(Q/(Q-1))^2Q^{2\rho}\,\mathcal{E}(\rho,c_0)\binom{n}{d+\rho+2}/\binom{a-\rho-2}{d}`$. Since $m-\rho\ge 2$ and $n\le Q$,

```math
\frac{\binom{n}{d+\rho+2}}{\binom{n}{d+\rho}}\le\frac{(n-1)(n-2)}{(d+1)(d+2)},\qquad\frac{\binom{a-\rho}{d}}{\binom{a-\rho-2}{d}}\le\frac{(d+1)(d+2)}{2},\qquad\Big(\frac{Q}{Q-1}\Big)^2\le\frac{n}{n-2}.
```

The product of the three bounds is $\binom{n}{2}$. ∎

The theorem names no candidate until $y$ is sent, so a protocol may not treat the commitment alone as binding. And when challenges come from a hash, the samples and $\gamma$ must be expanded from a full 256-bit state. For $D'\le D$, both forms are [proved in Lean](../../lean/short-proofs/flat-wallet-proof) as `twoCoins` and `sharp_bound_iid`, with the scope given in Appendix F.3.

### A.2 The fold

From here on, $K=\mathrm{GF}(2^{128})$ and $F=\mathrm{GF}(2^{32})$, so $+$ is XOR.

Our protocols end in a claim about a weighted sum of the table's coefficients, but the test checks only an evaluation of the rows. To bridge the two, fix a monic $\sigma\in F[X]$ of degree $\kappa\le d$, and polynomials $X_c\in F[X]$ of degree $c$ for $`c<\kappa`$. These cut each row into $\kappa$ short polynomials, by $`f_i=\sum_cX_c\,f_{ic}(\sigma)`$. The weights are written as polynomials $`B_{ic}`$, and P sends the short polynomial $`h=\sum B_{ic}f_{ic}`$, from which V can read the weighted sum. It remains to check $h$ at a random point $\zeta$. Reducing a row modulo $\sigma+\zeta$ evaluates all its pieces $`f_{ic}`$ at $\zeta$ at once, and that is a claim that the test can take.

So let $\zeta\in K$ have degree $D$ over $F$, and put $\mathcal{R}=K[X]/(\sigma+\zeta)$, $\theta=X$ and $D'=D$. For $r\in\mathcal{R}$, let $`\{r\}`$ be its representative of degree below $\kappa$, and $\mathrm{top}(r)$ the coefficient of $X^{\kappa-1}$ in $`\{r\}`$. Let $`X_c^{*}`$ be the basis dual to $X_c$ under the pairing $(r,r')\mapsto\mathrm{top}(rr')$.

A fraction $(p,g)$ is cut up in the same way, once its denominator is cleared. Let $\bar{p}$ be the characteristic polynomial of multiplication by $\sigma$ on $F[X]/p$. Then $p$ divides $\bar{p}(\sigma)$, and we define polynomials $`\Gamma_{ic}`$ by $`g_i\bar{p}(\sigma)/p=\sum_cX_c\,\Gamma_{ic}(\sigma)`$. The pieces of the fraction are $`\Gamma_{ic}/\bar{p}`$. If its norm is at most $s_0$, then $`\deg\Gamma_{ic}\le d/\kappa+s_0`$.

**Lemma A2 (the fold).** Let $`h,B_{ic}\in K[Y]`$, and put $`\Psi=h\bar{p}+\sum B_{ic}\Gamma_{ic}`$. Let $`t^{*}\in\mathcal{R}`$ and $\psi$ satisfy $`t^{*}\psi_i=\sum_cB_{ic}(\zeta)X_c^{*}`$ for all $i$. If $\Delta=0$ and $`\mathrm{top}(t^{*}y')=h(\zeta)`$, then $\Psi(\zeta)=0$.

*Proof.* Multiply $\Delta$ by $`t^{*}\bar{p}(\sigma)/p`$ and apply $\mathrm{top}$, using $\sigma=\zeta$ in $\mathcal{R}$. ∎

So $\Psi=0$ says that $h$ is the honest message for the fraction. Lemma 2(a) of [the flat wallet proof's page](flat-wallet-proof.md) shows how V computes one test row at an opened column, and its weights are drawn afresh for each of the $\eta$ rows.

**Corollary A3 (a protocol around the test).** Consider this protocol.

1. P sends the oracle, V draws the samples, and P sends $y$.
2. They run a protocol $\Pi$ that uses no oracle, and that ends in the polynomials $`B_{ic}`$ and $h$ and some checks on its messages.
3. V draws $\zeta$ from a set $Z$ of elements of degree $D$. P sends $y'$, and V checks that $`\mathrm{top}(t^{*}y')=h(\zeta)`$, where V computes from the transcript some $`t^{*}`$ and $\psi$ as in Lemma A2.
4. V draws $\gamma$, and P sends $z$.
5. V draws $q$ positions, and checks that $z$ agrees at a point of the oracle in each.

Suppose that an efficient *reader* is defined on every fraction of norm at most $s_0$. Suppose also that, for each such fraction on which the reader gives no witness, $\Pi$ has bad sets outside which passing its checks implies $\Psi\ne 0$. Then the protocol is RBR knowledge sound. Its errors are $\varepsilon_1$, those of $\Pi$, $\deg\Psi/|Z|$, $\varepsilon_2$, and that of the queries, where $\deg\Psi$ stands for the bound that the lengths of the messages impose. The queries' error is $\big(\frac{a-1}{n_0}\big)^q$ for independent draws from $n_0$ positions. It is $\big(\frac{a-1}{q}\big)^q/\prod_sn_s$ for one draw from each of $q$ disjoint sets of positions, or *strata*, of sizes $n_s$.

We argue as for Corollary 3 on the same page (the special case $`t^{*}=1`$), substituting Theorem A1 and Lemma A2 for that page's Theorem 1 and Lemma 2(b).

### A.3 Rounds

The protocols $\Pi$ are made of four kinds of round. Each turns a claim that some sum equals $v$ into a claim about a simpler sum. Fix a table. We write $\mathrm{err}$ for $v$ plus the sum's true value on that table, so a false claim has $\mathrm{err}\ne 0$. Likewise $\delta$ is a value that P sends plus its true value. Terms of the sum that a round does not touch carry over with coefficient 1.

Put $y^{(t)}=y^{2^t}$, which is $`\mathbb{F}_2`$-linear and invertible, and $\mathrm{eq}(r,c)=\prod_b(1+r_b+c_b)$. A round *marked* $(\Delta)$, for a number $\Delta$, has a bad set of density at most $\Delta/|K|$. It is ground by $4+\lceil\log_2\Delta\rceil$ bits, so it errs with probability at most $2^{-132}$.

- $`\mathsf{E}_e(\tau)`$ is a sumcheck round. It removes one bit of $c$ from $\sum_c\mathrm{eq}(\tau,c)P(c)$, where $P$ has degree $e$ in that bit. As in the zerocheck of [Gruen](https://eprint.iacr.org/2024/108), that bit's factor of $\mathrm{eq}$ stays out of the round's polynomial. P sends its nonconstant coefficients $h_1,\ldots,h_e$ → $r$. Add $\sum_j(r^j+\tau)h_j$ to $v$, where $\tau$ now means that bit's coordinate. It is marked $(e)$.
- $\mathsf{H}$ halves an inner product $\langle A,B\rangle$, as in the argument of [Bootle et al.](https://eprint.iacr.org/2016/263) P sends $`c_0=\langle A_{lo},B_{hi}\rangle`$ and $`c_2=\langle A_{hi},B_{lo}\rangle`$ → $x$, and V rejects if $x=0$. Add $c_0/x+xc_2$ to $v$, and put $`A:=A_{lo}+xA_{hi}`$ and $`B:=B_{lo}+B_{hi}/x`$. It is marked $(2)$.
- $\mathsf{T}$, the *tail*, makes a short inner product linear. P sends $`A^{*}`$, honestly equal to $A$ → a vector $\rho$. Add $`\langle\rho,A^{*}\rangle`$ to $v$. The sum is now $`\langle A^{*},B\rangle+\langle\rho,A\rangle`$. It is marked $(1)$.
- $`\mathsf{S}_h`$ halves a sum $`\sum_{t<2h}Q_t`$. P sends $`\epsilon=\big(\sum_{t\ge h}Q_t\big)^{(-h)}`$ → $b$. Add $\epsilon^{(h)}+b\epsilon$ to $v$, and put $`Q_t:=Q_t+bQ_{t+h}^{(-h)}`$ for $`t<h`$. It is marked $(1)$.

The last of these passes from bits to the field elements in which they are packed, the job that ring switching does for [Diamond and Posen](https://eprint.iacr.org/2024/504). A weighted sum of the bits can be written as $\sum_tQ_t$, where $Q_t$ is the $2^t$-th power of a linear form in the field elements. Each round $`\mathsf{S}_h`$ keeps this shape, so after $`\mathsf{S}_1`$ a single linear form is left.

**Lemma A4 (false claims stay false).** In each of these rounds, if $\mathrm{err}\ne 0$ beforehand, then the new value $\mathrm{err}'$ is nonzero outside a set of challenges of the marked density.

*Proof.* For $`\mathsf{E}_e`$, the polynomial $\mathrm{err}'(X)=\mathrm{err}+\sum_j(X^j+\tau)\delta_j$ has degree at most $e$. It is nonzero because $`(1+\tau)\,\mathrm{err}'(0)+\tau\,\mathrm{err}'(1)=\mathrm{err}`$. For $\mathsf{H}$, $`x\,\mathrm{err}'=\delta_0+x\,\mathrm{err}+x^2\delta_2`$ has a nonzero middle coefficient. For $\mathsf{T}$, $\mathrm{err}'=\mathrm{err}+\langle\delta,\rho+B\rangle$, and for $`\mathsf{S}_h`$, $\mathrm{err}'=\mathrm{err}+\delta^{(h)}+b\delta$. Each of these two equals $\mathrm{err}$ if $\delta=0$, and is otherwise a nonconstant affine function of the challenge. ∎

### A.4 Heuristic steps

One hash function may serve as a layer's oracle and also be computed in circuits, so we cannot idealize all of it. Instead each layer tags its calls, and we idealize only the sparse set of inputs that carry its tags, called a *slice*. The primitive on all other inputs, with all other code, is the *background*, which stays real. Each call in a slice has a *class*, read from its tag, and the classes are ranked. An input may name digests only of lower classes, and each class only once. This lets an extractor walk from a challenge back through the transcript to the table.

A *format* is a proof system with fixed circuit files, which proves a list of statements and hashes under one slice. Its circuit runs a *lower check* on some *children*, which are the proofs of the layer below or, at the bottom, witnesses. We ask two things of a format.

- **(R)** It is RBR knowledge sound, with every error at most $2^{-132}$, and its extractor outputs a table that satisfies the constraints.
- **(C)** Such a table decodes to children that pass the lower check. V reads nothing public except the list and the circuit files. The constraints, the lower check and the decoder call no point of the slice.

We compare a format with an ideal *box*, that of [the short tower](../recursion/short-proof-tower.md). The box accepts a list only when it is handed children that pass the lower check. It hides nothing, since it shows all its arguments to the attacker, and it may abort when asked to make a proof.

**Theorem A5 (one step).** Let the slice be a random function, and let it have density $\nu$ among the primitive's inputs. Let the format have (R) and (C), and follow the rules for layouts and formats in Sections 3 and 4 of [the short tower](../recursion/short-proof-tower.md). Let a classical ledger reach the slice and the proofs only by making and checking proofs. Then, for every background and every attacker, there is a straight-line simulator that plays against the ledger with the box in place of the format. If all parties together make $C$ classical calls to the slice or to the primitive's inverse, the probability of each event on public values differs between the two games by at most

```math
C\,2^{-132}+C^2\,2^{-257}+C\nu.
```

With $\nu$ negligible, this reaches 1 at $C=2^{128.4}$. For a quantum attacker, with up to $2^{80}$ classical calls and $2^{40}$ accepted lists, the corresponding bound reaches 1 at $2^{64.9}$ queries.

This is Theorem 1 of that page. Section 3 there checks the rules for one layout of calls to the oracle $\mathrm{G}$, which is BLAKE2b-512 on a single 128-byte block. Our last layers use $\mathrm{G}$ too, but their layouts can differ, and our other layers use SHAKE128 or BLAKE3. The quantum clause is therefore not proved for the layouts of this page.

The classical clause has versions that reach further. Wherever we apply Theorem A5 to another layout, or to a union of slices, we mean that clause in the form of Theorem 4 of [the page on terminals](recursive-backend-block-proof.md), under its hypotheses. For the flat wallet proof the form is Theorem 14(a) of [the flat wallet proof's page](flat-wallet-proof.md), which takes a finite menu of formats fixed independently of the random function, with one *shape*, or choice of parameters, to a slice. If the checker of Lemma 6 there passes, every round has error at most $2^{-132}$ and each tag serves only one shape, Proposition 15 there brings the flat proof, salts included, under that theorem. Theorem 1 of [the page on graded towers](../recursion/graded-proof-towers.md) is a variant of it. Theorems 4 and 14 allow challenges that are squeezed from a 256-bit state, which multiplies the first term by $1+2^{-18}$ and adds $2^{-128}$.

Some layouts put a larger constant on the collision term, so that the bound reaches 1 at $2^{128.1}$. This is so for trees that pair their nodes in sorted order (Lemma 11′ of the page on terminals). Section 3.5 there conjectures that the same constant serves for the BLAKE3 proofs below a terminal.

A *heuristic step* is one use of the heuristic that a real hash, on its slice, is as good as the random function. It says that whoever can exhibit an attack with the real hash can exhibit some attack with the ideal one, and so it claims no extraction from the first attacker. Only the outermost step comes with a recipe for the second attack, which is to reroute the calls of a black-box attacker (Section 5 of [the short tower](../recursion/short-proof-tower.md)).

The heuristic fails for some circuits, as Proposition 1 there shows, so we grant it only case by case, for fixed circuit files. For the tower design's fixed levels, our grounds are that the circuits interpret no program supplied by the prover, and that neither a circuit nor its interactive verifier evaluates the hash on its own layer's slice. For the history proof, whose circuit computes its own hash, the second property rests on [a symbolic check of its constraints](../../code/sets/pruned-epoch-nonspend/child/slice_check.out). The block circuit of Section 3 can verify a proof for any circuit of the right shape. So there we rely on the second property, and on precautions such as those in Section 6 of [the commit-first proof's page](commit-first-block-proof.md).

Steps are of three kinds, by how close the hash comes to the circuit that it protects.

- A step is *foreign* if no circuit at or below its level computes its primitive.
- It is *code-below* if only circuits of lower levels do.
- It is *own-code* if the circuit at its own level does, on inputs kept off the slice by constant tags. This kind assumes the most.

In Section 3, the step of the commit-first proof is own-code, as are two of the four steps of the three-layer terminal.

## Appendix B. The flat wallet proof, and a simulator for its compiled form

A wallet proof shows that a circuit of BLAKE3 calls has a witness, and it must reveal nothing else. The flat wallet proof does this with one low-rate table and the test of Appendix A.1. On a *test circuit* of 1,532 hash calls, [our prototype](../../code/short-proofs/flat-wallet-proof) sends 28 kB, against 61 kB for the base wallet proof. [Its own page](flat-wallet-proof.md) specifies it and proves it sound. Here we recall its plan, and prove that the compiled proof can be simulated when its hash is ideal.

The less P commits to, the shorter a column is. BLAKE3's XORs and its rotations by 16, 12 and 8 keep a bit's position modulo 4, and only a carry and the rotation by 7 change it. So P commits to what enters one of the four classes of positions, four layers of gates recompute the rest, and V checks that the circle closes (Lemma 5 there). The extractor finds a fraction, so the witness is stored as residues modulo a fixed polynomial $M$, whose factors have too high a degree to divide a denominator. Multiples of $M$ are then free to mask the opened columns, and further rows mask the other messages. Rounds of the kinds in Appendix A.3 lead to the fold, and Corollary A3 gives soundness for the constraints that V reads (Theorem 7 there). This gives a witness for the circuit file if a checker passes on that file and on the layout of those constraints (Lemma 6 there). On a set called Good, defined by a condition on the challenges alone, V's view of the oracle proof is uniform subject to V's equations (Theorem 8 there). P tests each challenge before sending the message that it guards, and aborts outside Good. Options that trim the proof, and three trees that commit to the two long messages, are in Sections 4.2 and 4.3 there.

### B.1 Programming the opened leaves

A compiled proof also shows digests of the columns that stay unopened. There are three ways to argue that these leak nothing. Salted leaves, under a key that no call of the tree reads, give witness indistinguishability for any hash, given true randomness, or a fresh seed whose expansion is a pseudorandom function. A sketch programs one challenge, and its simulated proof fails the constraints of a batch proof (Corollary 16 there). The third way programs the opened leaves. It needs no salts and allows seeded randomness. But it is vacuous once a batch proof absorbs the wallet proof, because the batch's circuit computes the real Keccak-f and not the programmed one.

We use the notation of Section 4.1 there, for the form with one tree. The table has $w$ rows: four uniform rows $P_a$, the data rows, the rows of pads and the row $R$. It has $n$ columns in $q$ strata. A leaf is the digest of a column, or for $\nu>0$ the digest of a call that holds a fresh salt of $`\nu\in\{4,5\}`$ elements of $K$ and the column's digest under the key. A *record* is the list of all messages that V checks.

**The model.** Keccak-f is a uniform permutation $\mathsf{f}$ of 1,600-bit strings, which can be called forward and backward. A digest is 256 bits of an answer. The attacker asks for $N_p$ attempts, one at a time and with no other call during an attempt, on statements with true witnesses for a relation that does not call $\mathsf{f}$. An attempt shows its record, or only that it aborted. It makes at most $2^{63}$ calls, all forward, where a repeated call counts once.

The *column calls* are the blocks of a column's chain, each after the first holding the digest of the one before, and for $\nu>0$ the call that holds the salt. The last of them gives the leaf. The masks, key and salts are either uniform or seeded. A seed $\mathsf{sd}$ is 32 fresh bytes, used nowhere else, or the last digest of a chain of calls in which one holds such bytes and each holds the digest before it. Seeded values are read from calls that hold $\mathsf{sd}$, leaving at least 320 bits of each answer unread.

The column calls, the seed's chain from the fresh bytes on, and the calls on $\mathsf{sd}$ are *private*. P's other calls are *ordinary*. A tag holds a call's kind, block number and position, so that it belongs to at most one private call of an attempt, and ordinary calls bear other tags. An implementation must meet these rules on tags and unread bits for the lemma to cover it.

We use two properties of the oracle proof, with uniform masks.

- **(V1)** On Good, V's view has a distribution that is independent of the witness and can be sampled message by message. The messages after the positions are functions of earlier messages, columns and challenges. Say that the positions *pass* if Good's tests hold for all challenges up to and including them. Those challenges then extend to a vector in Good.
- **(V2)** Take the challenges before the positions from a vector in Good. Take any positions, one per stratum, and another point $x$. Given all the messages and the opened columns, the first block of column $x$ takes each value with probability at most $2^{-256}$.

By (V2), the attacker cannot guess the call that starts an unopened column, so that column's leaf looks uniform. A simulator can therefore draw every leaf at random, wait to learn the positions, and only then invent $q$ columns.

**Lemma (programmed leaves).** Let the simulator Sim draw the key and $n$ uniform leaves, make the calls for the trees and the rounds on $\mathsf{f}$, sample the messages by (V1), and abort as P does. Once the positions pass, it samples the $q$ opened columns and their salts, and makes all the calls of each column but the last. It *programs* that last call, composing $\mathsf{f}$ with the swap that makes its answer the leaf together with 1,344 uniform bits.

Let $N_h$ bound the calls of all attempts, whether run by P or by Sim, and let $Q_A$ bound all other calls. Under (V1) and (V2), the attacker's views with P and with Sim differ by at most $(2Q_AN_p+N_h^2)2^{-256}$. Both properties hold in two cases.

- *The flat wallet proof* with one tree, if $w\ge 13$ and first blocks hold the first 12 rows.
- *The base wallet proof*, by Theorem B5(a) of [the one-proof design](../systems/one-proof-design.md). We take the protocol in the form and notation of that theorem, with $q=26$. Its steps 1–3 and its weights $\alpha,\lambda$ must read no coefficient below 27, as in Section 3 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md). The combination $G$ has weights in $K$ that are constant along a row. The vector $\mathsf{msk}$ is uniform of degree below $k$, in rows of its own that steps 1–3 do not read. Its row $U_0$ must have degree below $k+\delta$, and only nonce caps may be tested after the positions. First blocks must hold 16 data symbols, or the 640 bits $s$ of a coset column.

*Proof.* Let $\mathcal{P}$ be the set of prefixes of challenges that extend to a vector in Good, counting a missed nonce as a failed challenge. We may let P and Sim stop once a prefix leaves $\mathcal{P}$. The attempt aborts either way, nothing is programmed afterward, and calls do not change $\mathsf{f}$. The *trace* of an attempt is its key, its leaves, its messages until it stops or ends, and, if the positions pass, the opened columns and salts.

*A middle game.* Run P, but answer its private calls with fresh uniform strings, kept apart from $\mathsf{f}$. When the positions pass, call and program the opened columns as Sim does, using the private answers of the last calls. Sample $\mathsf{f}$ lazily, and let the call on an opened block take its private answer if that input and answer are both unused. Otherwise the chain goes on from the answer of $\mathsf{f}$, as with Sim. Such an answer has been unread until then, so this is ordinary lazy sampling. Programming an unused input to an unused answer also leaves the rest of $\mathsf{f}$ uniform. Say that a private call is *entered* once it has been answered or programmed in this way.

Let *Bad* be the event that a private input or answer equals that of an earlier call, or that a later call on $\mathsf{f}$, other than its own entry, has the input or answer of a private call not yet entered. Until Bad, every call of an opened column is entered, and the middle game is the real game, sampled lazily.

In the middle game the masks, key, salts and leaves are independent and uniform. The challenges are functions of earlier messages and of randomness that is independent of the masks. So by (V1) and Lemma 2 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md), traces are distributed as Sim's. The calls that Sim omits are never read, so the attacker has the same view as with Sim. It remains to bound the probability of Bad.

*Private inputs are hard to guess.* In the middle game, each private input holds the fresh bytes, a salt, a private digest other than a leaf, or a first block. So it takes each value with probability at most $2^{-256}$, given everything before its attempt. For a first block, average (V2) over any challenges in Good and any positions other than $x$.

An input of an unopened column, of the seed's chain or of a call on $\mathsf{sd}$ keeps this bound even given the attacker's whole view. That view reads no such digest, salt or fresh byte, and it reads the masks only through the trace. Given the trace and all other randomness, the masks are uniform among those that produce the trace on its challenges, held fixed. So (V2) applies. If the trace ends before the positions pass, drop the challenge that left $\mathcal{P}$, which no message follows, extend the others inside Good, take positions other than $x$, and average.

*The count.* We may assume that $Q_A+N_h\le 2^{1599}$, since otherwise the bound exceeds 1. Count only the first occurrence of Bad, and let $`c^{*}\le 2^{63}`$ bound the calls of an attempt. Fix an attempt and one of the $Q_A$ other calls. If that call comes first, its input bears one tag and can meet only one private input, with probability $2^{-256}$. Its output meets a private answer with probability $`c^{*}2^{-1600}`$. A later forward call costs $`2^{-256}+c^{*}2^{-1599}`$. A later backward call must guess 320 unread bits of an answer or land on a private input, which costs $`c^{*}(2^{-320}+2^{-1599})`$. Each case is at most $2\cdot 2^{-256}$.

Apart from its entry, a private call can share its input with another of the $N_h$ calls only if both are private, in different attempts. So a pair of those calls costs at most $2^{-256}+2^{-1599}$, and there are fewer than $N_h^2/2$ pairs.

*The flat wallet proof.* (V1) is Theorem 8 of its page: draw the free elements uniformly, $h$ subject to $\lambda_0(h)=v$, and then the columns subject to the $q$ tests.

For (V2), put $Z=\prod_s(X+x_s)$, and add $c_iZM(Y)$ to each data or pad row $i$, with $c_i\in F$. Since $\deg Z=q$, this moves only the tails. So steps 1–3 and the opened entries stay, and $h$ moves by a multiple of $M$, on which $\lambda_0$ vanishes. Part (5) of the proof of Theorem 8 shifts $R$ to restore $h$, $y'$ and the opened entries of $R$, keeping $\partial=0$. Part (6) shifts $P$ to restore $y$, keeping its opened entries. Now $z$ has moved by a multiple of $Z$ of degree below $k-1$, which part (6) cancels. None of this uses a test on the positions.

The whole shift depends only on the $c_i$, the challenges and V's view, so it permutes the masks that give this view. It moves row $i$ at $x$ by $c_iZ(x)M(Y(x))$, and $Z(x)M(Y(x))\ne 0$. Rows 4 to 11 are data or pad rows, as $w\ge 13$, so their 256 bits at $x$ are uniform.

*The base wallet proof.* (V1) is Theorem B5(a) of the one-proof design: draw the free elements uniformly and $y$ subject to its claim, and solve for the opened entries of $\mathsf{msk}$ and $U_0$ from $y$ and $g$.

For (V2), add $c_iZ$ to the data rows, where $Z=\prod_s(X+x_s)$ has degree 26. Steps 1–3 stay. A constant multiple of $Z$ in $\mathsf{msk}$ restores $y$, since $\beta\ne 0$ on Good. Adding all these shifts to $U_0$, each times its $z_i$, restores $g$. The cross terms and the opened columns stay, so the data symbols at $x$ are uniform, and 16 of them have 256 bits. The $s$ of an unopened coset column is never read. ∎

The options of Sections 4.2 and 4.3 there change the positions, rows and trees, and we have proved (V2) only for the form with one tree and strata.

## Appendix C. The wrapping layer, Compress and Wrap

The verifier of a wallet proof only makes Keccak calls and does arithmetic in $K$. The *wrapping layer* proves computations of this shape, so anyone who holds wallet proofs can replace them by a proof that they pass. Its *front end* reduces the computation to one linear claim on a table of bits, and a *back end* proves that claim. Compress and Wrap are two choices of back end.

### Programs

A *program* makes $N$ Keccak-f calls, each from a state In to a state Out of 25 lanes of 64 bits. Its other values lie in $K$. They are the public input $x$, free *hints*, $`\mathbb{F}_2`$-linear *views* of lanes, and sums and products of these, with products nested at most five deep. Its *constraints* are values that must vanish.

A wallet proof's verifier is such a program. We need every solution of that program to decode to an accepted record, for which Theorem B7 of [the one-proof design](../systems/one-proof-design.md) gives a sketch.

A loader prepares the program, and its output is hashed into the format digest. It turns the bits of In that constraints force into constants. It copies each lane of Out that feeds a product, adds a constraint that ties the copy to its lane, and stores the hints and copies in extra lanes $\mathsf{z}$. We put $l=\lceil\log_2N\rceil$. Let $\varpi$ generate $K$, and let $X_i$ be the Cantor-basis polynomial of degree $i$, as used in additive FFTs.

Committing to all 24 rounds of a call would make the columns long. Committing to In alone would leave 24 layers of sumcheck to send. We go between the two, and use the fact that a round can also be run backward. Call $c$ commits to the nonconstant bits of

```math
\mathrm{row}(c)=(\mathsf{z},\ w_1,\ w_2,\ \mathrm{In}),
```

where $w_1$ and $w_2$ are the states after rounds 9 and 18. Write $\mathrm{Fw}$ for six rounds forward and $\mathrm{Bk}$ for three rounds back. The relation $\mathsf{R}(x)$ asks that the segments meet at two *junctions*, $\mathrm{Fw}(\mathrm{In})=\mathrm{Bk}(w_1)$ and $\mathrm{Fw}(w_1)=\mathrm{Bk}(w_2)$, and that the constraints hold with $\mathrm{Out}=\mathrm{Fw}(w_2)$. A round forward is one layer of quadratic gates, and a round back is two. So all five segments run side by side in six layers.

**Lemma C1 (six layers).** (a) A table is in $\mathsf{R}(x)$ if and only if its inputs and hints solve the program, its states are the true ones, and its copies equal their lanes.

(b) On five bits $b$, the inverse of Keccak's nonlinear step has the form $`\chi^{-1}(b)_i=sr_i+o_i`$, where $s$, $r_i$ and $o_i$ are linear in the $b_i$ and in six products $b_ib_j$. For any weights $U$ on the gates $`\mathcal{G}_d`$ of layer $d$ of a call,

```math
\langle U,\mathcal{G}_d\rangle=\langle A,B\rangle+\mathrm{lin},
```

where $A$ and $B$ are linear in the wires below and $\mathrm{lin}$ is affine in them. Their length $n_d$ is 3,520 for even $d$ and 4,800 for odd $d$.

*Proof.* (a) Rounds are bijections, and the loader substitutes only forced values. (b) The form of $\chi^{-1}$ is a truth table. Group the products by their left factor. Each of a state's 320 sets of five bits needs three left factors for $\chi$, three for the first layer of $\chi^{-1}$, and one for the second. Three forward and two backward segments then make $320\cdot 15$ or $320\cdot 11$. ∎

### The front end

The front end walks down the six layers, and proves the program's own products on the way. A product of depth $e$ is handled in layer $e+1$, which we call its *stage*. The products of a stage are also grouped by left factor. Each left factor $`u_{cj}`$ is placed at some call $c$, against a weighted sum $`b_{cj}`$ of its right factors.

V keeps a claimed value $v$, a point $\tau\in K^l$, weights $U$ on the current layer's gates, and weights $\omega$ on the program's values. The terms in $\omega$ make up the *rider*, which is carried along until their turn comes. To *pull* a sum is to pass its weight to its operands.

0. → $\tau$, $c'$, and two tensor products $\nu(\cdot)$ and $\lambda(\cdot)$ of pairs $(1,\text{challenge})$, in one round marked $(32)$. Like the samples, these are expanded from a full 256-bit state. Constraint $i$ gets the weight $\nu(i)$. Pulling the sums that feed no product puts weights $O_c$ on the output of call $c$. The top layer of that call then has weights $T_c$, which are $O_c/\mathrm{eq}(\tau,c)$ on Out and $c'\lambda(j)\varpi^i$ on junction bit $128j+i$.
1. For $d=6,\ldots,1$, do this step and the next. Pull the sums of depth $d-1$ and move constants into $v$. The claim is $v=\sum_c\mathrm{eq}(\tau,c)P(c)+\text{rider}$, where $`P(c)=\langle U,\mathcal{G}_d\rangle+\sum_ju_{cj}b_{cj}/\mathrm{eq}(\tau,c)`$. At $d=6$, $T_c$ stands in for $U$. At $d=1$ the weights on the views join $P$, also divided by $\mathrm{eq}(\tau,c)$. To allow these divisions, V rejects if a coordinate of $\tau$ is 0 or 1.
2. Run $l$ rounds $`\mathsf{E}_2`$, or $`\mathsf{E}_3`$ at $d=6$ → $r$. For each $j$, the arrays $`u_{cj}`$ and $`b_{cj}/\mathrm{eq}(\tau,c)`$ are each extended multilinearly in $c$, so their product has degree 2. After the fold, $u_j$ has the weights $\mathrm{eq}(r,c)$, and $b_j$ and the views have $\mathrm{eq}(r,c)/\mathrm{eq}(\tau,c)$. Run $\mathsf{H}$ on the inner product of $(A,u)$ and $(B,b)$ until at most five entries are left, and then $\mathsf{T}$. The claim is now linear in the layer below. Substitute the linear forms to get the new $U$ and $\omega$, and put $\tau:=r$.
3. The *end claim* is $v=\sum_c\mathrm{eq}(r,c)\langle U,\mathrm{row}(c)\rangle$.

If no stage places more than 320 left factors at one call, P sends $13l+147$ elements of $K$. For up to 1,024 calls, that is at most 4.5 kB.

**Theorem C2 (the front end).** Let the program have at most $2^{32}$ constraints, and let $l+7\le 32$. Fix any table $`W^{*}\notin\mathsf{R}(x)`$ before step 0. Outside bad sets of the marked densities, V rejects or the end claim is false for $`W^{*}`$.

*Proof.* $`W^{*}`$ and $x$ define all values, and the gates' wires are bits. Pulling is an identity, so after step 0

```math
\mathrm{err}=\sum_i\nu(i)\,(\text{constraint }i)+c'\sum_{c,j}\mathrm{eq}(\tau,c)\lambda(j)E_{cj},
```

where $`E_{cj}`$ packs 128 junction errors under the $\varpi^i$. The $\nu(i)$ are distinct monomials without $c'$, and the products $\mathrm{eq}(\tau,c)\lambda(j)$ are linearly independent. So this is a nonzero polynomial in the challenges, of degree at most 32.

We use Lemma C1(b) call by call. Its coefficients are independent of $c$ below the top layer, and linear in $T_c$ at the top. So $P$ extends to a polynomial of degree 2 in each bit of $c$, or 3 at the top, and Lemma A4 keeps the claim false. The operands of stage $d$ have depth at most $d-2$, so the views' weights are final before layer 1, whose wires are affine in $\mathrm{row}(c)$. ∎

To verify several proofs, we concatenate their programs. A format fixes how many.

### Two back ends

**Wrap** hashes with SHAKE128 on a slice of its own, and ends in the test of Appendix A.1. Let $e_u$ and $`e_u^{*}`$ be trace-dual bases of $F$. A symbol $`\mathsf{x}=\sum_ue_u\,\mathrm{bit}_u\in F`$ is now one half-lane $j$ of one call $c$, and it is stored directly as a coefficient. With $`Y=\sigma=X_{16}`$ and $k=16k_1$, it is the coefficient of $`X_{lo}X_{hi}(Y)`$ in some row $i$, where $lo=c\bmod 16$ and $`hi<k_1`$. Four rows share an exponent, with the constants $1,\varpi,\varpi^2,\varpi^3$.

1. The transcript hash starts from the format digest and takes in $x$ and the roots, and P grinds → the samples. P sends $y$. After a lag of seven empty calls, P and V run the front end.
2. The end claim is $`\sum_{t<32}Q_t`$, where $`Q_t=\sum\mathrm{eq}(r,c)\big(\sum_uU_{ju}e_u^{*(t)}\big)\mathsf{x}^{(t)}`$. Run $`\mathsf{S}_{16},\ldots,\mathsf{S}_1`$. Sumcheck rounds of degree 2, on the bits of $i$ and then of $lo$, leave $\mathrm{eq}$-weights $\psi_i$ and $`\tau'_{lo}`$.
3. P sends $`h=\sum\psi_i\tau'_{lo}\,\mathsf{x}\,X_{hi}`$, and V checks $v$ against it → $\zeta$, marked $(2k_1+6)$. The trace $\zeta+\zeta^{(64)}$ lies in $\mathrm{GF}(2^{64})$, and one of its coordinates there is fixed to 1. This leaves $2^{127}$ values, all of degree 4 over $F$.
4. P sends $y'$ in the basis $`X_{lo}`$, and V checks that $\langle\tau',y'\rangle=h(\zeta)$. P grinds → $\gamma$. P sends $z$ and grinds → $q$ positions of $H$ bits, each of which must be below $n$.

The verifier of Wrap is again a program, so it can be proved in turn.

An honest P can abort. [Our prototype](../../code/short-proofs/short-hash-proofs/wrap/sponge.h) sends no nonce for a round ground by $\mathsf{g}\le 8$ bits. V repeats the search, which stops after $32\cdot 2^{\mathsf{g}}$ tries. Wrap has 130 to 149 such rounds at our shapes, and [we compute](../../code/short-proofs/short-hash-proofs/wrap/aborts.out) that one of them fails with probability about $2^{-40}$. The 32-bit nonce before the positions, ground by $\mathsf{g}$ bits, runs out with probability about $\exp\big(-2^{32-\mathsf{g}}(n/2^H)^q\big)$. This is at most $2^{-83}$ at the shapes in the tables of Appendix F.2, and at most $2^{-34}$ at the three that Lean certifies. P has no randomness, so it aborts again on the same records in the same order.

**Theorem C3 (Wrap).** Let the program be as in Theorem C2, and take $D'=4$ and $s_0\le 3$ in Theorem A1. Then Wrap is RBR knowledge sound for $\mathsf{R}(x)$. Before grinding, its errors are $\varepsilon_1$, those of the marked rounds, $(k_1+s_0)/2^{127}$ for $\zeta$, $\varepsilon_2$, and $((a-1)/2^H)^q$.

*Proof.* The answers $y$ fix $`\pi^{*}=(p,g)`$ before the front end starts. Put $`h^{*}=\sum\psi_i\tau'_{lo}\Gamma_{i,lo}/\bar{p}`$. If $p=1$ and $`\deg g<k`$, the coefficients are a table of bits $`W^{*}`$. Unless it is in $\mathsf{R}(x)$, its end claim is false. Since $`\mathrm{bit}_u=\sum_t(e_u^{*}\mathsf{x})^{(t)}`$, Lemma A4 keeps the claim false, and V's check forces $`h\ne h^{*}`$.

Otherwise some $`\Gamma_{i,lo}/\bar{p}`$ is not a polynomial of degree below $k_1$. Its class modulo such polynomials is nonzero, and a nonzero class survives each fold of $i$ and $lo$ for all but one challenge, which is then that round's bad set. So again $`h\ne h^{*}`$. In both cases $\Psi\ne 0$, with degree below $k_1+s_0$, and Corollary A3 applies with $`t^{*}=\sum\tau'_{lo}X_{lo}^{*}`$. ∎

**Compress** is a final proof. It hashes with $\mathrm{G}$, and takes a single sample in a very large field, as [the deep pin](deep-pin.md) does, with $\eta=2$ test rows. It is the layer of Section 3.3 of [the page on terminals](recursive-backend-block-proof.md), with the front end above. A uniform $`\mathbb{F}_2`$-linear map moves the end claim from $K$ to the table's field $\mathrm{GF}(2^{\kappa'})$, with $115\le\kappa'\le 120$. There every fraction of small norm is a table of bits, fixed by the answer to the sample. So Theorem 3(a) of that page, with Theorem C2, makes Compress RBR knowledge sound for $\mathsf{R}(x)$.

A little of the computation can be moved out of the table, by sending it. Compress does this with a state of the wallet proof's transcript hash, the one from which seeds are squeezed.

**Lemma C4 (exports and tags).** (a) Let P *export* some lanes, sending them to be hashed with $x$ before the roots, and let V make the calls whose inputs it then knows. The relation proved is $\mathsf{R}(x)$ with those lanes fixed to the exported values.

(b) Suppose that the tag lanes of every call are constants that name a lower slice, which the loader can test. Then no table puts a call's input in the layer's own slice.

*Proof.* (a) is a substitution, and V's calls belong to the background. (b) Constants are not part of the table. ∎

Part (b) keeps the circuit off the layer's oracle. With a real hash we must also think of the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), in which uncommitted gates compute the proof's own first challenge. The lag is there to make that computation deeper than the circuit. Without exports, no uncommitted wire spans a whole call, and six levels of AND gates face a lag of seven calls. This margin is a heuristic, and we claim it only without exports. (The flat wallet proof has four layers and a lag of four, and so no margin.)

With exports, V itself computes part of the statement from values that P chose. [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to statements generated by a program, and shows how hashing the generated statement guards against that extension. So a layer with exports also hashes the outputs of V's calls before its first challenge.

**Theorem C5 (heuristic steps).** Assume that the classical bound of Theorem A5 holds for each layer's hash layout, and that the layers other than Wrap and Compress have (R) and (C). Let the parameters of Wrap and Compress bring every error to $2^{-132}$ after grinding, and let the formats on Wrap's slice form a finite menu, fixed independently of the slice, of one shape, so that their programs fill a table of one size. Let each program be as in Theorem C2 and pass the test of Lemma C4(b), and let its solutions decode to accepted records. Then Compress over a wallet proof takes two heuristic steps in all. Wrap adds one own-code step, for a total of four under a batch proof and a top proof. A wallet proof that verifies a history proof adds one more.

*Proof.* (R) is Theorem C3, or Theorem 3(a) of the page on terminals. (C) follows from Lemmas C1 and C4 and the decoding of records. Wrap's slice has the wallet proof's layout and, by hypothesis, a fixed menu of one shape, as Theorem 14(a) of the flat wallet proof's page requires. V computes all the weights itself, so no claim is left to another layer. ∎

**Proposition C6 (what a wrap reveals).** An honest, unmasked Wrap or Compress is a public function of $x$ and the records inside it, once the order of trying nonces is fixed. So to someone who has seen those records, it reveals nothing more than its format, which records were grouped, their order, and when it was released.

It does not hide the records. It identifies which proof of a statement was wrapped, links the proofs wrapped together, and shows the exported states. Its length can depend on nonces, and its delay shows the prover's speed. The proposition does not cover a wallet whose later actions depend on whether a proof was accepted.

### Variants

**The unit option.** Compress can treat $m$ calls as one *unit*, with $2^l$ units in all, and pack 128 left factors into one element of $K$. Each layer then starts with seven rounds $\mathsf{S}$, which replace the weights $T_i=\mathrm{eq}(\tau,i)U$ of unit $i$ by $\phi(T_i)$, for one $`\mathbb{F}_2`$-linear map $\phi$. Rounds $`\mathsf{E}_3`$ follow, on the weights $\phi(T_i)/\mathrm{eq}(\tau,i)$. Their fold is again one linear map applied to $U$, so V works on a single unit. Each lane of Out is read by one constraint, which is weighted as a junction is. A lane that has a copy is read by the constraint that ties the two, and every other constraint on it, an export's included, moves to the copy. The weights on views stay in the rider, and join the end claim as one more linear form in the rows, which the back end proves like the first.

Theorem C2 holds for this front end, with $l+\lceil\log_2(38m)\rceil+1$ in place of $l+7$. A call now has $3\cdot 1{,}600$ bits that are weighted as junctions, in 38 packs of 128, and this gives the degree in step 0. In each layer, the rounds $\mathsf{S}$ are those of Lemma 2 of [the tower of Keccak layers](../recursion/keccak-layer-tower.md). They keep a false claim false, and leave an inner product of the packed left factors with right factors that are sums of bits under the weights $\phi(T_i)$. Extend these weights multilinearly in $i$. The summand then has degree 3 in each bit of $i$, and Lemma A4 applies as before. At the point $r$, the weights are $`\sum_i\mathrm{eq}(r,i)\,\phi(\mathrm{eq}(\tau,i)U)/\mathrm{eq}(\tau,i)`$, an $`\mathbb{F}_2`$-linear function of each entry of $U$.

**Double Compress and double Wrap.** These put an *inner wrap* below the layer that is sent. The inner wrap never travels, so we let it be longer and give it fewer rounds, which makes its verifier cheaper to prove.

- It has a slice of its own. In [our prototype](../../code/short-proofs/short-hash-proofs/wrap) its tags overlap those of a terminal's program layer, so a chain that has both must change one set.
- Its trees have arity 4, so that a path takes half as many calls. A node's tag holds its height and index, so the four children lie in four classes.
- One challenge serves two folds of degree 2, as $(x,x^4)$. P sends eight elements, and the round is marked $(10)$. The rounds $`\mathsf{E}_3`$ stay single.
- The tail uses $\rho_i=x^{(i)}$ for up to eight entries, and is marked $(128)$.
- In place of the rounds $\mathsf{S}$, the index $j$ is folded to weights $`\omega'_j`$. P sends the 32 sums $`S_u=\sum\mathrm{eq}(r,c)\,\omega'_j\,\mathrm{bit}_u`$, and V checks $v$ against them → $b$, marked $(31)$. The new claim, linear in the symbols, has the value $\sum_tb^t\sum_ue_uS_u^{(t)}$.

To fit the depth limit, we regroup the products in this verifier and cut them with hints, each defined by a constraint. Substituting the hints back gives the old constraints, so the solutions correspond. The outer layer exports three 256-bit states of the transcript hash, a nonce and the positions. Double Compress also allows products in stage 1, whose weights join the end claim as a linear form.

**Theorem C7 (double forms).** Theorem C3 holds for the inner wrap, with these marks. Under the hypotheses of Theorem C5, taken also for the inner wrap and its slice, double Compress takes three heuristic steps, and double Wrap takes five under a batch proof and a top proof. A history proof adds one.

*Proof.* After two paired folds, $\mathrm{err}'(X,Y)$ has degree at most 2 in each variable, once we multiply it by $XY$ in the case of $\mathsf{H}$. It is nonzero, since $\mathrm{err}$ is its $\mathrm{eq}$-weighted mean, its coefficient of $XY$ or its sum over $`\{0,1\}^2`$, according to the round. The substitution $X^iY^j\mapsto X^{i+4j}$ is one-to-one, so it stays nonzero, with degree at most 10. The tail adds $\sum_i\delta_iX^{2^i}$. If the $S_u$ have errors $\delta_u$, not all zero, then $\sum_ue_u^{(-t)}\delta_u\ne 0$ for some $t$, because the Moore matrix of a basis is invertible. For the steps, apply Theorem C5 twice. The inner wrap's layout differs from Wrap's only in the arity, and still names each class once. ∎

The outer step of double Wrap is own-code and has exports, so we claim no margin from the lag for it. A chain that admits several of these forms must count the steps of the deepest.

## Appendix D. Hidden and tagged layers

A hidden layer hashes its columns, its tree and its long messages with tagged SHAKE128 blocks, on a slice of its own. It sends only digests, nonces and short messages, each absorbed before the next challenge, from which V computes the challenges with $\mathrm{G}$. Given those, the layer's verifier is a fixed number of Keccak calls under affine equations, and the layer above proves that it accepts. Let both layers have (R) and (C), and let each hash the circuit files, the list and all the earlier bits of the proof, raw and in its own part of $\mathrm{G}$, before its first root. Theorem 5 of [the page on terminals](recursive-backend-block-proof.md) shows that Theorem A5 then applies first to the upper layer's slice and then to the hidden layer's, joined with its part of $\mathrm{G}$, so that the layer costs one heuristic step. Theorem 11 there stacks the layers, and Lemma Mix of [the page on their options](terminal-proof-dials.md) lets short seeds replace some of the digests.

The step is needed because the extractor reads the table from the calls of a hash that the next layer computes. A tagged layer gives the extractor something else to read. Its trees use SHAKE256 with 64-byte digests, which we never idealize. Its challenges come from $\mathrm{G}$, which no circuit computes. And its prover is forced to show the witness to $\mathrm{G}$. We summarize the construction from [the page on tagged layers](../zero-knowledge/hidden-proof-layers.md).

Choose linear forms of the table from which the layer's children can be rebuilt, one word after another, and encode their values in Reed–Solomon rows of dimension $k$. Here a *symbol* at a point is a tuple with one value for each row, and it is *true* if these are the values that the committed table gives. Once the table is fixed, $\mathrm{G}$ maps each point and symbol to a $b$-bit *tag* and a digest. It also maps a nonce to $t$ strings of $b$ bits. P must send a nonce and $t$ distinct points, with symbols whose tags are these strings. The sent symbols join the layer's claim under challenges of their own, which forces them to be true.

An honest prover tags millions of symbols, enough to cover a good share of all tags, and tries nonces until it holds all $t$ strings. A prover that has tagged fewer than $k+e$ true symbols, for some slack $e$, covers very few tags. With $Q_A$ queries, it matches the strings with true symbols with probability at most about $Q_A\big((k+e-1)2^{-b}\big)^t$ (Lemma 3 there). For example, with $k=10{,}291$, $e=29$ and $2^{24.3}$ possible tags, twelve symbols give 132 bits.

So the log of queries to $\mathrm{G}$ holds enough true symbols to decode. It may hold false ones too, and a fold sorts them out. The matching symbols and the XOR of their digests, with nothing else that P can vary, determine a challenge that folds the rows into a shorter word. That word is tagged and folded in turn, and the last layer opens the last one. A *reader* works back from there, keeping at each level the logged symbols that agree with the fold, and decoding them. Like the sent symbols, the last word joins the layer's claim under challenges of its own.

When we stack such layers we call them all tagged, but only the lowest needs tags. Each further one uses the same hash and challenges, and in place of tags sends the value of one random bilinear form on its table. The reduction to collisions reads that table from such values by rewinding (Lemma 7 there).

Theorems 6 and 8 of that page bound the probability that the reader fails, for one tagged layer and for several, with no heuristic step for them. They take $\mathrm{G}$ as a random function that the ledger reaches only by making and checking proofs, classical parties that run in bounded time and can be rewound, circuit files that meet the five hypotheses of Section 3 there, and chains and a last tree that name classes as Lemma 1 there asks. They assume that each reduction finds a collision in SHAKE256, at 64 bytes, with probability at most its mean time divided by $2^{254.6}$, the generic value. Adding the terms for the tower design's lower steps gives a sum that reaches 1 at 125.4 to 125.8 bits for one tagged layer and 124.9 to 125.3 for two, against 126.9 for the top proof (Section 6 there). These figures take the running time, in Keccak calls, between one and two times the number of queries, and each further factor of 4 costs about a bit. That assumes a cap on the work of checking relayed proofs, which no ledger rule enforces.

## Appendix E. Lower bounds

How short could a proof of this kind be? Give its prover a *budget* of $2^{\pi}$ hash calls for each tree and each grinding. Grinding then supplies at most $\pi$ of a round's 132 bits, and the proof must supply the other $\kappa=132-\pi$. Roughly, it pays for them in three ways.

- **Paths.** A cheater can guess the queries, so they must carry $\kappa$ bits of entropy. In a binary tree, each bit costs about one sibling digest.
- **Columns and rows.** A table of $W$ bits can be made tall or wide. If the opened columns hold $C$ bits, then the combinations of rows hold about $\kappa W/C$. Together they take about $2\sqrt{\kappa W}$ bits at best.
- **Rounds.** Each halving of a layer of AND gates costs two field elements.

Adding layers reduces the number of calls that the last layer proves, but only so far, since every layer must prove the calls that open the one below.

This appendix turns these estimates into bounds for two classes of proofs. The hash is a classical random oracle with whole 256-bit digests, V's challenges are public coins, and the bounds are what it costs to be sound against provers with unlimited computation. We take $8\le\pi\le 31$.

### The two classes

**Class A.** A layer proves $N$ hash calls. P commits to a table in one Merkle tree. A *front end* reduces the statement to a linear claim on the table, and an *opening* proves that claim. The rules are these.

- **(c0) Budget.** Before grinding, every round errs with probability at most $2^{-\kappa}$. The tree takes at most $2^{\pi}$ calls, and a call absorbs at most 1,344 bits, as in SHAKE128.
- **(c1) Circuit.** The table $w$ is a vector of bits, whose masks span a space $\mathcal{F}$ of codimension $W\ge Nw_J$. It feeds $J$ layers of AND gates. A claim about layer $d$ gives the value of a quadratic function, with coefficients in a field $S$ of $s$ bits, of the bits that feed that layer. The *rank* of such a function is the least number of products of two linear forms that it needs, up to an affine function. For some challenges, the first claim about layer $d$ has rank at least $Nn_d$. The numbers $w_J$ and $n_d$ are those of one of our *schedules*, the choices of which inner states or carries of a Keccak or BLAKE3 call to commit. We count only those in $w_J$, and not the call's input.
- **(c2) Front end.** The layers of gates are reduced in turn, with one claim at a time, by the three kinds of round below. Each round sends a fixed number of elements of $S$, whole. The last claim is $\psi(w)=y$, for a linear map $\psi$ to at most 128 bits.
- **(c3) Opening.** The leaves $L_x$ are fixed $`\mathbb{F}_2`$-linear maps of $w$. Given the challenges and the front end's messages, so are the messages $E$ that precede the challenges of $\psi$, and the messages $R$ that follow them and precede the queries. We count $\psi$ as part of $R$. V checks the paths, and applies a test to the challenges, the front end's messages, $E$, $R$ and the opened leaves. The honest values for every table pass, valid or not, after any messages of the front end.
- **(c4) Soundness.** Whatever the front end's messages, two bounds hold. For any $e\notin\mathcal{F}$ fixed before the challenges of $\psi$, we have $\psi(e)=0$ with probability at most $\eta=2^{-20}$. And a prover that commits to $w$ gets the opening accepted with some $y\ne\psi(w)$ with probability at most $2^{-\kappa}$.
- **(c5) Tree.** V opens a set $T$ of $q\le 64$ leaves, drawn from a fixed distribution $\mu$, independently of everything else. Each leaf has rank $B$, each possible $T$ has rank $C=qB$, and the further rank $p=\mathrm{rk}(E,L_T)-C$ is fixed. The place of a leaf in the tree may depend on digests, as in a sorted tree, but $\mu$ is a distribution on sets of leaves and not of places. Different leaves are different inputs, and P makes at most $n_j$ calls at height $j$.
- **(c6) A layer that is sent** has a complete binary tree of height $H$, and $D(T)$ is the number of siblings on the paths. One string encodes $E$, $R$, the opened leaves and the siblings. Its decoder is given the challenges, the front end's messages and $y$, works for every table as in (c3), and makes no call of the tree off the opened paths. The string's length depends only on the challenges and the digests, and so does P's choice among its calls.
- **(c7) A hidden layer** sends nothing, and has all its leaves at depth $H$, under nodes of at most five children. Its messages have fixed lengths. It gives the next layer a fixed number of calls to prove, which for every possible $T$ includes one for each node on the paths, each block of an opened leaf and each block of a message. Each round of the front end sends a message of its own.

The rounds of (c2) start from a claim about a function $M$.

- A *field-linear round* sends the values of $j$ functions $M_1,\ldots,M_j$. The challenge picks a combination $M'$ of $M$ and the $M_i$ over $S$, and the new claimed value is the same combination of the values. V checks nothing about these values, except perhaps affine relations over $S$ that hold for all bits. The rounds $\mathsf{E}$ and $\mathsf{H}$ are of this kind.
- A *split* writes $`M=M_0+\sum_{i=1}^jM_i^{(h_i)}`$, with Frobenius powers, and sends the values of $M_1,\ldots,M_j$. The new function is $M_0+\sum b_iM_i$ for uniform $b\in S^j$. The round $\mathsf{S}$ has $j=1$. Splits serve to remove Frobenius powers, of which $S$ has $s$, and we require that the product of the numbers $j+1$ over the splits of one layer is at most $s$.
- The *tail* is the round $\mathsf{T}$ on $m\ge 1$ products, with $\rho$ uniform in $S^m$. It ends the layer.

In a tree ordered by position, a cap on siblings, which P meets by trying nonces, belongs to $\mu$. The tries come out of the same budget as the grinding, so (c4) still holds with $\kappa=132-\pi$.

**Class L** is the part of class A that has $B\ge 32$ and ends as Ligero does. The last message before the queries is a row $z$, a word of an additive MDS code of length $n$, the number of leaves, and of dimension $d\ge\max(2,q,W/B-1)$ over symbols of $\omega$ bits. Every codeword is the honest $z$ of some table. At an opened leaf $x$ with value $v$, V tests that $z(x)=t_x(v)+c_x$. Here $t_x$ is linear and maps the values of $L_x$ onto the symbols, $c_x$ is linear in the other messages, and both are fixed before $z$ is sent. Any $d$ leaves are independent. The layer is round-by-round sound, in fewer than $2^{20}$ rounds. For some false statement, P has messages that read no leaf and pass all of V's other checks, with any codeword as $z$.

### Four lengths

First, no clever encoding can save much of what V reads. Fix the front end's messages as functions of the challenges alone, and let $w$ be uniform. The *view* $(E,R,L_T)$ has a rank $L_v$, which depends on the challenges. If the paths have $p_j$ siblings at height $j$, call $L_v+\sum_jp_j(256-\log_2n_j)$ the *cost* of the run.

**Lemma E1 (encoding).** The probability that the cost is at least $\Lambda$ and the string of (c6) has at most $u$ bits is at most $2^{u+129-\Lambda}+2^{-190}$.

*Proof.* The last term covers two equal digests among P's calls for the tree. Without them, different nodes are different inputs. There are fewer than $2^{u+1}$ strings and at most $2^{128}$ values of $y$. Fix one of each and the challenges, and run the decoder first, sampling the oracle lazily. Its output, a view and a list of siblings with their heights, is independent of $w$ and fixes a cost. The view is that of $w$ with probability $2^{-L_v}$. If the output is right, the calls that give the siblings are distinct, and the decoder has not made them. So each sibling at height $j$ is the answer to one of at most $n_j$ fresh calls of P. A union bound over which calls these are gives $\prod_j(n_j2^{-256})^{p_j}$. ∎

Next come the rows. It takes about $W/C$ sets of queries to determine the table, and $R$ must hold about $\kappa$ new bits to catch a cheater on each.

**Lemma E2 (rows).** Let $t$ be the largest integer with $`p+tC<W`$. (a) For any fixed set $T_1$ of opened leaves, $L_v\ge p+C+(t-1)(\kappa-2)(1-2^{-18})$ with probability at least $1/2$. (b) The mean rank of $(E,R)$ is at least $p+t(\kappa-1)(1-2^{-19})$. (c) In class L, $L_v\ge C+\omega(d-q)$ always, and $z$ has rank $\omega d$.

*Proof.* Draw $T_1,T_2,\ldots$ independently from $\mu$. Put $`K_j=\ker(E,L_{T_1},\ldots,L_{T_j})`$ and $r_j=\dim R(K_j)$, so that $L_v=p+C+r_1$ and $\mathrm{rk}(E,R)\ge p+r_0$. For $`j<t`$, the space $`K_{j+1}`$ has codimension at most $`p+tC<W`$, and so does not lie in $\mathcal{F}$. It is fixed before the challenges of $\psi$. So the event $G$ that $\psi\ne 0$ on it has probability at least $1-\eta$.

Let a cheater commit to $w$, send $Ew$ and then $R(w+e)$, with $e$ uniform in $K_j$, and let V open $`T_{j+1}`$. The vector $Re$ is uniform in $R(K_j)$. Given $G$, with probability at least $`2^{r_{j+1}-r_j-1}`$ we have both $\psi(e)\ne 0$ and $Re=Ru$ for some $`u\in K_{j+1}`$. V then sees the honest view of $w+u$ with valid paths, and accepts a false claim. By (c4) and Jensen's inequality, $`r_j-r_{j+1}`$ has mean at least $\kappa-1-2\eta$ given $G$. It is never negative, so its mean is at least $(\kappa-1)(1-2\eta)$. Summing from $j=0$ gives (b).

For (a), fix $T_1$, and condition on the challenges for which $r_1$ is at most its median. This at most doubles $2^{-\kappa}$ and $\eta$. Summing from $j=1$ bounds the conditional mean of $r_1$, and hence the median.

For (c), take $d-q$ further leaves. They are independent of each other and of $L_T$, and the view determines $t_x(L_xw)=z(x)+c_x$ at each. ∎

Now the paths. Call $\mu\{T\subset U\}$ the *mass* of a set $U$ of leaves. A cheater can change its claim and keep about $W/B$ leaves of its choice as they are, so no set of that size has much mass. We count how many such sets it takes to cover the openings that have few siblings.

**Lemma E3 (paths).** Let $a=\lfloor(W-p-1)/B\rfloor$ be at least $q$, and put $\beta(\nu)=\max\big(1,\binom{\nu}{q}/\binom{a}{q}\big)$ and $\mathsf{m}=2^{-\kappa}/(1-\eta)$. Then every set of $\nu$ leaves has mass at most $\mathsf{m}\beta(\nu)$.

(a) Put $M(0,e,r)=1$ if $e=q$ and $r\ge 0$, and 0 otherwise. For $h\ge 1$, put

```math
M(h,e,r)=\min\bigg(\beta(e2^h),\ \sum_j\binom{e}{j}2^{e-j}M(h-1,e+j,r-e+j)\bigg).
```

In a layer that is sent, $`\mu\{D(T)\le D\}\le\mathsf{m}M(H,1,D)`$ for every tree and every $D$.

(b) Define $M'$ in the same way, with $\beta(\min(e5^h,n))$ as the first bound and $\sum_{e'}c(e,e')M'(h-1,e',r-e)$ as the second, where $c(e,e')$ is the coefficient of $X^{e'}$ in $((1+X)^5-1)^e$. In a hidden layer of height $H$ with $n$ leaves, the paths have at most $r$ nodes with probability at most $\mathsf{m}M'(H,1,r)$.

*Proof.* Take at most $a$ leaves that contain a possible $T$. Together with $E$ they have rank at most $`p+aB<W`$, so they all vanish on some $e\notin\mathcal{F}$. A cheater who answers for $w+e$ passes whenever the queries fall among those leaves, and its claim is false with probability at least $1-\eta$. So they have mass at most $\mathsf{m}$. A uniform set of $a$ among $\nu\ge a$ leaves contains any one $T$ among them with probability $\binom{a}{q}/\binom{\nu}{q}$, which gives the bound $\mathsf{m}\beta(\nu)$.

(a) Consider the sets $T$ whose ancestors at height $h$ are $e$ given nodes, and which need at most $r$ siblings below these. They have probability at most $\mathsf{m}M(h,e,r)$, by induction on $h$. The first bound is the mass of the leaves below. For the second, choose the $j$ nodes at which the paths fork, and a side for each of the others, each of which uses up a sibling. (b) Complete the tree to a five-way one, by children that are never opened. Each of the $e$ nodes uses up a call, and $c(e,e')$ counts the choices of $e'$ children, at least one for each node. ∎

In class L a cheater can do better, because even a random table agrees with some codeword on more than $d$ columns.

**Lemma E4 (random tables).** In class L, the alphabet has size $Q=2^{\omega}\ge n-d+1$. For $d\le a'\le\nu$, put $X=Q^{a'-d}\exp\big(2\sqrt{a'\nu/Q}\big)$. Among any $\lceil X\rceil$ sets of $a'$ leaves, all within the same $\nu$ leaves, one has mass at most $2^{-\kappa}$. If $\binom{\nu-q}{a'-q}\ge 2X$, then every set of $\nu$ leaves has mass at most $2^{1-\kappa}\binom{\nu}{q}/\binom{a'}{q}$. So in Lemma E3 we may replace $\beta(\nu)$ by $2\binom{\nu}{q}/\binom{a'}{q}$ where that is smaller, for any such $a'$, chosen for each $\nu$.

*Proof.* The first claim is the usual bound on the length of an MDS code. For the second, take the false statement, commit to independent uniform values of the leaves, and send the messages that read no leaf. For every transcript, the symbols $t_x(v_x)+c_x$ are independent and uniform. One set agrees with some codeword with probability $Q^{d-a'}$, and two sets that share $i$ leaves both do with probability $Q^{2(d-a')+\max(i-d,0)}$. So the number of agreeing sets has variance at most its mean times $\sum_j\binom{a'}{j}\binom{\nu}{j}Q^{-j}\le\exp\big(2\sqrt{a'\nu/Q}\big)$. With $X$ sets or more the mean is at least this factor, and by the second moment method some set agrees with probability at least $1/2$. An earlier challenge is bad with probability below $2^{20-\kappa}$, so some run has an agreeing set and no bad challenge. There the cheater sends that codeword, and passes whenever the queries fall in the set. Those queries are bad, so (c0) bounds the set's mass.

For the third claim, let $U$ have $\nu$ leaves and mass $\mu_U$. Fewer than $X$ of its subsets of size $a'$ have mass above $2^{-\kappa}$. Their mean mass is $\mu_U\,\theta$, with $\theta=\binom{a'}{q}/\binom{\nu}{q}=\binom{\nu-q}{a'-q}/\binom{\nu}{a'}$. So $\mu_U\,\theta\le 2^{-\kappa}+\mu_UX/\binom{\nu}{a'}\le 2^{-\kappa}+\mu_U\,\theta/2$. ∎

Last, the rounds. The round $\mathsf{H}$ halves the rank for two elements, and no field-linear round with a small enough error does better.

**Lemma E5 (rounds).** (a) Let a field-linear round with error $`\varepsilon<1`$ send $j$ values, and let every $M'$ have rank at most $\rho$. Then $\mathrm{rk}\,M\le(j+1)\rho$. If $`\varepsilon<(\rho+1)^{-j}`$, then $`\mathrm{rk}\,M\le\rho\lceil(j+1)/2\rceil`$.

(b) If a split sends $j$ values, every new function has rank at most $\rho$, and $`\rho+1<|S|`$, then $\mathrm{rk}\,M\le(j+1)\rho$.

(c) In class A, $s\ge\kappa$. With $\bar{\rho}=\min(Nn_d,2^{25})$, layer $d$ costs at least

```math
\min_{1\le s'\le s}\Big(\lceil\log_2s'\rceil+2\log_2(\bar{\rho}/s')\Big)-0.34
```

elements of $S$.

*Proof.* A quadratic function $f$ of bits has an alternating *polar* matrix, with the coefficient of $b_ib_k$ at $(i,k)$ and $(k,i)$. In characteristic 2 the rank of $f$ is half the rank of that matrix: a symplectic basis writes $f$ as that many products plus the square of a linear form and an affine part, and on bits such a square is linear. So rank is subadditive, is unchanged by Frobenius powers and by extending the field, and is at most $\rho$ exactly when the Pfaffians of size $2\rho+2$ vanish. These have degree $\rho+1$.

(a) We may assume that $M$ has positive rank, and we take functions modulo constants. Let $\mathcal{V}$ be the span of $M$ and the $M_i$, of dimension at most $j+1$. Take a linear functional $\lambda$ on $\mathcal{V}$ with $\lambda(M)=\mathrm{err}\ne 0$. A cheater who adds $\lambda(M_i)$ to each true value passes V's checks, and the new error is $\lambda(M')$. So $M'$ lies with probability at most $\varepsilon$ in any hyperplane that misses $M$. Hence $M$ is in the span of every set that holds $M'$ with probability above $\varepsilon$. The set of all $M'$ is one, and a basis drawn from it gives the first bound.

For the second, pass to the algebraic closure, and let $Y$ be the projective variety of functions in $\mathcal{V}$ of rank at most $\rho$. It is not empty, since $M'=0$ has probability at most $\varepsilon$. It has at most $(\rho+1)^j$ components. Indeed, for an irreducible $Z$ of dimension $k$ and degree $\delta$, the components of $Z\cap Y$ have total degree at most $\delta(\rho+1)^k$. This is clear if $Z\subset Y$ or $k=0$. Otherwise some Pfaffian cuts $Z$ in components of dimension $k-1$ and total degree at most $\delta(\rho+1)$, by Bézout's theorem, and we induct. So the cone over some component $X$ holds $M'$ with probability above $\varepsilon$, and $M$ lies in the span $\Lambda$ of $X$, of projective dimension at most $j$.

If $X$ is a point, $M$ has rank at most $\rho$. Otherwise let $\sigma_k$ be the closure of the union of the spans of $k$ points of $X$. It is irreducible, and its points have rank at most $k\rho$. We show that $`\sigma_{k+1}=\Lambda`$ or $`\dim\sigma_{k+1}\ge\dim\sigma_k+2`$, a lemma of Palatini. Call $x$ a *vertex* of a variety $Z$ if $Z$ contains the line from $x$ to each of its points. The vertices form a linear subspace of $Z$. If every point of $X$ is a vertex of $\sigma_k$, then $\sigma_k=\Lambda$. If not, the points that are not vertices are dense in $X$. The closed cone over $\sigma_k$ from such an $x$ has $x$ as a vertex, is irreducible of dimension $\dim\sigma_k+1$, and lies in $`\sigma_{k+1}`$. If $`\sigma_{k+1}`$ has that dimension too, it equals each of these cones. Its vertices then include a dense part of $X$, and so all of $\Lambda$. Since $\dim\sigma_1\ge 1$, we get $\dim\sigma_k\ge\min(2k-1,\dim\Lambda)$, and $\sigma_k=\Lambda$ for $k=\lceil(j+1)/2\rceil$.

(b) Each Pfaffian of $\sum_{i\ge 0}b_iM_i$ is homogeneous of degree $`\rho+1<|S|`$ in $(b_0,\ldots,b_j)$, and vanishes on $S^j$ at $b_0=1$. So it vanishes identically, and every $M_i$ has rank at most $\rho$.

(c) In the tail, a false value passes with probability $2^{-s}$, so $s\ge\kappa\ge 101$. Let $\rho_i$ be the greatest rank, over all transcripts, after the layer's $i$-th round, and let $\tilde{\rho}_i$ be the least of $\bar{\rho},\rho_0,\ldots,\rho_i$. Then $\tilde{\rho}_0=\bar{\rho}$, and $\tilde{\rho}$ is at most $m$ before the tail. A round that lowers $\tilde{\rho}$ has $`\rho_i<2^{25}`$, and lowers it by a factor of at most $`\rho_{i-1}/\rho_i`$. Splits together give a factor $s'\le s$ for at least $\lceil\log_2s'\rceil$ elements. A field-linear round with factor $f$ has $j\ge 2\log_2f$ in all but one case. For $j\ge 6$ this follows from $f\le j+1$. For $j\le 4$, and for $j=5$ with $`\rho_i<2^{20}`$, we have $`(\rho_i+1)^j\le 2^{100}<2^{\kappa}`$, and it follows from $f\le\lceil(j+1)/2\rceil$. The remaining case has $j=5$, $\rho_i\ge 2^{20}$ and $`2^{2.5}<f\le 6`$. It occurs at most once, as $\bar{\rho}\le 2^{25}$, and then $j\ge 2\log_2f-0.17$. Last, $m\ge 2\log_2m-0.17$. ∎

### The bound

A *shape* is a schedule with values of $W$, $s$, $q$, $B$, $p$, $H$ and the $n_j$, and in class L of $d$ and $\omega$, that meet the inequalities of the class and of Lemmas E4 and E5(c). A sent layer has $n=2^H$ and $n_j\ge 2^{H-j}$. If $`a<q`$, Lemma E3 says nothing, and we count no siblings or nodes. For a sent layer, add up four lengths.

- *Siblings:* the least value of $\sum_jp_j(256-\log_2n_j)$ with $p_j\le q$ and $\sum_jp_j=D$, where $D$ is least with $\mathsf{m}M(H,1,D)\ge 1/2$.
- *Columns:* $C=qB$.
- *Rows:* the rest of $L_v$ in Lemma E2(a), or in class L the larger of that and $\omega(d-q)$, less 128 bits for $y$.
- *Rounds:* $s$ times the sum of Lemma E5(c) over the layers of gates.

Let $\Phi(N)$ be the least sum over all shapes. For a hidden layer, add the least $r$ with $\mathsf{m}M'(H,1,r)\ge 1$, the $q\lceil B/1344\rceil$ blocks of the leaves, the blocks of the rounds and the blocks of the other messages. For each layer of gates, the rounds take the least $\sum_i\lceil j_is/1344\rceil$ with $\prod_i(j_i+1)\ge\bar{\rho}$, and together at least the blocks that Lemma E5(c) fills. The other messages fill their blocks with the bits of Lemma E2(b) less 128, or in class L with $\omega d$ bits if that is more. Let $\mathrm{Out}(N)$ be the least sum.

**Theorem E6 (length).** In either class, on every table, at least a fifth of the proofs of a sent layer for $N$ calls have more than $\Phi(N)-8$ bits. A hidden layer for $N$ calls gives the next layer at least $\mathrm{Out}(N)$ calls to prove. Let $`N^{*}`$ satisfy $`\mathrm{Out}(N^{*})\ge N^{*}`$. For any tower of layers in the class whose first layer proves at least $`N^{*}`$ calls, the bound on length holds with $`N=N^{*}`$.

*Proof.* Take the experiment of Lemma E1. For every tree, $D(T)\ge D$ with probability above $1/2$. Given $T$, the other challenges are independent of the tree, and give the rank of Lemma E2 with probability at least $1/2$. So with probability at least $1/4$, the cost is at least $\Lambda$, the sum of the first three lengths plus 128. By Lemma E1 with $u=\Lambda-136$, the string has more than $u$ bits with probability at least $1/4-2^{-7}-2^{-190}$. By (c6) its length depends only on challenges and digests. Up to another $2^{-190}$ for equal digests, these have the same distribution for every table and any messages of the front end. Those messages are sent besides, and Lemma E5 bounds their length.

In a hidden layer, some possible $T$ has at least $r$ nodes on its paths. Messages of fixed length are at least as long as their rank on any challenges, and $y$ accounts for at most 128 bits of that rank. As in the proof of Lemma E5(c), a round that sends $j$ elements lowers $\tilde{\rho}$ by a factor of at most $j+1$, and $\tilde{\rho}$ is at most $m$ before a tail of $m$ elements. This gives $\mathrm{Out}(N)$.

A shape for $N$ calls is a shape for fewer, with no greater sum, so $\Phi$ and $\mathrm{Out}$ are monotone. Hence the number of calls never falls below $`N^{*}`$. ∎

The table below gives the bound, [as we compute it](../../code/short-proofs/short-hash-proofs/lower_bounds.out), next to our prototypes. Each row takes the least sums over the schedules of one hash, for layers that prove calls of that hash: BLAKE3 in the first row and 24-round Keccak in the others. For towers, $`N^{*}`$ is then between 80 and 88. The final two prototypes are Compress in units, single and double (Appendix F.2).

| Proof | Budget | Class A, kB | Class L, kB | Prototype, kB |
|-|-|-|-|-|
| Flat wallet proof of about 1,530 calls, with one tree | $2^{24}$ | 11.6 | 14.2 | 26.6–28.1 |
| Last layer of 550 calls | $2^{30}$ | 9.4 | 10.7 | 18.2 |
| Tower on SHAKE128, of any height | $2^{27}$ | 6.9 | 7.5 | 15.2 |
| | $2^{30}$ | 6.6 | 7.2 | |
| | $2^{31}$ | 6.5 | 7.1 | |

At these budgets, then, take a tower on SHAKE128 in either class whose first layer proves at least $`N^{*}`$ calls of 24-round Keccak. At least a fifth of its proofs are longer than the [6.2 kB](../../code/shared/tachyon-sizes) of Tachyon's shortest proof.

The classes are narrow, and none of our prototypes lies exactly in either. They variously send some parts in the clear, use several roots or trees, two test rows or salts, or start from several claims. We have not shown that such departures gain little, and a cheaper hash does move the bound. At a budget of $2^{30}$, twelve-round Keccak lowers it to 5.6 and 6.0 kB.

The budget matters too. For SHAKE128 the bound falls by about 0.1 kB with each doubling, and at $2^{31}$ it exceeds 6.2 kB by only 0.3 kB in class A. We stop there because the proof of Lemma E5(c) uses $\kappa\ge 101$. A proof with 128 bits per round and budget $2^{\pi}$ has the same $\kappa$ as one with 132 bits and budget $2^{\pi+4}$, and meets that limit on its trees, so it lies in that class. At 128 bits, the table's last row therefore holds for budgets up to $2^{27}$. The 128-bit prototypes of Appendix F.2 are far past this: [their shapes](../../code/short-proofs/recursive-backend-block-proof/shapes) grind at least 32 bits before the last layer's positions alone.

## Appendix F. Bits, further measurements, Lean and related work

### F.1 Sums over steps

Each heuristic step brings its own error. To check that the parameters leave room for several, we add up the errors that bear on supply integrity, although they come from different ideal models and no theorem joins them.

Write the hash calls of all parties as $2^{128}x$, and charge nothing for the time that the reductions take. By Theorem A5, a step contributes $x/16+x^2/2$. For a batch proof, which hashes with BLAKE3, we take $x/16+5x^2/6$ (Appendix A.4). Collisions elsewhere in the ledger add $x^2/2$. The table gives $\log_2$ of the number of calls at which [the sum](../../code/short-proofs/short-hash-proofs) reaches 1, for one shape of wallet proof and no history proof.

| What stands over the wallet proof | Steps | Bits |
|-|-|-|
| Compress | 2 | 127.6 |
| Double Compress | 3 | 127.4 |
| A batch proof and a top proof | 3 | 127.3 |
| A batch proof and a terminal of two layers, or Wrap under a batch proof and a top proof | 4 | 127.1 |
| Double Wrap under a batch proof and a top proof | 5 | 127.0 |

A second shape, for the signature proof, costs 0.1 to 0.2 bits, and the history proof 0.2 to 0.4. With both, the tower design's own proofs come to 126.9, or 127.1 with the sharper constants of [its page](short-tower-block.md). So a step costs very little in bits. Its price is the heuristic itself.

Spend authority needs a further assumption, that BLAKE3 acts as a random function in signatures that are checked inside proofs. This is not one of the steps (Theorem E.3 of [the tower's block proof](short-tower-block.md)).

For quantum attackers, Appendix A of that page has weak bounds for the top proof over base wallet proofs, under assumptions that no ledger rule enforces. We have no such sum for the short proofs. One obstacle is that the simulator must repeat the work of honest provers, and a flat wallet proof takes [$2^{22}$ to $2^{24}$](../../code/short-proofs/flat-wallet-proof/figures.out) hash calls to make, where a base one takes [$2^{19.3}$](../../code/shared/wallet-proof/times.out). This load alone weakens the quantum bounds or makes them vacuous.

### F.2 Further measurements

**Wraps.** [The wrapping layer](../../code/short-proofs/short-hash-proofs/wrap/run.out) shrinks the [61.4 kB](../../code/short-proofs/short-hash-proofs/wrap/inputs.out) base proof of a test circuit that makes 1,532 hash calls into the forms below. Timings use one core of the processor from Section 3.

| Form | Single, kB | Time to prove, s | Double, kB | Time to prove, s |
|-|-|-|-|-|
| Wrap | 21.0 | 4.6 | 17.1 | 9.5 |
| Compress | 20.9; 19.5 | 0.75; 3.7 | 16.1 | 6.3 |
| Compress, staggered | 18.8 | 4.1 | | |
| Compress in units | 18.2 | 17 | 15.2 | 11 |

Wrap and Compress take 4 to 11 ms to verify, and the forms in units about 40. Sizes and proving times are means over eight proofs, and single sizes differ from the mean by under 0.5 kB.

The Wrap of 21.0 kB has $n=6\cdot 2^{20}$, $H=23$, $k=576$, $w=144$, $a=1{,}626$, $\ell=156$ under one-set sampling, $\eta=1$ and $q=9$. It grinds 9, 12 and 21 bits before the samples, $\gamma$ and the positions. [A script](../../code/short-proofs/short-hash-proofs/wrap/shapes.out) checks the errors of the test for every shape. Among the wraps in this table and the next, only the Compress of 19.5 kB and the staggered one have shapes that Lean certifies (Appendix F.3). The three certified shapes of Wrap give 20.7 to 21.1 kB in 3.4 to 23 s.

The next table covers the two base proofs of a whole payment in the tower design, with [the batch prover's time](../../code/short-proofs/short-hash-proofs/wrap/absorb.out) for each. Steps include the history proof, and a batch proof and a top proof add two more. The base proofs are proved and verified on a Xeon Platinum 8488C.

| Proofs | Steps | kB | Time to prove, s | Time to verify, ms | Time to absorb, ms |
|-|-|-|-|-|-|
| [Base](../../code/short-proofs/flat-wallet-proof/timing.out) | 2 | 145 | 0.19 | 3 | 4.8 |
| Wrap of the base proofs | 3 | 26.7 | 9.2 | 7 | 5.1 |
| Double Wrap | 4 | 18.4 | 12 | 10 | 7.4 |
| Double Compress | 4 | 17.1 | 11 | 14 | cannot be absorbed |

The step that a Wrap adds is own-code, and that of a final Compress is foreign. These wraps have no masks, so they hide what the wallet proofs hide, and do not hide the anchor.

**Toward 10 kB.** We [searched the parameters](../../code/short-proofs/recursive-backend-block-proof/lengths) with a model of a terminal's length, which matches our prover to within 40 bytes. With the full 24 rounds of Keccak and 132 bits per round, it found 12.8 kB at 280 core-seconds, and nothing under 12.26 kB up to 4,400, among the forms with constant tags. Without them the floor is 12.1 kB. These are estimates, not lower bounds.

Twelve-round trees go further. Their analysis treats the tagged calls of TurboSHAKE128 as the oracle, or for a framed sponge its permutation as ideal (Section 8 of [the terminal's options](terminal-proof-dials.md)). The table gives [terminals of three layers](../../code/short-proofs/recursive-backend-block-proof/lengths/compare.out) over the recursive design's block circuit, timed on the processor of Section 3, from the circuit's assignment on.

| Bits per round | kB | Time to prove, core-seconds | Time to verify, ms |
|-|-|-|-|
| 132 | 11.6 | 15 | 50 |
| 132 | 11.2 | 52 | 72 |
| 132 | 10.6 | 140 | 109 |
| 128 | 10.0 | 2,000 | 108 |

The times are means, of four or five proofs in the last three rows. The theorems on terminals are stated for 132 bits per round, and hold for the last row with $2^{-128}$ in place of $2^{-132}$. There most of the work is grinding, so single runs vary from 340 to 4,600 core-seconds, and the model expects 1,280. The last two rows hash long messages with a framed sponge, and sort the last tree at every height. Framing both hidden layers, at 128 bits per round, gives 10.0 kB in 280 core-seconds, or 9.9 kB in 1,700. The hidden Keccak layer then has no constant tags, and its step must treat the calls of the sponge below it as unrelated code.

### F.3 Lean

Lean checks the algebra of many of these protocols, as interactive oracle proofs against classical attackers, with no added axioms. The theorems below are in [the development for the flat wallet proof](../../lean/short-proofs/flat-wallet-proof) unless linked elsewhere.

| Result | Lean | Scope |
|-|-|-|
| Theorem A1 | `twoCoins`, `sharp_bound_iid` | For $D'\le D$; $`\pi^{*}`$ is only shown to exist |
| Lemma A2 and Corollary A3 | `rbr_knowledge_form`, `rbr_knowledge_fold` | No bound on the extractor's time |
| Theorems C2 and C3, Compress, the inner wrap | `layered_front`, `layered_front_k`, `layered_front_t`, `inner_wrap` | Forms that take the circuit and program as data |
| Compress with [the staggered test](projected-quotient-staggered.md) | `layered_front_stag`, `staggered_one` | The same |
| A terminal's layers | `KL.descent_rbr_sound`, `FG.layers_sound` | One layer at a time, with its gates as data |

Lean's kernel also checks that every round errs with probability at most $2^{-132}$ for five shapes of Wrap and Compress, one of them staggered (`wrap448_top`, `wrap480_top`, `wrap528_top`, `oneSample_top`, `staggered_top`). It certifies no whole terminal. Section 6 of [the flat wallet proof's page](flat-wallet-proof.md) says what is checked of that proof.

Two theorems go through Fiat–Shamir, each for a second verifier written in Lean and with the proof's own hash calls ideal. [`fin_step`](../../lean/short-proofs/recursive-backend-block-proof) extracts from a terminal's last layer, and [`fc_step`](../../lean/short-proofs/commit-first-block-proof) from the commit-first proof, each at shapes with a numerical certificate. Their pages describe the rest of those developments, each in its Section 7, and Section 6 of [the page on the larger variants](self-verifying-proof-coding.md) says how far the recursive design's own theorem reaches.

Otherwise these theorems leave out hashes, trees, transcripts, decoders and loaders. They do not cover Theorem A5, Appendix B.1, Proposition C6, tagged layers or Appendix E, and no proof ties them to our code. The theorems that go on to the rules for payments, `fc_chainN` and [`short_stamp`](../../lean/recursion/terminal-proof-joins), assume extraction.

### F.4 Related work

**Short proofs from codes.** Closest to the flat wallet proof is the work of Feneuil and Rivain, who build short proofs for small statements from one masked, low-rate tree, in [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573), [SmallWood](https://eprint.iacr.org/2025/1085) and [CAPSS](https://eprint.iacr.org/2025/061). Arnon, Chiesa, Fenzi and Yogev use out-of-domain samples to single out one codeword in [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586). [Zhang et al.](https://eprint.iacr.org/2026/1561) and [Jia et al.](https://eprint.iacr.org/2026/2147) combine out-of-domain values with interleaved codes and an evaluation claim. Our fold by polynomial division resembles that of [Eagen and Gabizon](https://eprint.iacr.org/2025/385), and our three trees commit to a response as the Ligerito of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187) does. We pack bits into binary fields as [Diamond and Posen](https://eprint.iacr.org/2023/1784) do.

**Past the Johnson radius.** [Diamond and Gruen](https://eprint.iacr.org/2025/2010) and [Crites and Stewart](https://eprint.iacr.org/2025/2046) refute conjectures that proximity gaps extend up to capacity. Theorem A1 uses no such conjecture. It allows exponentially many candidates, and pays for them with samples. [Jo](https://eprint.iacr.org/2026/1432) and [Chojecki](https://eprint.iacr.org/2026/1463) bound mutual correlated agreement past the Johnson radius, with related counts of agreement sets.

**Hidden layers.** In Orion, [Xie, Zhang and Song](https://eprint.iacr.org/2022/1010) shorten a proof of Ligero's shape by proving the verifier's linear checks in a second proof, a composition that [den Hollander and Slamanig](https://eprint.iacr.org/2024/1164) repair. [Chen, Bünz, Boneh and Zhang](https://eprint.iacr.org/2022/1355) (Section 7) withhold the combinations and the opened columns, and prove in an outer proof that the columns hash to their digests and pass the checks. They get under 10 kB by committing to the digests with a polynomial commitment such as KZG in place of a Merkle tree. Proving a proof's own openings is the self-recursion of [the Linea prover](https://eprint.iacr.org/2022/1633), and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) draw an inner proof's first challenge outside the circuit, from a short commitment to its inputs. [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) prove Keccak by sumcheck without committing to its rounds. In the same style, [Zhang et al.](https://eprint.iacr.org/2020/1247) treat circuits that are not layered, and [Liu and Zhang](https://eprint.iacr.org/2025/594) and [Hu et al.](https://eprint.iacr.org/2025/717) treat Boolean circuits. Uncommitted gates bring in the attack on Fiat–Shamir mentioned in Section 3. [Arnon and Yogev](https://eprint.iacr.org/2025/329) design a transformation to resist such attacks.

**Hiding.** Our masks are in the tradition of Ligero's, and of the padded sumcheck of [Frigo and shelat](https://eprint.iacr.org/2024/2010). [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) also add zero knowledge to hash-based proofs at little cost. Our salted leaves are statistically hiding commitments, of a kind that [Unruh](https://eprint.iacr.org/2015/361) studies against quantum attackers.

**Tagged layers.** Forcing a witness through the oracle goes back to Pass (CRYPTO 2003) and to [Fischlin](https://doi.org/10.1007/11535218_10). [Ganesh et al.](https://eprint.iacr.org/2022/1618), [Badertscher et al.](https://eprint.iacr.org/2024/1549) and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) obtain straight-line extraction for succinct proofs by making the prover show the oracle more than it sends. Our matching of tags is close to the approximate lower bound arguments of [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655). [Chiesa et al.](https://eprint.iacr.org/2024/1434) analyze rewinding reductions for Kilian's protocol, and [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) treat such arguments under Fiat–Shamir.

**Lower bounds.** Chiesa and Yogev give [tight security bounds](https://eprint.iacr.org/2021/188) for Micali's construction, and [a shorter construction](https://eprint.iacr.org/2021/281). [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) show that its length is asymptotically optimal in a broad class, under the randomized exponential-time hypothesis. Appendix E asks for constants, in much narrower classes. [Baldimtsi, Chalkias, Chatzigiannis and Kelkar](https://eprint.iacr.org/2022/1581) study how grinding trades time for bytes.
