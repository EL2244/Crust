# What shorter proofs save in the flat and recursive designs

Hash-based proofs are long. With the parameters that we start from, a wallet uploads 366 kB in our flat design, which has no recursion, and 81 or 128 kB in our recursive design, whose proofs anyone can merge. Elsewhere in these notes we find several ways to shorten such proofs, and analyze each alone. Here we put them into the two designs and ask what they are worth together.

Most of the ideas have the same target. A prover commits to a table over a small field, and must then produce a random combination of its rows. For soundness the random coefficients come from a large field, so the combination takes several times the bytes of a row. Our Reed–Solomon tests let the prover send, or commit to, something much shorter in its place. The 366 kB and 81 kB proofs already use the first of these tests. The later ones take 12 to 38% off a proof, on top of up to about 8% that comes from laying it out more tightly:

| Proof, in kB | At the start | Laid out more tightly | With the later tests too |
| --- | --- | --- | --- |
| Flat design: a wallet's proof, on a 20-year-old chain | 366 | 335 | 287 |
| Flat design: the proof for a full block | 179 | 173 | 108 |
| Recursive design: a mergeable proof, 128 kB variant | 128 | 123 | 94 |
| Recursive design: a mergeable proof, smaller variant | 81 | 80 | 70 |

The block proof's row is for the 366 kB wallet proofs, and the recursive rows use a short encoding, which a verifier expands before it checks the proof (Section 3).

The chain gains much less than these figures suggest. A wallet's proof never reaches it, a full block shares one proof among 910 payments, and the encrypted memo for the payee does not shrink at all. With its memo, a payment in a full block of the flat design goes from 2,038 bytes to 1,935, a saving of 5%. Shorter proofs matter most to those who upload and relay them, and to a chain whose blocks are far from full.

The savings cost some time, and they rest on coding theorems of our own, proved on the pages that we link. The security bounds that we quote are for classical attackers, except where we say otherwise. Sizes are for a payment with two inputs. The [code](../../code/short-proofs/shorter-proofs-priced) has a prototype of the flat design's wallet proof and scripts that count its costs.

## 1. Where the bytes go

Our proofs follow Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover arranges its witness in rows, reads each row as a polynomial, and evaluates it at many points to get a Reed–Solomon codeword. It commits to the columns of the result with a Merkle tree. The verifier asks for a random combination of the rows, and checks it against a few opened columns. [The chapter on short proofs](../../06-short-proofs.md) explains why this works.

Take a wallet's proof in the flat design. A row has 13,312 symbols of 16 bits, or 27 kB. If the combination's coefficients also had 16 bits, a fault in the rows could cancel with probability $2^{-16}$. With 128-bit coefficients it almost never does, but the combination is now eight rows long, or 213 kB.

The opened columns cost more still, and how many we need depends on what we can prove. [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) analyze the test at half the code's distance (their Theorem 4.1). On that analysis a false combination might match 60% of our columns, so the verifier must open about 150 of them, at more than 3 kB each. The same authors, and later ones, also go down to the *Johnson radius*, which is a match of about 45% here.

Our tests go after both costs.

**Polynomial multipliers.** Multiply each row by a random polynomial over a small field, in place of a scalar from a large one. A multiplier with $e$ coefficients carries $e$ symbols of randomness, yet it lengthens the combination by only $e-1$ symbols. This is the *polynomial-multiplier test*, Theorem 1 of [the page on multipliers](reed-solomon-polynomial-multipliers.md). Polynomial challenges as a proximity test are the idea of Polygero, by [Frigo and shelat](https://eprint.iacr.org/2026/2481). Our analysis concludes less than theirs, that the rows agree with fractions in place of polynomials, and in exchange takes the error far below one over the field's size.

Randomness is now cheap, and we use a great deal. Our wallet proof's multipliers have degree 1,679 and 32-bit coefficients, so the combination has 13,312 + 1,679 coefficients of 4 bytes, or 60 kB. Such long multipliers keep the test sound down to 29% of matching columns, in place of 60%, and so the verifier opens only 62. That gives the 366 kB proof, which would take 815 kB at half the distance. Near the Johnson radius we sketch 734 kB, on the first of two such analyses in Appendix A.

**A random modulus.** The prover need not send a combination whole. It can send the remainder modulo a random polynomial that the verifier picks, which takes 14 kB in place of 60. With high probability, even this short remainder singles out at most one candidate for the rows. A later message, which the prover must send anyway to prove its claim about the rows, then also ties that candidate to the columns. This is the *random-modulus test*, Theorems 1 and 2 of [naming rows by a random modulus](random-modulus-rows.md).

**One row per level.** When the rows are very long, the prover does not send their combination at all. It commits to it as a new, smaller table, and repeats, as in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Each table is a *level*, and combining its rows is a *fold*. The large field again multiplies what is handed down. In the recursive design, symbols are 64-bit words and challenges have 192 bits, so a fold takes three words per symbol. With polynomial multipliers the prover can hand down a single row over the small field, which is one word per symbol. That is the main theorem of [the page on multilevel proofs](multilevel-reed-solomon-rows.md).

## 2. The flat design

In [the flat design](../systems/flat-design.md), a wallet makes one proof for each payment and uploads it, and relays check it and pass it on. The chain keeps only the payment and the proof's *stub*, the digests of its messages. Validators derive every challenge from those digests themselves. A *block prover* then makes one *block proof*, which shows that behind each stub in the block lies a wallet proof that passes.

The wallet proof checks the owner's signature, which by default is SLH-DSA-128f, our *standard signer*. It also shows that the inputs are unspent. Time is divided into epochs, here of about a month, and each closed epoch's nullifiers, the tags that spends publish, are sorted into a Merkle tree. The proof has room for a path through every such *epoch tree*, so it grows as the chain ages. Our figures are for year 20.

With the design's basic parameters, a wallet proof has six messages and takes about 710 kB. We start from *set W*, the parameters of [our quantum theorem for this design](../quantum-proofs/quantum-ledger-reductions-set.md), which nearly halves that with the polynomial-multiplier test and a seventh message. We end at *set A* of [the format that gathers the savings](../systems/flat-parameter-set.md). The format allows note commitments of 60 or 61 bytes. We take 60 throughout, as W does, so that the two sets have the same classical bound at probability 1/2. The format's own tables take 61, which costs 2 bytes per payment and adds 1.9 bits.

### The wallet proof

The first saving needs no coding theory. If everyone keeps the top nodes of each epoch tree, a path can stop when it reaches one of them, after 19 steps in place of 28. These public tops, with tighter columns, bring the upload from 366 to 335 kB. We also pack the payment's header into 9 bytes in place of 28. And a nullifier's 32 bytes now hold 255 bits of hash in place of 254, which saves nothing but improves the bound at small probabilities by half a bit. Together we call these the *layout savings*.

Their price is the table of tops. It takes 0.6 MB in year 20 and keeps growing, it would be nine times as large if spam filled the trees, and the prover rehashes it for every proof.

The random-modulus test then brings 335 kB down to a computed 288, and [our prototype's proof](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) takes 287. That is a gain of 14%. The older test can be retuned too, and against that [the test's page](random-modulus-rows.md) finds a gain of 10 to 14%. The new prover must refuse and redraw about $2^{-111}$ of its challenges.

Proving [takes](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 0.54 s on one core, 2% longer than on set W, and a relay's check takes 4% longer. A validator spends 0.46 ms per payment in a full block, against 0.33 on set W (Appendix A).

### The block proof

The original block proof has 1,024 slots for a block of 910 payments, and takes 179 kB. Fitting the slots to the load would make that 173 kB, or [171](../../code/shared/keccak-block-proof/means.out) with more folds in a level. With one row per level it takes 108 kB at equal *coding time*, our model of the seconds spent encoding, hashing columns and grinding. That is 38% less than 173, and 29% less than the 153 that we estimate for a sketched variant of the original proof on published bounds. At 75 payments per block the same step goes from 116 to 72 kB. These sizes come from [the page on the one-row block proof](flat-block-proof.md), which calls the two proofs J and R, and are for set W's wallet proofs. For set A's smaller ones [we compute](../../code/short-proofs/shorter-proofs-priced/flat-bytes/one_row.out) 101 and 68 kB, if each opened column is hashed without its idle symbols. Our wallet prover leaves them in, and the block proofs [that we make](../../code/shared/keccak-block-proof/means.out) then take 103 and 69 kB, which are the sizes that we price. On set W the two block proofs [take the same time](../../code/shared/keccak-block-proof/times.out) to make and to check for a full block, and checking a block of one payment goes from 2.7 to 3.4 ms.

### What reaches the chain

A payment's *on-chain bytes* are its own, stub included, plus its share of the block proof. The design also requires a memo for each payee, which takes 1,168 bytes with ML-KEM-768. Both columns below take [measured](../../code/shared/keccak-block-proof/means.out) block proofs, but at 910 and 75 per block only the second fits its slots to the load. By our count, fitted slots would bring the first to 863 and 2,218 bytes (Appendix A).

| On-chain bytes per payment | Set W, original block proof | Set A, one-row block proof |
| --- | --- | --- |
| 910 payments per block | 870 | 767 |
| 75 per block | 2,398 | 1,571 |
| 16 per block | 8,342 | 4,735 |
| 910 per block, with the memo | 2,038 | 1,935 |
| 75 per block, with the memo | 3,566 | 2,739 |

The block proof accounts for most of the gain. A full block saves 103 bytes. Set W would recover 78 of them by switching to the one-row proof with no other change, and the packed header contributes 19.

Our [tally](../../code/shared/tachyon-sizes/tachyon_sizes.out) puts a Tachyon payment with the same two new notes at 775 bytes with 910 payments per block and at 992 with 75, not counting its transaction's header. Before memos, then, the flat design is on a par with Tachyon in full blocks and trails it as blocks empty. The comparison with memos is in Appendix A.

### What the savings rest on

The flat design's safety theorem, Theorem A of [its proofs](../systems/flat-ledger-theorems.md), carries over to set A with the one-row block proof. The wallet proof's side is Theorem 1 of [the format](../systems/flat-parameter-set.md), and the block proof's side is Theorem R of [its page](flat-block-proof.md). The theorem bounds the probability that value is created, or that a note is stolen without a forged signature, under these hypotheses:

- The challenges of wallet proofs and of block proofs come from two random oracles.
- The hash inside the circuits, TurboSHAKE256, resists collisions as well as [Bertoni et al.](https://eprint.iacr.org/2023/342) claim for it, up to $2^{240}$ work.
- The circuits of both proofs are correct, that is, their constraints express the stated checks. For the wallet's circuit this is tested (Appendix D).
- Each round of the block proof has error at most $2^{-133}$. We [compute this](../../code/short-proofs/flat-block-proof/levels.out) for the shapes priced here, with 16, 80 and 912 slots, by the lemmas of [the block proof's page](flat-block-proof.md). For the standard signer, the same output has a list for 15 sizes of block when columns are hashed without their idle symbols, as the format specifies. Any other shape needs its own computation.
- Upgrades are fixed in advance, and change only the block proof and the *types* of wallet proof, as in Lemma B(a) of [the supplement to the design's proofs](../systems/flat-ledger-theorems-details.md). A type sets a proof's circuit and parameters, including how many epoch trees it can read.
- [The ledger's standing conventions](../systems/flat-ledger-premises.md) hold, with item 19 for this set. The theorem's further clause, that honest notes cannot be frozen, needs item 12. Every block that room admits must split into lists for which the block proof has a shape, a branch must allow its prover enough nonces, and a limit on a block's bytes must leave room for the longest block proof that the rules allow. The next block is granted its mining work and every consensus rule on time, so the clause does not cover freezing by those rules.

The bound on creating value, spending twice or altering a payment reaches 1/2 at $2^{120.2}$ work. We call that 120 bits, and it is the same for set W. The bound that also covers theft, lost payments and freezing adds a term for forgeries, one for failed decryptions of memos, and two small ones. Its proof guesses the victim, so with SLH-DSA-128f and $2^{30}$ accounts the forgery term reaches 1/2 by about $2^{97}$ work (Section 9 of [the design's proofs](../systems/flat-ledger-theorems.md)). For quantum attackers we have a sketch, which gives the first bound about $2^{63}$ queries on both sets if the hash is ideal, and no figure for theft. Privacy in this format is also only sketched.

The format builds its oracles from [chains of plain, unkeyed BLAKE2b calls](plain-hash-calls.md) (its rule F9). With those modeled at the level of their cipher, the first bound is 119.2 bits against classical attackers. None of these bounds covers our prototype, which proves single payments with tags of its own (Appendix D). For the times above it derives challenges by calling BLAKE3 under public keys, and we assume that [such keyed calls](../systems/hash-modes.md) act as a random oracle.

The sizes owe a great deal to our coding theorems. Besides the two tests in the wallet proof and the multilevel theorem, the one-row block proof uses [the projected-quotient test](projected-quotient-testing.md) for its last level, and [our analysis of folded levels](folded-tower-openings.md). With both proofs analyzed at half the distance, and the same layout savings, a wallet would upload 757 kB. A payment would take 1,010 bytes on chain at 910 per block, and 4,410 at 75. Published bounds near the Johnson radius narrow the gap. On them we sketch an upload of 628 to 680 kB and, with the original block proof, 823 to 828 bytes on chain at 910 per block and about 2,600 at 75 (Appendix A).

### Three ways to go further

Each of the next three options saves more, and gives up something that set A has.

**A signer that is cheaper to check.** More than half of the wallet's circuit checks the signature. [*Our signer*](../signing/hash-signer-many-keys.md) has the shape of SPHINCS+, with our own parameters and the design's own hash. It brings the upload from 287 to 194 kB and proving from 0.54 to 0.36 s. It must be chosen when the chain starts.

With this signer the bound on theft, forgeries included, is 120 bits, for $2^{30}$ keys with up to $2^{64}$ messages each. But that figure models the signer's hash as a random function, and assumes that the circuit checks the signature correctly (Assumption R of its page). We have no quantum figure for it. Like other signers of this shape, ours is open to the fault attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). After a fault that makes one of its one-time keys sign two digests, a forgery costs $2^{37}$ tries at the median of [our simulation](../../code/signing/hash-signer-many-keys/counts/faults.out), and from $2^{15}$ to $2^{65}$ across the sample. We have no bound for other faults.

**Shorter digests.** The stub is 413 of a payment's 767 bytes, because each of its digests has 59. They are so long because our extractor rewinds the attacker. That takes about the square of the attacker's work, and the digests must resist collisions for all that time.

But the extractor can cope with a few inputs behind one digest. *Set U* allows three, and uses 40-byte digests. For a random function, two inputs with one such digest cost $2^{160}$ calls, but four cost about $2^{241}$. *Set C* allows from 10 to 40 inputs, and its digests have 29 to 31 bytes. Both sets belong to [the same format](../systems/flat-parameter-set.md) as A, and its Theorem 1 covers them. With the one-row block proof and no memo, we [compute](../../code/short-proofs/shorter-proofs-priced/flat-bytes/kept_bytes.out) these sizes, with set C's columns hashed without their idle symbols:

| Set | Upload, kB | On-chain bytes at 910 per block | At 75 per block | Bits | Bits from collision resistance alone |
| --- | --- | --- | --- | --- | --- |
| A | 288 | 767 | 1,571 | 120 | 120 |
| U | 288 | 634 | 1,438 | 119 | 88 |
| C | 268 | 553 | 1,316 | 118 | 64 |

The last two columns show the classical price. The designers of TurboSHAKE claim that it is as strong as a random oracle up to its stated security level. They exclude weaknesses that come merely from its having a short, efficient description, and properties that cannot be modeled as a single-stage game. Set A uses their claim only for collisions. Sets U and C need the *extended claim*: our assumption that the claim also covers the other problems in these proofs, such as finding several inputs with one digest, because neither exclusion applies. Once a chain admits one type of proof with short digests, every note on the chain rests on that assumption. Against quantum attackers, set U stays close to A on two of the four bounds that we use for an ideal hash, but its figure is vacuous on the least favorable of them (Appendix A).

Set C goes further. It shortens the nodes of each epoch tree, by hashing the tree under a key drawn after the epoch closes. This needs Assumption KT, in Section 3 of the format, which says that false paths in such a tree are hard to find. It also drops a part of the wallet proof that our quantum argument needs. So set C shows what A's quantum bound and narrower assumption cost: about 200 bytes per payment in a full block.

**Hidden openings.** The block prover can keep its opened columns to itself, and prove instead that it has columns that would pass. With [a short, fixed stack of such proofs](hidden-opening-block-proofs.md), [we compute](../../code/short-proofs/hidden-opening-block-proofs/shape_bits.py) that set W's block proof takes 36 kB at 910 payments and 32 kB at 75. The one-row proof takes 108 and 72 at equal coding time, whose unit costs are assumed. A payment then takes 713 and about 1,100 bytes on chain, against 792 and 1,634. The classical bound on safety stays at 120 bits, but needs collision resistance up to $2^{252}$ work and a set of parameters for every list of payments that a block has room for. The privacy theorem is not carried over (Appendix D). We have no quantum bound for any note on a chain that uses this proof.

## 3. The recursive design

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. A wallet uploads a *mergeable proof*, and a block carries one block proof, which cannot be merged again. We write the two sizes as a pair.

There are two base variants. The *128 kB variant* has proofs of 128/107 kB, and proves a payment in about 1.4 s. Its folds are analyzed by the *cube-root bound*, Lemma 4(i) of [the page on its coding step](self-verifying-proof-coding.md), which applies as long as the fraction of matching columns exceeds the cube root of the code's rate. The *81 kB variant* has proofs of 81/60 kB, and takes 0.6 s. For its folds it uses a sharper count, which follows [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) and is Lemma 5 of [the page on folded openings](folded-tower-openings.md). It also uses coding lemmas of ours, among them the polynomial-multiplier test.

We try three changes.

- **Tighter encodings** leave out what the verifier can recompute, such as a Merkle sibling that another path supplies, and trim some challenges and hash inputs (Lemmas L1 to L4 of [the page on encodings](proof-codecs-split-merge.md)). In the 81 kB variant we also use [a test on short agreement sets](small-field-agreement-sets.md).
- **A split merge** moves the work of a merge into an inner proof, which the mergeable proof then verifies (Section 2 of the page on encodings). All mergeable proofs share one shape, and that shape can then be smaller.
- **One word per symbol** is the one-row idea of Section 1, in the form of Theorem H of [its adaptation to this design](folded-row-per-level.md). In the 81 kB variant, the last level also moves to a form of the random-modulus test (Theorem L there).

The last two include the tighter encodings, and the third does not split the merge. [Our prover](../../code/short-proofs/proof-codecs-split-merge/proofs) makes proofs of these sizes, in [these times](../../code/short-proofs/proof-codecs-split-merge/proofs/times.out):

| | Mergeable proof, kB | Block proof, kB | Proving time, relative to the variant | On-chain kB per payment, at 75 per block |
| --- | --- | --- | --- | --- |
| **The 128 kB variant** | 128 | 107 | 1 | 1.8 |
| Tighter encodings | 123 | 101 | 1.01–1.03 | 1.7 |
| Split merge | 114 | 99 | 1.03–1.05; merges 1.24 | 1.7 |
| One word per symbol | 94 | 75 | 1.07–1.08 | 1.4 |
| **The 81 kB variant** | 81 | 60 | 1 | 1.1 |
| Tighter encodings | 80 | 57 | 0.98–1.01 | 1.1 |
| One word per symbol | 70 | 49 | 1.01–1.03 | 1.0 |

The new sizes are in the *short encoding*, padded to a fixed length. A verifier first expands it to the *long form*, which omits nothing. In that form the 123/101 kB proofs take 129/122 kB, more than where we began, and the 70/49 kB proofs take 73/59. The short encoding applies only to block proofs and to proofs released to strangers, and proofs handed on before that stay in the long form.

The unchanged 81 kB variant has a smaller mergeable proof and block proof than every row above it, in about half the time.

A split merge takes 18 circuits in place of 16. The two new ones do not hide their witnesses, so their proofs must stay with the prover.

The last column adds a payment's share of the block proof to its 352 bytes, without a memo. Such a payment makes a third new note, which returns unused fee. At that load we count 1.18 kB for a Tachyon payment with three new notes, a little above the rows of the 81 kB variant, and 0.99 kB with two. Memos can outweigh every difference in that column. Paying a *scanning wallet*, which keeps no state and tries to decrypt every payment, adds 1.9 kB with ML-KEM-1024.

### What these sizes rest on

All proofs in the table use parameters chosen for an error of $2^{-132}$ in each round. With keyed BLAKE3 calls once again treated as a random oracle, this bounds any one proof. As with the base variants, recursion relies on [assumed extraction](../../07-recursion.md) and on correct circuits, which here is a hypothesis about the changed ones.

The pages linked above extend [our hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) to every one of these changes. For the split merge the extension leaves out its Theorems 11 to 13. Its unmasked inner proof must be salted, and that step's running time and failures are controlled only for an ideal hash. For the 128 kB variant, the extension goes via Proposition B of [its coding-step page](self-verifying-proof-coding.md). What the analysis requires of the circuits is thereby turned into hypotheses on the modified circuits, which must be checked again for them (Appendix B).

Padding has a price in Theorem 11(d) of that analysis. Take seeded provers with salted retries, such as ours, and let the secret string behind their seeds repeat. Each padded block proof then adds up to about 1% to each of the theorem's two failure terms. Their sum reaches 1 after [about 60 to 140](../../code/short-proofs/proof-codecs-split-merge/limits.out) block proofs, depending on the row, and the bound then says nothing. Retries that change only the range of nonces avoid this term (Section 1 of [the page on encodings](proof-codecs-split-merge.md)).

With one word per symbol, the new rounds owe their 132 bits to Theorem H, and in the 81 kB variant also to Theorem L. Applied to the same rounds, whose multipliers lie in the 64-bit field, the published bounds above and the cube-root bound give at best 41 to 48 bits. The bound of [Chiesa, Weissenberg, Yogev and Zheng](https://arxiv.org/abs/2611.15128) for multipliers of degree one gives the rounds of Theorem H 40 to 56 (Section 4 of [the page on one word per symbol](folded-row-per-level.md)). These are weaker guarantees for the same protocol.

Two other pages shorten the block proof much more, to [29 kB](commit-first-block-proof.md) and to [15 kB](recursive-backend-block-proof.md), where Tachyon's takes 17.7 kB. They rest on the projected-quotient test and on further heuristic steps, and [take](short-hash-proofs.md) 3.0 and 7.7 s on one core, where the 81 kB variant's block proof takes 0.60. Both are for the unchanged circuits of the 81 kB variant. Appendix B has the exact sizes for the table above, and on-chain bytes that include the 29 kB proof.

## Appendix A. The flat design in more detail

### Uploads, by signer and by age

We compute these uploads with the format's scripts for [the random-modulus proof](../../code/systems/flat-parameter-set/uploads.py) and for [the older one](../../code/systems/flat-parameter-set/multiplier_baseline.py). The first row is measured. [Our prototype's proofs](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) on set A come out slightly under the count: 263, 287 and 333 kB with the standard signer, and 163, 194 and 248 with ours.

| Upload in years 10, 20 and 40, kB | Standard signer | Our signer |
| --- | --- | --- |
| Set W | 334, 366, 430 | |
| Set W with the layout savings | 309, 335, 382 | 188, 220, 285 |
| Sets A and U | 265, 288, 335 | 164, 195, 249 |
| Set U, with keyed epoch trees from the start | 257, 273, 305 | 154, 175, 218 |
| Set C | 254, 268, 296 | 150, 169, 206 |

Keyed epoch trees need Assumption KT and a third random oracle, which draws their keys.

Other standard signers also shorten the proof. With SLH-DSA-128s, set A uploads 215 kB in year 20, but that set's signatures take [about 20 times as long](../../code/shared/slh-signer/run.out) to make on the *device*, the hardware wallet that holds the seed.

ML-DSA does better even than our signer. We compute uploads of 168 to 179 kB for ML-DSA-44, 180 to 191 for ML-DSA-65 and 181 to 192 for ML-DSA-87. These figures take the layout of S6 in [the supplement to the flat design's proofs](../systems/flat-ledger-theorems-details.md), which [a program lays out](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.out) on that page's grid, and the upper ends allow it one more block of constraints. An emulated device that hashes the expanded key [signs](../../code/signing/stock-mldsa-proof/device/run.out) with ML-DSA-87 in 45 to 76 million cycles on average, depending on its checks for faults. Since an ML-DSA signer may give up, it also needs Theorem K4 of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md), which proves safety for such signers under its rules for the device and the host. The bounds on theft and freezing, and what that page gives for restoring a wallet and for privacy, also need Assumption (tables) of S6, that a type's tables are the equations stated there.

### On-chain bytes

The figures of Section 2 fit the one-row proof's slots to the load. When the load varies from block to block, some slots go empty. The middle figure of each cell below estimates the cost of that, for blocks of a few hundred to a thousand payments. The memo adds 1,168 bytes to every figure.

| Bytes per payment: at 910 per block, at a varying load, and at 75 | Original block proof | One-row block proof |
| --- | --- | --- |
| Set W | 870; 949; 2,398 | 792; 836; 1,634 |
| Set W with the layout savings | 846; 923; 2,364 | 770; 814; 1,602 |
| Set A | 837; 911; 2,290 | 767; 809; 1,571 |
| Set U | 704; 778; 2,157 | 634; 676; 1,438 |
| Set C | 621; 691; 1,995 | 553; 593; 1,316 |

The 870 and 2,398 are measured, and [a script](../../code/short-proofs/shorter-proofs-priced/flat-bytes/kept_bytes.py) gives the rest. It takes the measured one-row proof for sets A and U, and counts the others on [shapes](../../code/short-proofs/shorter-proofs-priced/flat-bytes/one_row_entries.txt) whose every round meets the set's error. Its counts take columns without idle symbols.

The second and third rows isolate the random-modulus test: it takes 14% off the upload, but at most about 1% off the chain in a full block. The first column does not fit its slots to the load. If it did, set W would take 863, 934 and 2,218 bytes (Section 4 of [the block proof's page](flat-block-proof.md)). At 75 payments per block, both provers spend three times their usual time on encoding, for a longer code. Without that, set W's one-row proof takes 83 kB in place of 72.

### Without our coding theorems

The table shows what each analysis of the wallet proof allows, with the layout savings and the standard signer. The two middle analyses work near the Johnson radius, where the fraction of matching columns is about the square root of the code's rate. They are called (j) and (j′) in Lemma S16.1 of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md), and our sizing of the wallet proof for them is a sketch. [One script](../../code/short-proofs/shorter-proofs-priced/flat-bytes/six_rounds.py) computes the first three rows, and the two figures without the layout savings below.

| Analysis of the wallet proof | Upload, kB | On-chain bytes at 910 per block | At 75 per block |
| --- | --- | --- | --- |
| Half the distance, for the block proof too | 757 | 1,010 | 4,410 |
| Johnson radius, by [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) | 680 | 828 | 2,600 |
| Johnson radius, by Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) | 628 | 823 | 2,570 |
| Polynomial-multiplier test | 335 | 846 | 2,364 |
| Random-modulus test | 288 | 837 | 2,290 |

The last four rows use the original block proof. Our two tests add a seventh round, and so one more digest, which is why they take slightly more room than the Johnson rows in a full block. Without the layout savings, the first two rows upload 815 and 734 kB.

### Bounds

Each entry below is $\log_2$ of the classical work, or of the number of quantum queries, at which our bound on an attacker's success reaches the probability in the heading. The terms for the signer and for the memos' KEM are left aside, so these are not figures for theft, lost payments or freezing (Section 4 of [the format](../systems/flat-parameter-set.md)). The hypotheses are those of Section 2, with the extended claim for sets U and C. Set C also needs Assumption KT and its third oracle, and sizes the block proof for an error of $2^{-128}$. The format's scripts compute the [classical](../../code/systems/flat-parameter-set/classical_cells.py) and [quantum](../../code/systems/flat-parameter-set/quantum_cells.py) figures.

| Set | Classical, 1/2 | Classical, $2^{-20}$ | Quantum, 1/2 | Quantum, $2^{-20}$ |
| --- | --- | --- | --- | --- |
| W | 120.2 | 106.4 | 63.3 | 44.3 |
| A | 120.2 | 106.9 | 63.5 | 44.3 |
| U | 119.4 | 106.8 | vacuous | vacuous |
| C | 118.0 | 106.4 | none | none |

The classical figures use the extractor of Theorem 2 in [the ledger theorem](../systems/ledger-theorem-no-oracle.md). The finer one of Theorem 5 in [its supplement](../systems/ledger-theorem-extractor.md) raises the first column to 122.1, 121.3 and 120.3 for sets A, U and C, if the proof's Merkle nodes resist collisions up to $2^{248}$ work. On plain hash calls, set A's classical figures are 119.2 and 104.9.

The quantum figures come from a sketch built on Theorem E of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md). They use estimates of the honest parties' work, which leave out mining and wallets' scans. Counting those [can lower the figures or make them vacuous](../quantum-proofs/flat-ledger-quantum-variants.md). The figures also treat the hash as ideal, and take the least favorable of four bounds for an ideal hash (S20 of the page on set W). That choice is what leaves set U with nothing. Two of the four, among them [our collapsing bound for sponges](../quantum-proofs/sponge-collapsing-bound.md), count the reduction's stages separately. On the worse of those set U gets 63.6 and 53.0, against 63.7 and 53.2 for set A.

### Times

The [wallet's and the relay's times](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) are medians on one core of a Xeon Platinum 8488C, with keyed BLAKE3. A wallet's time includes its own check of the proof and the expected grinding. A relay's includes hashing the tops. The [block prover's and the validator's](../../code/shared/keccak-block-proof/times.out) are from the same machine, with the original block proof on set W and the one-row proof on set A. The times leave out fetching paths and updating the ledger's state.

| | Set W | Set A | Set A, our signer |
| --- | --- | --- | --- |
| Wallet proof, s | 0.53 | 0.54 | 0.36 |
| Wallet's memory, MB | 297 | 349 | 242 |
| A relay's check of one wallet proof, ms | 5.6 | 5.8 | 3.9 |
| Block prover, ms per payment at 910 per block | 38 | 36 | 28 |
| Validator, ms per payment at 910 per block | 0.33 | 0.46 | 0.37 |
| Validator, ms per payment at 75 per block | 0.38 | 0.53 | 0.44 |
| [Signing on an emulated device](../signing/hash-signer-many-keys.md), million cycles | about 1,900 | about 1,900 | 933 |
| Signature, kB | 17 | 17 | 18 |

Full tables of tops add 3% to set A's proving time and 5 ms to a relay's check. On chains of plain BLAKE2b calls a wallet takes about 60 ms longer, most of it in grinding, and full tables add 11 ms to the check.

The cycle counts are for computing each signature twice, as a check for faults. The standard signer here uses SHAKE. With SHA-2 it needs [327 million cycles](../../code/shared/slh-signer/run.out), or [345 within a wallet's firmware](../../code/shared/slh-signer/wallet_run.out), and the upload is the same. With the design's basic parameters, that signer [adds](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 25 to 40 ms to a wallet's proof.

### Beside Tachyon

Our payment makes two new notes, since its change travels in the note that pays the fee. So we compare it with a Tachyon payment that makes two, and give both sides the same kind of memo. Tachyon's figures are [our counts](../../code/shared/tachyon-sizes).

| On-chain bytes per payment | Set A at 910 per block | Tachyon at 910 | Set A at 75 | Tachyon at 75 |
| --- | --- | --- | --- | --- |
| No memo | 767 | 775 | 1,571 | 992 |
| A 58-byte memo, between wallets that already share a secret | 825 | 833 | 1,629 | 1,050 |
| A memo with an ML-KEM-768 ciphertext | 1,935 | 1,943 | 2,739 | 2,160 |

A third new note adds about 200 bytes to Tachyon's figures, and with one input its first row is 583 and 800. A third input or a second payee moves our payment to the next size, with four inputs and three payees. That takes 4.6 kB with ML-KEM-768 or 6 kB with ML-KEM-1024, most of it in the three required memos (counted for the parameters in Section 7 of [the flat design's proofs](../systems/flat-ledger-theorems.md)). Tachyon's grows by one action, to 1.0 or 1.2 kB without any ciphertext.

The designs differ in which row they need. The flat design's theorems require the last. The middle row needs [a stateful wallet](../wallets/file-keeping-wallet.md), one that relies on its files. The row simply adds that wallet's memo, and leaves out the state that it posts on chain. Our theorems for it are weaker and classical, and do not cover set A. With the original block proof, set A's middle row would be 895 and 2,348 bytes.

Tachyon's memos are optional and stateful. If up to one payment in five is a first contact, which [adds 1,165 bytes](../../code/systems/flat-ledger-memos/prices.out) to the 58, it takes 833 to 1,066 bytes at 910 per block and 1,050 to 1,283 at 75. With three new notes these become 1,025 to 1,258 and 1,242 to 1,475. So with each design using its own memos, set A takes about twice Tachyon's bytes in full blocks, and 2.1 to 2.6 times at 75. Below about ten payments per block it takes more room than even an unmerged Tachyon payment with the same memo, at about 8.2 kB.

Tachyon also moves less data to make a block. Its wallets upload about 7 kB each, or 6.4 MB for 910 payments, while our block prover collects 0.26 GB of wallet proofs. And Tachyon's merging can be done off the miner's path, while our block prover's 33 core-seconds lie on it.

### Further options

Three more options are worked out in [the format's supplement](../systems/flat-parameter-set-joins.md):

| Option | Gain | Price |
| --- | --- | --- |
| Epochs twice as long, from the start (Section 2 there) | 22 kB of upload, or 30 with our signer | A payment that is sent but never mined can be linked to a later spend of its inputs for 32 days on average, in place of 18. Validators hold up to 4.1 GB of nullifiers, in place of 2.2 |
| 61-byte commitments, from the start (Section 5) | 1.9 bits at probability 1/2 | 2 bytes per payment, and collision resistance up to $2^{244}$ work |
| A *tape* for the signature's hash chains, on which long chains borrow steps from short ones (Section 1) | 22 kB of upload, [measured](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) | Wallets and relays [take no longer](../../code/quantum-proofs/chained-blake2b-oracles/bench.out). An honest signature misfits with probability [about $2^{-200}$](../../code/short-proofs/shorter-proofs-priced/signature-tape), if the signer's hash is modeled as random. That notes are not frozen, that a wallet can be restored, and privacy then rest on this model too (Lemma 6 there) |

## Appendix B. The recursive design in more detail

### Exact sizes

In the short encoding, a proof's length depends on which columns are opened, and it could help an observer to link two copies of the proof. So we pad to a length that about 99% of proofs fit, and make the others again. Only block proofs, and proofs released to strangers, are padded and retried in this way. A proving step gives up after eight tries, and for one proof and uniform challenges all eight overflow with probability between $2^{-68}$ and $2^{-48}$. Section 1 of [the page on encodings](proof-codecs-split-merge.md) has the figures for many proofs. So if earlier steps had to fit too, each would gain a new way to fail. That is why proofs handed on before their release stay in the long form, at 129 or 82 kB with the tighter encodings.

Scripts compute the new sizes for [the encodings](../../code/short-proofs/proof-codecs-split-merge/wire.out) and for [one word per symbol](../../code/short-proofs/folded-row-per-level/wire.out).

| | Mergeable proof/block proof, kB | In the long form |
| --- | --- | --- |
| **The 128 kB variant** | 127.9/107.5 | 127.9/107.5 |
| Tighter encodings | 122.95/100.75 | 129.4/121.8 |
| Split merge | 114.45/99.1 | 121.5/119.9 |
| One word per symbol | 94.05/74.9 | 98.7/94.3 |
| **The 81 kB variant** | 80.9/59.8 | 80.9/59.8 |
| Tighter encodings | 79.5/57.4 | 82.4/67.2 |
| One word per symbol | 70.0/48.8 | 73.4/59.3 |

In the 81 kB variant, the one-word row improves on the tighter encodings by 12% for the mergeable proof and 15% for the block proof. Most of that comes from handing down one word, since we compute 72.05/51.45 kB if the last level keeps the polynomial-multiplier test. The random-modulus test gives the rest. With neither test, and the last row sent in the clear, the proofs take 77.95/57.1 kB.

With an error of $2^{-132}$ per round, the bound for one proof reaches $2^{-20}$ just under $2^{112}$ queries, as it does for the base variants. Settling for $2^{-128}$ would lower that by four bits. We compute that it would save 1.4 to 5.2 kB, depending on the proof (Section 3 of [the page on encodings](proof-codecs-split-merge.md)).

Hiding and shortness are needed only in the proof that leaves a wallet. The *thin registry*, described in Section 2 of the encodings page, runs all the work as fast proofs without masking, then closes with one masked proof that does nothing but verify the final unmasked one. The unmasked proofs must be guarded like keys and salted, and the release must keep a fixed deadline, as that page explains. Every hand-off, such as to or from a hired prover or a sync service, needs such a masked step too. With true randomness, and under the hypotheses of our hiding analysis on circuits and provers, the released bytes hide the witness for any hash, but the inner steps' timing and failures are controlled only for an ideal one. Theorems 11 to 13 of our hiding analysis do not cover this option, nor do the results on simulated proofs in [the page on twin circuits](../recursion/proof-cycle-twins.md). By [our calculation](../../code/short-proofs/proof-codecs-split-merge/wire.out), this cuts 10 to 21 kB from the mergeable proof, if its circuits, which we have not laid out, fit their tables. The extra proof, though, comes at the moment the user is waiting, and if the split merge may take the same wait, the thin registry's advantage over it in the 128 kB variant shrinks to roughly 4 kB.

### On-chain bytes of the recursive design

The chain keeps a payment's 352 bytes and its share of the block proof. The table adds the two, without a memo and with one proof per block. It starts at 500 payments per block, where the design's relay rules stop honest blocks, and takes the new proofs in the short encoding.

| | Block proof, kB | Bytes per payment at 500 per block | At 75 | At 16 |
| --- | --- | --- | --- | --- |
| **The 128 kB variant** | 107.5 | 567 | 1,785 | 7,070 |
| Tighter encodings | 100.75 | 554 | 1,695 | 6,649 |
| **The 81 kB variant** | 59.8 | 472 | 1,150 | 4,092 |
| One word per symbol | 48.8 | 450 | 1,003 | 3,402 |
| The slower [29 kB block proof](commit-first-block-proof.md) | 28.8 | 410 | 735 | 2,150 |
| **Tachyon**, by [our count](../../code/shared/tachyon-sizes/tachyon_sizes.out) | 17.7 | 983 | 1,184 | 2,059 |

Our payment is about 600 bytes smaller than Tachyon's, and our block proof is much larger, so the load decides which takes less room. The 48.8 kB proof has 31.1 kB to make up, and [draws level](../../code/shared/tachyon-sizes/crossings.out) at 53 payments per block. The 100.75 kB proof needs 140. Against a Tachyon payment with two new notes, these become 77 and 206.

With a memo, a payment takes 2,272 bytes in place of 352 if it goes to a scanning wallet. One word per symbol then saves the 81 kB variant only 1% at 500 payments per block, and 5% at 75. A repeat payment between [stateful wallets](../wallets/file-keeping-wallet.md) takes 444 bytes, apart from the state that they post on chain.

### What changing the circuits costs

Every option here, even the tighter encodings, changes the circuits or their shapes, and so the verification key. On a running chain, the proofs that wallets have cached and those waiting to be merged would become invalid. The Lean results that are tied to the original circuits do not cover the new ones, and the conditions for hiding must be checked again for them.

A cheaper signature does not help, unlike in the flat design. All mergeable proofs share one shape. The merge of two children fills it, or after a split merge [two circuits that check no signature](../../code/short-proofs/proof-codecs-split-merge/proofs/circuits.out), so a smaller signer alone takes nothing off the proof.

## Appendix C. What Lean checks

Lean proves round-by-round bounds for the three coding steps behind these savings, to the extent that the list gives. It treats each step as an interactive protocol, in which the verifier reads the committed table directly and draws each challenge uniformly from the allowed values.

- **The random-modulus test.** The remainder singles out at most one candidate for the rows (`RandModGeneral.long_sample_names`), and one later message tests both the rows and the claim about them (`RandModGeneral.compiled_knowledge`). The second theorem assumes a sound inner protocol for that claim. It is instantiated only on toy relations, and not on the payment's circuit. The proofs are in [the test's folder](../../lean/short-proofs/random-modulus-rows).
- **The one-row block proof.** The same folder proves Lemmas 2 and 3 of [that proof's page](flat-block-proof.md), for an inner level (`inner_level_sound`) and for the last. There `last_names` shows that the samples single out one candidate, and `last_level_test` goes on from that. Any number of such levels join into one sound protocol (`tower_sound`). The folder does not cover the reduction of the constraints to one claim about the table. It also checks the errors of the 66 inner and 45 last levels of the 45 shapes listed on that page (`levels_hold`, `last_levels_hold`). The shapes that Section 2 prices for set A with the standard signer are not among them, and their errors come from a program alone.
- **One word per symbol.** [Lean proves](../../lean/short-proofs/folded-row-per-level) the step that hands down one word (`folded_step_sound`) and, in the random-modulus folder, the test of the last level (`ClaimLayer.fold_weights_extract`). It checks both steps' errors at our parameters (`rowsH_hold`, `rowsL_hold`), and joins the soundness of the two steps in one theorem (`HL`). The folds before these steps, and the sizes of their lists of candidates, are outside it.

These theorems say nothing about hash functions, Merkle trees, the designs' circuits, running times or quantum attackers. The passage from them to a bound for a whole proof, or for the ledger, is argued on the pages that Sections 2 and 3 link.

## Appendix D. Hidden openings, and the flat design's prototype

### The ledger's bound with hidden openings

With hidden openings, the block proof's per-round error is $2^{-132}$, while the one-row proof on set W has a per-round error of $2^{-134}$. Because over half of the block proof consists of the stack's final proof, the load hardly changes its size. Counting the memo, a payment on set W writes 4% fewer bytes to the chain when a block holds 910 payments, and 19% fewer when it holds 75.

Theorem K of [the page on hidden openings](hidden-opening-block-proofs.md) extracts the wallet proofs from the block prover's oracle queries, without rewinding. But its analysis does rewind, to turn a failed extraction into a collision. That is why its 64-byte digests must resist collisions up to $2^{252}$ work, close to the generic $2^{256}$. The $2^{240}$ that is enough for the one-row proof would give only 114 bits here.

Corollary (the ledger with K) of that page carries over the ledger's theorems on extraction, safety and restoring a wallet, though not the one on privacy, for classical attackers and for parameters that meet its Condition (layout), if every list that a block has room for fits one set of them, and a limit on a block's bytes leaves room for the longest proof that a set allows. It speaks of the protocol as written, and an implementation needs a mechanical check that its circuits have exactly the protocol's equations. With the corollary, [we compute](../../code/short-proofs/hidden-opening-block-proofs/digits.py) that set W keeps its 120.2 bits at the generic cost of collisions, and has 106.3 at probability $2^{-20}$ in place of 106.4. These figures count every step of the reduction as a query. The extractor also tests each logged query, and if a test cost a whole hash call they would be 119.7 and 105.4. Even at the generic cost of collisions, Theorem K gives only 121.8 bits, a little short of the 122.1 that the finer extractor of Appendix A gives set A. The same page compares the protocol with two for which the random-oracle heuristic has known counterexamples.

### What the prototype covers

[The prototype](../../code/short-proofs/shorter-proofs-priced/payment-build) of the 287 kB proof proves single payments, with tags of its own and a given anchor, so our bounds are for the format as written and not for the program (Section 1 of [the format](../systems/flat-parameter-set.md)). Our evidence that the wallet's circuit is correct comes from tests. For instance, it agrees with a Python model of our own signers and the epoch trees on [2,385 valid and invalid cases](../../code/short-proofs/shorter-proofs-priced/payment-build/model.out). In both designs the errors of the Reed–Solomon tests are computed from the theorems.

### Where an implementation must take care

**Check the tops.** In the flat design everyone keeps a copy of the table of tops, and a statement names it only by its digest. A validator whose copy is corrupt can accept false payments, unless it checks the copy against that digest. A prover that retries on a corrupt copy can use the same masks under different challenges, and so reveal its witness. That is why it rehashes the table for every proof (rule F3 of [the format](../systems/flat-parameter-set.md)).

**Count a block's actual bytes.** Each round of the flat design's new block proofs carries a proof-of-work nonce, in a code of variable length. At no extra work, a malicious prover can start its searches at large nonces, and so lengthen the proof by up to 64 bytes per round. On a full block of set W, [we estimate](flat-block-proof.md) the longest proof at 145 kB, against a mean of 108. So the limit on a block's size cannot assume the honest length.

**Keep the recursive options from leaking.** A prover on seeded randomness can reuse its masks under two settings of an option, unless the verification key binds that option. Network software must refuse the unmasked inner proofs. And timing can link two copies of a proof, as length can.
