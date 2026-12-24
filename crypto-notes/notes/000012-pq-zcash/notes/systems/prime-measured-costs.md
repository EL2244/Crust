# What the prime design costs in a prototype

[The prime design](prime-design.md) keeps the layout of [Tachyon](../../01-tachyon.md), and checks sums and signatures inside hash-based proofs that anyone can merge. (The name is the prime mark, as in $x'$.) What would it cost to run? We measure it on [a prototype prover](../../code/systems/prime-measured-costs/README.md).

A proof is made in *recursive steps*, each of which proves one fixed circuit and can verify earlier proofs. A step takes about 0.8 s, so most of the proving time can be found by counting steps. A payment from new *notes*, or hidden coins, fits in one step, and a ten-year-old note takes twelve.

Proving turns out to be the smaller cost of an old note. The wallet must show that the note went unspent in every *epoch* (4,096 blocks, or 3.6 days) since its creation, and it finds that evidence by sorting what those epochs published. On a chain with ten payments per second, a payment from a three-month-old note takes 1.7 s to prove, after 23 GB of reading and 27 s of sorting.

On chain the proof takes 107 kB, against 17.7 kB for Tachyon, but the rest of a payment, memo aside, is about half as large. With equal memos, the two break even when about 200 payments share a proof.

## The prototype

The prototype has the design's 13 circuits, one of which is a null circuit that stands for an absent proof. Its parameters follow the cube-root bound, Lemma 4(i) of [the coding analysis](../short-proofs/self-verifying-proof-coding.md), and it hashes with [plain, unkeyed BLAKE3 calls](hash-modes.md). The circuits check [the design's 29 kB signature](../signing/recursive-hash-signer.md).

Most times come from a toy chain, with a simplified transaction identifier and validator, on which the trees of old epochs consist only of the paths that are read. [A full ledger](../../code/systems/prime-design-rules/) runs the same circuits on whole transactions, and [takes about as long](../../code/systems/prime-design-rules/real-times.out).

Each reported time is a median over runs on one core of a Xeon 8375C, with the process already warm. Unless a time is marked as coming from [a build without GFNI](../../code/systems/prime-measured-costs/rows/times-no-gfni.out) and the wide carry-less multiply, it comes from [a build using AVX-512 and GFNI](../../code/systems/prime-measured-costs/rows/times.out). Both of the missing features speed up arithmetic in binary fields, and without them the prover falls back to its AVX2 kernels. The times for epoch trees and for the validator's work outside proofs come from a single build, which needs AVX-512.

## Steps

A prover ends with a *release*, a step that masks its witness so that the proof can be handed to strangers. The steps before it are *inner* steps. A released proof takes 128 kB and can be merged with others. It is finally turned into a *block proof* of 107 kB, which cannot be merged again.

| | Time | Without GFNI |
| --- | --- | --- |
| Inner step | 0.8 s | 1.4 s |
| Inner step that adds long lists | 1.0 s | 1.8 s |
| Release | 0.8 s | 1.3 s |
| Block proof | 0.4 s | 0.7 s |
| Verifying a released proof | 17 ms | 20 ms |
| Verifying a block proof | 18 ms | 28 ms |

The prover needs 0.66 GiB of memory. It starts in 3.9 s from 389 MiB of stored constraint matrices, or in 9 s if it lays them out afresh. The prototype's verifier evaluates a compiled form of the same matrices and shares this start. The validator's memory, given below, does not count them. A release draws its masks from a pseudorandom generator, so its hiding is at best computational.

## Payments

A note's *nullifier*, which marks it as spent, changes with each epoch. When an epoch closes, validators sort its published values into a Merkle tree, the *epoch tree*. A path to the two values on either side of a nullifier then shows that the nullifier is absent. Spending an old note takes one such path for every closed epoch of its life, and one more to its commitment.

The release circuit has room for a whole small payment: four *actions* (spends or outputs), one signature, and 18 epochs of paths for each of two inputs. An older note first goes through *sync* steps, which check 98 epochs each. So a note aged 26 epochs, or three months, adds one step. A note aged 1,027 epochs, or ten years, adds eleven.

The release can verify only one earlier proof. Two notes, each a year old, therefore take six steps: two to sync each note, one to combine them, and the release. Two inputs over 18 epochs old take at least four steps, if neither has been synced in this epoch.

The table gives the [step counts](../../code/systems/prime-measured-costs/rows/steps.out) and times for ages that we chose. A payment has two inputs, a payee and change, unless a row says otherwise. The times leave out starting the prover, signing, finding the paths, and verifying earlier proofs outside the circuit.

| Payment | Steps | Time | Without GFNI |
| --- | --- | --- | --- |
| New notes, from this epoch | 1 | 0.8 s | 1.4 s |
| Notes aged 2 and 26 epochs | 2 | 1.7 s | 2.9 s |
| The same, with a third input aged 2 epochs | 3 | 2.4 s | 4.4 s |
| Notes aged 2 and 26 epochs, with five outputs | 3 | 2.3 s | 4.4 s |
| Notes aged one year (103 epochs) | 6 | 5.0 s | 8.6 s |
| The same, already synced to this epoch | 2 | 1.6 s | 3.1 s |
| One note, aged ten years | 12 | 10 s | 16 s |

Every payment also makes a note of *fee change*, the unspent part of its fee, which costs no action.

**The wait after approval.** In Tachyon, [all proving can precede the user's approval](../../goals.md#r6). Here the release checks the signature, so it has to wait for the signing device. [We estimate](recursive-design.md) 6–9 s for the 29 kB signature on an emulated Cortex-M4, and so [6–10 s](../../code/systems/prime-measured-costs/loads.out) from approval to a finished proof, plus the time on the cable. A quorum of $t$ signers takes from $t$ to $t+2$ steps, or $t+4$ for 16 to 511 actions.

**Large payments.** Most of a large payment can be proved before approval. With one signer, [what remains](../../code/systems/prime-design-rules/steps.out) is one step for up to 15 actions, and five steps, or 4.1 s, for up to 511. The maximum of 4,095 actions, on new notes, takes 1,312 steps (17 minutes) before approval and twelve (10 s) after, in 0.9 GiB of memory.

## Old notes

The paths are small, at 1 kB per note and epoch. The expense lies in finding them. At ten payments per second an epoch publishes 27.6 million values, or 0.9 GB. The wallet reads them, and [rebuilds the tree](../../code/systems/prime-measured-costs/native/times.out) in 1.0 s and 0.84 GiB of memory, with a radix sort and vectorized hashing. That rises to 1.5 s if an attacker has ground all the values to share their first 20 bits. A comparison sort with single hash calls takes 7.5 s. Blocks filled to 2 MB can publish 4.8 times as many values, or 4.3 GB per epoch, whose tree [we estimate](../../code/systems/prime-measured-costs/loads.out) to need 4.1 GiB.

At 1.0 s a tree, the sorting [comes to](../../code/systems/prime-measured-costs/loads.out) 27 s for three months and 17 minutes for ten years, against 10 s to prove the ten-year payment. On a link slower than about 7 Gbit/s the reading takes longer still. That counts the values alone, as a peer could serve them: the blocks that hold them take [2.2 GB per epoch](../../code/systems/prime-measured-costs/bytes.out), even without memos. The work serves all of the wallet's notes, and is done once unless the wallet loses the paths that it keeps.

A server could supply the paths instead. It would hold 0.9 TB after ten years, and it would see the note's commitment and nullifiers, or at least their prefixes.

The design also allows a *sync service*, which holds no keys and proves for the wallet that a list of nullifiers is absent. This spares the wallet those paths. For a year-old note, though, it saves no proving: tying the service's proofs to the note takes the wallet five steps (4.1 s), where syncing alone takes two (1.9 s). The service spends three steps of its own.

## Bytes

On chain, a payment has a *body*, which holds its nullifiers, commitments and other public fields. It also has a share of a *stamp*, which is a block proof with a digest of the values that it covers. One stamp covers up to 910 four-action payments. [We compute](../../code/systems/prime-measured-costs/bytes.py) our column from the measured length of the block proof, and Tachyon's from [its proof sizes and wire format](../../code/shared/tachyon-sizes/README.md). On both sides a payment has no memo and makes three notes, for the payee, the change and the fee change.

| | Prime design | Tachyon |
| --- | --- | --- |
| Body | 467 bytes | 915 bytes |
| Stamp of a merged block | 107,529 bytes | 17,827 bytes |
| Per payment, unmerged | 107,996 bytes | 7,190 bytes |
| Per payment, 10 to a stamp | 11,249 bytes | 2,726 bytes |
| Per payment, 75 to a stamp | 1,932 bytes | 1,184 bytes |
| Per payment, 910 to a stamp | 617 bytes | 967 bytes |
| Unmerged payments in a 2 MB block | 18 | 278 |

The merged rows include the 32-byte identifier that each stripped payment adds to its stamp. Both columns count the bundle alone, and our transaction has 22 more bytes around it.

Our body carries no signatures or value commitments, and is about 450 bytes shorter. Our stamp is about 90 kB longer. So it takes [about 200 payments](../../code/systems/prime-design/figures.out) to repay the stamp, which is 2.7 per second if each block has one stamp. If both sides fold the change into the fee note (option 4 of [the design](prime-design.md)), the bodies take 371 and 723 bytes, and the count is 255. If only Tachyon does, it is 351.

Memos can undo that saving. A *scanning wallet*, which tries to decrypt every payment, needs a KEM ciphertext in each. With 140 bytes for the rest of the memo, that takes the body to 2,175 bytes with ML-KEM-1024, or 1,375 with ML-KEM-512. It then never breaks even with a Tachyon payment that carries no such ciphertext.

A wallet uploads a mergeable proof of 127,859 bytes, with a 32-byte digest for each payment that it covers. That is about 18 times a Tachyon wallet's whole upload of 7.2 kB for three new notes.

[A transparent input](prime-transparent-spec.md), which spends a public coin, keeps its key and signature on chain. With 81 bytes for its other fields, it takes 17.2 kB with SLH-DSA-128f, or 3.8–7.3 kB with ML-DSA.

## Merging and validating

Merging two proofs takes two steps, or 1.6 s, if together they cover at most 128 payments. A larger merge takes three, or 2.8 s, plus one for each proof that must first be moved to a newer state of the chain. Wider circuits verify up to 32 proofs at once, and take 910 separate payments to a block proof in 38 steps. These take 42 s (117 s without GFNI) and 1.7 GiB, and verifying the 910 inputs adds 16 s.

From such times [we compute](../../code/systems/prime-measured-costs/loads.py) the load of one epoch, which lasts 307,200 s, at ten payments per second. The figures assume fully merged blocks, and leave out the hashing of transaction identifiers. Each row is the load on one node that does the whole job and handles each payment once.

| Job | Core-seconds per epoch | Without GFNI | Data |
| --- | --- | --- | --- |
| Validating blocks | 114 | 169 | 1.77 GB held: the values of the last two epochs |
| Verifying every upload to the mempool | 53,000 | 60,000 | 393 GB received |
| Merging every payment | 196,000 (55 core-hours) | 456,000 | |

The third row assumes full stamps of 910, and includes the second, since a merger verifies its inputs. It comes to 0.64 of a core (1.5 without GFNI) for each miner that merges alone.

By these figures, following the chain is cheap, and almost all the work falls before a block is made. Most of the validator's time goes on some 5,800 stamps, as blocks come at random times and average 1.42 stamps each. Beyond the stamps, the validator spends [1.5 s on the epoch tree, and 5.0 s](../../code/systems/prime-measured-costs/native/times.out) hashing bodies and searching for repeated values. The window and its index use 2.3 GB between them, while the preceding epoch, at another 0.9 GB, is retained for 100 more blocks (U1 of [the ledger rules](prime-design-rules.md)). The same rule keeps mergeable proofs for 100 blocks, which is [9.6 GB](../../code/systems/prime-measured-costs/bytes.out) for a node that received each payment singly.

## Beside the recursive design

[The recursive design](recursive-design.md) uses the same 128 kB proofs, with a layout of its own. An old note's paths go into a separate *history proof*, which one step verifies, so the number of steps does not grow with age within that proof's fixed size, which is four notes of nearly 40 years each. [Its times](../../code/systems/build-timings/cube-root.out) are from a newer processor, a Xeon 8488C, on which [our step takes](../../code/systems/prime-design-rules/real-times.out) 0.75 s. They are for keyed hash calls, which [take as long to prove](../../code/short-proofs/plain-hash-calls/prover/times.out) as plain ones. [A script](../../code/systems/prime-design/figures.py) gives the last three rows, at ten payments per second.

| | Prime | Recursive |
| --- | --- | --- |
| Steps for a payment from new notes | 1 | 2 |
| Their total time | 0.8 s | 1.5 s |
| Steps for a payment from two year-old notes | 6 | 2 |
| Steps for a payment from two ten-year-old notes | 24 | 2 |
| Their total time, given the paths | 20 s | 2.2 s |
| Values in an epoch tree | 27.6 million | 12.3 million |
| Recent values held by a validator | 1.77 GB | 0.79 GB |
| On-chain bytes per payment, 75 to a proof | 1,932 | 1,785 |

The prime design needs half the proving for new notes, though both have one step to run after approval. The recursive design is far quicker for old notes. For these, finding the paths is the larger cost in both designs. The recursive design files four values per payment where this one files nine, so its tree takes 0.34 s in place of 1.0. Its relay rule stops blocks at 500 payments, or 6.7 per second, so its figures at this load are extrapolated.

## Other choices

**Leaving the sorting to others.** Outside [*builders*](prime-consensus-rules.md) can index closed epochs by proofs, in place of the validators' sort. At ten payments per second an epoch takes 34,576 steps of circuits sized for the job, or [6.2 core-hours](../../code/systems/prime-consensus-rules/hours.out) (13.5 without GFNI). The proofs that move payments to newer states within the epoch take 7 more.

**Lattice signatures.** [The proof of standard ML-DSA](../signing/stock-mldsa-proof.md) prices a check of ML-DSA-87 inside the recursive design's proofs (Section 5 there).

## What the tests show

The prototype generates accepted proofs for every circuit. [A validator, a mempool and a payment builder](../../code/systems/prime-design-rules/) apply the ledger rules both to real proofs and to ideal ones. We run them through [183 attacks and 34 honest controls](../../code/systems/prime-design-rules/attacks.out). Between them, the validator and the mempool make 87 checks. Each of these helps to stop at least one attack, and for 77 of them there is an attack that no other check stops.

The constraints [refuse all 1,836 false statements](../../code/systems/prime-measured-costs/rows/refused.out) that we tried, 98 more in a run with several signers, and 76 on made-up children, each aimed at one test. Of the first, 1,322 change only the selector that picks a kind of step, slot or input. The first two runs also flip single bits of witnesses and of children's statements. Of the 21,214 such edits in the first, 10,101 are refused, 1,459 yield a different statement and 9,654 yield the same one. An edit can pass because a witness has free words and slots that its step ignores, but the program does not trace each accepted edit to one.

These runs evaluate the constraints that express the steps, [about a quarter of those that connect the hash calls](../../code/systems/prime-measured-costs/rows/files.out), and make only spot checks on those that verify a signature or compare two lists. [The Lean theorem on circuits](prime-lean-checks.md) reads the same quarter, and all 13 circuits [pass its check](../../code/systems/prime-measured-costs/rows/lean.out), in a run of compiled code, which we trust. To see how much each method covers, we [deleted](../../code/systems/prime-measured-costs/rows/deletions.out) the constraints that come from each of 414 places in the source, one place at a time. The tests notice 361 of these deletions and the Lean check 397. Six pass both: three tests that a digest is nonzero, and three that are redundant.

The circuits alone do not prevent double spending. They accept one note in two slots of a payment, or an output merged with itself. The validator refuses these, because a published value repeats (consensus rules 5 and 7 of [the design](prime-design.md)). The validator must also check each proof against the published bodies (rule 6). Last, a note's commitment hashes the identifier of the transaction that creates it, so a repeated transaction would publish the same note again. To prevent that, a transaction with an action must use up a transparent coin or a note (rule 2), and its identifier must cover the single-use identifiers of those coins.
