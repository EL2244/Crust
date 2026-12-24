# Lattice folding beside hash-based recursion: what a payment costs

In Tachyon, a wallet proves its payment, and anyone can then [merge such proofs](../../07-recursion.md) until one proof covers a block. Without curves, the merging can be done with hash-based proofs or with lattice folding. We have prototyped designs of each kind. How do they compare?

[The lattice-node design](lattice-node-design.md) follows Tachyon's architecture, merges by Module-SIS folding and checks signatures inside the proof. Tachyon's documentation names lattice folding and in-proof signature checks as ideas for a post-quantum upgrade. [The recursive design](recursive-design.md) checks sums and signatures inside hash-based proofs, and signs with our variant of the hash-based SPHINCS+C. It has a 128 kB variant and an 81 kB variant, named for the proof that a wallet uploads.

The lattice prototype trades bytes for time. It proves a payment in about 0.2 s and uploads a 286 kB proof. Compared with the 81 kB variant, it is about three times as fast for 3.5 times the bytes. Compared with the 128 kB variant, it is more than seven times as fast for 2.2 times the bytes. The designs' on-chain cost is about the same, since the uploaded proofs never reach the chain.

This speed difference separates these two designs, which also differ in statement, hash and signature, and it is not inherent to folding. [The hash-node design](hash-node-design.md) proves the lattice-node design's statement by hash-based recursion, and for new notes it is equally fast, at about 0.2 s for a 71 kB proof. What folding makes cheap is joining a few existing proofs: [merging and lifting two small aggregates](../../code/systems/hash-node-design/compare.out) takes 0.27 s, against 0.50 s with hashes.

Given the witnesses behind its proofs, and barring collisions, forgeries and leaked keys, Lean shows, for a model of the steps on one chain with no upgrade, that the lattice-node ledger conserves value in the shielded pool, lets no note be spent twice and spends from an honestly made account only what a device approved. For the fold as built, we prove on paper that one interactive step is sound under Module-SIS and Ring-SIS, given that the circuit states the verifier's checks, which two programs test. We also prove that a released proof hides its witness, timing and refusals apart, under hypotheses that include true randomness and accurate samplers, two that the prototype does not meet. That witnesses can be extracted through the recursion is an assumption, and the option that we time has no bound in bits.

## A payment in four steps

A Module-SIS commitment to a short vector $s$ is $As$, for a public matrix $A$. This is linear, so a prover who has committed to many vectors $s_j$ can answer for them all with one *fold* $z=\sum_j c_js_j$, for small random challenges $c_j$. Boneh and Chen build on this in [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247), as do [Nguyen and Setty](https://eprint.iacr.org/2025/294) in Neo. The prototype uses [a folding scheme of our own](../recursion/lattice-proof-node.md).

A *recursive step* checks up to two earlier proofs (its *children*), proves a further piece of the payment and makes one new fold. It takes about 50 ms, but its proof has to carry $z$, which has $2^{17}$ entries. So proofs are large, and proving is quick as long as the steps are few. A payment with two inputs, a payee and change takes four:

1. The first proves both spends. It can run before the user approves the payment on their signing device.
2. The second checks the device's signature, the output, the fee and the balance, and begins to mask the witness.
3. The third completes the masking.
4. The last shrinks the proof from 497 kB to 286 kB.

So three steps follow the approval, and whoever proves the signature sees the key, which links every payment that they prove to its account. In Tachyon all proving can come first.

Most of the speed comes from putting so much into each step, and the signature was chosen so that it, too, fits in a single step. The circuit hashes with Poseidon over a 255-bit prime field, and the device signs with a variant of ML-DSA-87 whose challenge is computed with Poseidon. If signing and verification are standard instead, a payment needs roughly 0.44 s, 0.34 s of it after the approval. In both configurations all keys share one matrix seed, a departure from FIPS 204.

## What each party pays

Relays check the uploaded proofs. A *block prover* merges them and compresses the result to a *block proof*, which is hash-based in both designs and cannot be merged again. Along the way a proof may be *unmerged*, to drop some of its payments, *rerandomized*, to unlink it from the proof that it came from, or *lifted* to a newer state of the chain. The table is for payments that spend new notes.

| | Lattice-node | Recursive, 128 kB | Recursive, 81 kB |
|-|-|-|-|
| Uploaded proof | 286 kB | 128 kB | 81 kB |
| Block proof | 84 kB | 107 kB | 60 kB |
| The device's signature | 4.6 kB, or 7.2 kB with its key | 29 kB | 29 kB |
| Proving a payment | About 0.2 s | 1.5 s | 0.67 s |
| The part after approval | 0.16 s | 0.76 s | 0.33 s |
| Merging two proofs, with masking | 0.21 s | 1.6 s | 0.72 s |
| Unmerging, rerandomizing, lifting or changing the fee | 0.16–0.21 s | 0.75 s or more | 0.3 s or more |
| A relay's check | 29 ms | 11 ms | 9 ms |
| Checking uploads and proving a block of 75, per payment | 88 ms | 86 ms | 60 ms |
| The same for a block of 128 | 86 ms | 65 ms | 42 ms |

The lattice prototype is quicker at each small proving job in the table, but it loses that lead on a whole block. It merges payments one at a time, so each costs about the same, while the recursive design merges many at once and gets cheaper as the block grows. The block prover also has to receive all those uploads: 260 MB, for a block of 910 payments.

[The lattice times](../../code/systems/lattice-node-design/times/tables.out) are taken from Section 3 of [the design's Appendix H](lattice-node-design.md) and are for the prototype's default build, which adds random *column pads* to its committed columns, caps the norm of the fold's challenges and relies on the builder described below. They were measured on one core of an Intel Xeon Platinum 8375C with AVX-512 IFMA, without which a payment takes 1.3 times as long. In the last two rows, the lattice figures are medians of three [runs on full blocks](../../code/systems/lattice-folding-build/block_sizes_times.out). [The recursive times](build-timings.md) are from [runs](../../code/systems/build-timings/) on a newer processor, a Xeon Platinum 8488C. In the last two rows they are the best of three runs, plus a check of every upload.

The wallets' times are for a warm process. In a new process the lattice wallet needs [0.4 s of setup and 0.28 s for its first payment](../../code/systems/lattice-node-design/times/chain_cap_times.out). The recursive wallets, which load stored matrices after their very first start, [need](build-timings.md#starting-cold) 1.7–1.8 s (128 kB) and 0.9 s (81 kB) in all. With the device's estimated time, [the wait from approval to a finished proof](design-premises-and-costs.md#at-the-wallet) is 1–3 s, against 6–10 s and 6–9 s. The lattice-node design's wallet rules order the work differently from the prototype, add one step, or about 0.05 s, after the approval, and send the payment 2 s after picking its anchor. [The recursive design's rules](recursive-design-specification.md#wallet-and-policy) release it at least 30 s after the approval.

## What stays on chain

[We built blocks](../../code/systems/lattice-folding-build/) of 1 to 1,638 distinct payments, all from one account and spending new notes at one state of the chain. Leaving aside the encrypted *memo* for its payee, a payment puts 406 bytes on chain, plus its share of the block proof. Alone in a block it therefore costs 85 kB, and in a busy block about half a kilobyte.

| Payments per block | 16 | 75 | 500 | 910 |
|-|-|-|-|-|
| Lattice-node, measured | 5.7 kB | 1.5 kB | 0.57 kB | 0.50 kB |
| Recursive, 128 kB, computed | 7.1 kB | 1.8 kB | 0.57 kB | – |
| Recursive, 81 kB, computed | 4.1 kB | 1.15 kB | 0.47 kB | – |
| Tachyon, [our estimate](../../code/shared/tachyon-sizes/) | 1.87 kB | 0.99 kB | 0.79 kB | 0.77 kB |

The recursive design stops at 500 payments per block, and makes three new notes per payment where the other rows make two. In a quiet block both designs cost more than Tachyon, whose block proof takes 17.7 kB. In a busy one they cost less, since signatures and value commitments have left the transaction.

The memo takes that gain back. In the lattice-node design, consensus requires one in every payment, so that a wallet with no stored state can find its notes by a *scan*, trying to decrypt each. With an ML-KEM-1024 ciphertext a memo takes 2,208 bytes, which our test blocks fill with opaque data. (The design's diversified KEM [saves 128 of them](lattice-node-design.md#2-sizes-and-consensus-rules).) A payment then costs 2.7 kB at 910 per block, and a 2 MB block holds 732. A third input takes a second cell, which by the design's wire format (Appendix A, Section 3) adds 384 bytes and a second memo.

A load of ten payments per second means that such a wallet [downloads](../../code/systems/design-premises-and-costs/tables.out) 2.4 GB a day, counting block proofs. Shrinking memo texts from 512 bytes to the recursive design's 64 lowers the download to 2.0 GB a day and the cost of a payment to 2.3 kB, while that design itself costs 2.4–2.5 kB a payment at 500 per block. Tachyon does without the scan, because it sends a KEM ciphertext only at first contact and its wallets keep state for each channel.

## Old notes and joint payments

As in Tachyon, a note's nullifier changes with each *epoch* of 3.6 days, and [validators keep only the recent ones](../../05-sets.md). So to spend an old note, a wallet must itself show that the note stayed unspent in the earlier epochs. In the lattice-node design an outside *builder* sorts each closed epoch's published values into buckets by quadratic residuosity, and proves that it did so correctly, so that a note needs only one bucket per epoch. Wallets have to wait for the builder, and nobody pays it.

For this work the lattice design is considerably slower than the recursive one. For each note and each year of its age, the prototype needs 3.7 s of proving when the wallet catches up on the year in a single batch, and 12 s when it proves each epoch as it arrives. Steps that all of a wallet's notes share add 2.7 s to a year in one batch. The recursive design [needs around 0.03 s](build-timings.md), but there validators sort each closed epoch into a Merkle tree, and the figure leaves out assembling the paths. The lattice-node design's [profile N](lattice-node-design.md#evidence-without-a-builder) uses such trees too. There, for a year in one batch at 100 transactions per second, the prototype needs [1.8 s](../../code/systems/lattice-node-design/times/tables.out) of proving for each note, again without the paths. A recursive-design wallet can cover at most 160 note-years per payment, whereas the lattice one has no limit.

The prototype also includes a keyless *sync service* that builds these proofs on a wallet's behalf, spending 3.7 s per note on a year handled in one batch. The service learns, among other things, how many notes the wallet has and their ages, and it observes dropped payments and restores. The download it saves amounts to [under 8%](../../code/systems/lattice-node-design/sync_costs.out) of the scan, and the wallet has to perform that scan anyway.

The prototype, like the hash-node design, lets two payers fund a single payment. That the lattice design hides their shares is Theorem J2 of [its Appendix F](lattice-node-design.md). That theorem depends on the hiding property of the proofs and, among other hypotheses, on assumptions about the simulator and the session keys.

## What is proved

**The ledger.** In this design a proof covers a polynomial whose roots are hashes of facts, such as "this spend is valid" or "this transaction balances". [The Lean model](../../lean/systems/lattice-node-design/) replaces each recursive step by an ideal rule of inference, and takes one chain under one set of circuits, starting from an empty pool. Suppose that every root that an accepted transaction needs has a finite derivation, that validators follow their rules, that no two hash inputs in use collide, that no link of a hash chain outputs the chain's starting word, and that the short name of a set determines the set and is never a tree node or an empty leaf. Lean then proves three things.

- *Supply integrity* (`main_supply`). The pool's public counter, which is mints less value balances and fees, equals the total value of the unspent notes.
- *Single spending* (`Accepted.no_double_spend`). No recorded note is spent twice.
- *Spend authority* (`main_authority`). Let a note belong to an honestly made $t$-of-$n$ account over distinct keys, with fewer than $t$ of them leaked and no signature forged. Let devices sign only for the spends, outputs and fee slots that they show, and recompute the digest that they sign and the hash that the transaction lists for each of these. Let validators compute that digest from the transaction, with no collision, and let the step that checks a signature verify it under the key whose digest the account lists. If the note is spent, a member whose key has not leaked was shown the spending transaction, with this note and its value, and signed it.

The hypotheses hold together over the design's field, with epochs of 4,096 blocks and a hash that is a table of the run's calls (`pasta_instance`). The end of the design's Appendix B lists them in full, with what the model leaves out. The model is matched to the code by reading.

**The fold.** Written out as the code runs it, the fold appears in [Section 3 of the design's Appendix G](lattice-node-design.md#3-one-step-of-the-fold), along with a proof that one interactive step is knowledge sound. With the cap on the challenges, the error is below $2^{-134.99}$, or $2^{-134.6}$ without it, plus the advantage against Module-SIS and Ring-SIS. The proof relies on [two programs](../../code/systems/lattice-node-design/fold-check) to establish that the circuit states the verifier's checks, and on [an exhaustive search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) to establish that short differences of challenges are invertible. The result extends Theorem 5 of [the closed merge over Module-SIS](../recursion/module-sis-closed-merge.md) and Theorem C″ of [the lattice merge proof](../recursion/lattice-proof-node.md). That section also shows that a released proof statistically hides its witness, assuming true randomness, accurate samplers, true claims by the prover, unobserved timing and three facts about the circuit that the first program tests. (The result covers children that pass verification and true steps of the two shapes in the design's Appendix C, other than the Keccak step, and it sets refusals aside.) The prototype draws its masks from a stream cipher and filters them in floating point, so it does not meet the first two.

**From proofs to witnesses.** The Lean theorems take each accepted proof's witness as handed over. Section 4 of the design's Appendix B shows how to obtain them from a classical attacker, by walking down single paths of the tree of steps. The circuit computes its own challenge hash, so the argument [assumes extraction](../../07-recursion.md), as is usual. It also assumes that following a proof back through its children comes to an end. The option measured here does not bound that depth, so it has no figure in bits, and neither has the recursive design, which assumes extraction too. The design's *ranked profile*, in which each proof carries a public rank that [bounds the depth](../recursion/lattice-node-stamp-rule.md), proves in about the same time, and restricts how a proof on the network can be rerandomized or cut. Extraction from a quantum attacker is open.

**The block proof.** Its 84 kB are sized by Proposition 10, Lemma 11 and Corollary 12 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md). To apply them we assume that the block proof's checks state exactly the fold's relation, with bounded degrees (Assumption SP in the design's Appendix B), and that it is compiled as Corollary 12 requires. No proof ties the code to the protocol analyzed there.

The three block proofs rest on different coding bounds, so their sizes compare bounds as well as designs. Lemma 11 uses correlated agreement just inside the Johnson radius, at a round error of $2^{-128}$. The recursive variants are sized to $2^{-132}$, on the cube-root bound (128 kB) and on our polynomial-multiplier test (81 kB). [At the Johnson radius](../short-proofs/self-verifying-proof-coding.md), the recursive design uploads 104 kB, proves a payment in 0.8 s and has a block proof of 66 kB.

**Hardness.** Beyond all this, supply integrity needs at least Module-SIS for the commitments, Ring-SIS for the digests that name sets, Poseidon and the block proof's hash. Spend authority also needs our signature variant to be unforgeable.

The matrix $A$ has our parameters: rank 4, degree 64 and a 255-bit modulus. At one step's norm bound of $2^{30.39}$, [the core-SVP estimate](../../code/systems/lattice-node-design/bounds.py), extrapolated to that modulus, gives a BKZ block size of 779, against 638 for ML-DSA-65. A lossy reduction by modulus switching guarantees 570. Both figures come before the losses of extraction, which grow with depth. The digests use an instance of [Dao et al.](https://eprint.iacr.org/2026/1983), whose estimate for it is lower, at 556. [The design's Appendix C](lattice-node-design.md) has the details, and sketches how to rest $A$, for one interactive step and at a loss, on a Ring-LWE instance of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225), assumed hard with $2^{11}$ samples.

One assumption of the recursive design is absent. That design hides with a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a hash preimage of a public constant. Nobody generates such a secret, but whoever found one could forge proofs. No circuit of the lattice-node design accepts a preimage in place of a witness, though in both designs the theorems on funds assume that no preimage of zero turns up.

**Privacy** of the whole design is open, as Problem P in the design's Appendix B, which sketches a route from true randomness, hypotheses on the step, a simulator whose rate of success is assumed, the hashes as PRFs and the KEM. But its list of permitted leaks is too short, and we do not know a complete one. For example, a prover who finishes a payment for a wallet learns the key from which each input's nullifiers are derived. If that payment is dropped, the prover recognizes the later spends of those notes.

**Prototype.** The prototype includes proving, merging, the ledger, delivery and the device's rules. It runs as one process and is not constant-time. It leaves out relaying, the design's delays and decoys, the setup of shared accounts and the device's screens. The code does not apply the design's rule for retries. It ties a retry to the inputs of the first attempt, and a retry can *pay twice*: two valid payments, from different notes, settle one debt. That is not a double spend.
