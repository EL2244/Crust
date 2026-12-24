# How long the recursive design takes to prove and verify

How long must a wallet wait for a hash-based proof that verifies other proofs? This page gives the times of [our prover](../../code/shared/recursive-proof/) for [the recursive design](recursive-design.md), which checks sums and signatures inside proofs that anyone can merge. Two of the design's variants are named for the size of this mergeable proof, [81 kB](../../code/recursion/self-verifying-proof-format/levels.out) and [128 kB](../../code/short-proofs/self-verifying-proof-coding/search.out). Figures are for the first, with the second in parentheses. The *block proof* that goes on chain, for example, takes 60 kB (107).

The unit of cost is the *recursive step*, which makes one proof and can verify earlier ones inside it. On one core a step takes a third of a second (three quarters). A simple payment from new notes (coins) needs two steps, so proving it takes 0.67 s (1.5). Verifying a mergeable proof or a block proof takes 8–10 ms (10–11).

All times are [from runs](../../code/systems/build-timings/) on one core of a Xeon Platinum 8488C. We build the prover in two ways, once with the AVX-512 and GFNI instructions and once with AVX2 alone. The text quotes the first build unless it names the second.

## Paying and merging

Our payment has two inputs, a payee, change and one signature. Its first step proves the facts about the ledger: the notes exist, they were not spent in an earlier epoch (a period of 4,096 blocks), and the amounts balance. None of this involves the signature, so it can be proved before the user approves the payment on the signing device. The second step checks the signature, and has to wait for that approval.

Old notes cost more, because a separate *history proof*, verified inside the first step, needs one Merkle tree lookup for each note in each closed epoch of its life. With a block every 75 s, a year has [about 103 epochs](../../code/systems/recursive-design/figures.out). So two notes held for a year need 206 lookups, and after ten years 2,054. The history proof then takes 0.06 s and 0.6 s, against 0.01 s for new notes. Its work grows with the lookups and jumps at powers of two. At forty years, 8,216 lookups take 2.7 s (3.0), and 16,380, which nearly fill its table, take 4.0 s (4.4). For these two, a stand-alone history prover [needs](../../code/systems/recursive-design-specification/history_times.out) 0.35 and 0.5 GB of memory. An epoch's tree holds the *words* that validators stored during the epoch, one for each input or output of a payment, so four for ours. An input's word marks its note as spent. The timed trees hold only 300 words each, but [paths long enough for 200 million](../../code/short-proofs/recursive-inner-proofs/times.out) take about as long.

Once a proof is public, anyone can merge it with another, *cut* payments out of it, or *lift* it to a newer state of the ledger. In the cases timed below, on one or two payments, a merge costs two steps and the other operations cost one. Last, the block prover rerandomizes the merged proof, to hide which proof it started from, and turns it into a block proof.

| Proving time, in seconds | [81 kB](../../code/systems/build-timings/seeded.out) | [128 kB](../../code/systems/build-timings/cube-root.out) | [81 kB, AVX2](../../code/systems/build-timings/seeded-avx2.out) | [128 kB, AVX2](../../code/systems/build-timings/cube-root-avx2.out) |
| --- | --- | --- | --- | --- |
| Before approval, new notes | 0.33–0.34 | 0.75–0.77 | 0.61–0.62 | 1.4 |
| After approval | 0.33–0.34 | 0.75–0.77 | 0.60–0.62 | 1.4–1.5 |
| **Whole payment, new notes** | 0.66–0.68 | 1.5 | 1.2 | 2.8–2.9 |
| **Whole payment, ten-year-old notes** | 1.2 | 2.2 | 2.4 | 4.1–4.2 |
| Merge two proofs | 0.69–0.74 | 1.6 | 1.3 | 2.9–3.0 |
| Cut or lift | 0.30–0.35 | 0.75–0.77 | 0.64–0.70 | 1.4 |
| Rerandomize and make the block proof | 0.57–0.63 | 1.1 | 1.1 | 2.1 |

The entries are medians of three to seven runs, in a warm process that keeps the memory it frees, and a range spans two series. A whole payment is the sum of its times before and after approval. With AVX2, verifying a proof takes 11 ms (13–14).

These are the prover's times alone. They include its grinding (proof of work on the challenges) and each step's check of its own proof. They leave out signing, and the work of assembling the lookups and Merkle paths, so a wallet's own code adds to them. A merger must also verify the proofs that it receives. The device takes [6 to 9 s](recursive-design.md#d4-devices), from emulated cycle counts.

Bigger payments require more steps. Actions are grouped in fours, and a payment of at most 16 groups needs two steps per group. If such a payment comes from a shared account, and the approvals of its $t$ signers all come together, then $t$ steps are needed after approval, except that two signers need three. In the 81 kB variant, four of five signers therefore need 1.4 s after approval and sixteen need 5.4 s, in single runs. A payment of 18 groups needs four steps after approval with one signer, and seven with two.

The signature here is [our 29 kB variant of SPHINCS+C](../signing/recursive-hash-signer.md). With [the standard SLH-DSA-SHA2-128f](recursive-design-exchanged-parts.md) in its place, proving after approval [takes](../../code/systems/recursive-design-exchanged-parts/slh-recursion/times.out) 1.05 s (1.6), a median like the table's. With [ML-DSA-87](../signing/stock-mldsa-proof.md), in the form that proves the expansion of the key, it [takes](../../code/signing/stock-mldsa-proof/cycle/times.out) 0.57 s (0.92) in the fastest runs, against 0.29 s (0.69) for ours.

## Many payments at once

A block prover need not merge two proofs at a time. A wide circuit verifies 64 (32) at once (Section 5 of [the coding page](../short-proofs/self-verifying-proof-coding.md)), so in a large block each payment costs far less than a step. The table gives the time from separate payments to one block proof, with a lift on the way, as the best of three warm runs. It leaves out verifying each incoming proof.

| Payments | 10 | 75 | 128 | 500 |
| --- | --- | --- | --- | --- |
| Seconds in all | 1.8 (2.8) | 3.8 (5.7) | 4.2 (6.9) | 12 (22) |
| Milliseconds per payment | 184 (282) | 50 (76) | 33 (54) | 23 (44) |

The prover then uses up to 1.9 GB (1.7) of memory. The wide circuits gain the most from the newer instructions, and with AVX2 the 75 payments take 11 s (16). A validator spends about 17 µs on each payment of a block of 500, besides its check of the block proof. This is one run with no words stored beforehand, and it leaves out the sort and the tree that close an epoch. At four words per payment, an epoch of such blocks stores 8.2 million.

## Starting cold

For a wallet opened to make one payment, the time to start the prover matters too. The very first start compiles all sixteen circuits from [their files](../../code/shared/recursive-proof/README.md) and hashes them to the *registry key* that names them, which takes 1.9 s and 0.5 GB of memory. Writing those files beforehand and storing the compiled matrices afterward are not timed. Later starts read the stored key without hashing again and load the two circuits that a payment needs, in about 0.09 s. A new process is a little slower at its first proofs, so from such a start a payment from new notes takes 0.9 s (1.7–1.8) in all, or 1.4 s (3.0–3.1) with AVX2, in 160 MB (240) of memory. These starts follow the first at once, so they read files that the system has cached.
