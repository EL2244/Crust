# Wallet provers on 64-bit Arm

A private payment should not need a server, so we would like [phones to make their own proofs](../../goals.md#r29). Our hash-based provers are fast on a server, but there they lean on 512-bit vectors and on special instructions for binary fields (AVX-512 and GFNI), which phones lack. Here we ask how much a prover costs with the instructions that phones have.

We [built the provers for 64-bit Arm](../../code/systems/arm-wallet-runs/), with NEON vectors and 64-bit carry-less multiplication, and timed them on a single out-of-order core of an Arm server clocked at about 3.4 GHz. Because no phone has run the code, the times reflect the cost of the instruction set rather than of a phone, whose cores, caches and clocks differ. For a two-input payment the server core produces the proofs and signature in 1.6 s, or 3.3 s when both inputs are ten years old, using roughly 170 MB of memory. These figures are for [the recursive design](recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. We use its 81 kB variant, named for the size of such a proof.

The heavier burden is finding incoming payments. The design's *scanning wallet* finds them without relying on saved state, by trying to decrypt every payment on chain. So it must download them all. At one payment per second that is roughly 200 MB per day, regardless of processor speed.

## What a payment costs

Our payment spends two notes, and has a payee, change and one signature. The wallet proves it in three parts.

First comes a *history proof*. Validators remember only recent spends, so the wallet must show that its notes were not spent earlier ([Chapter 5](../../05-sets.md)). Each *epoch*, a period of 4,096 blocks or 3.6 days, leaves a sorted Merkle tree of the values published in it. The history proof makes one lookup for each note in each closed epoch of its life, to show that the value which a spend would have published is absent.

A second proof verifies the history proof, and shows that the notes exist and the amounts balance. A third checks the signature. These two are *recursive steps*, each of which verifies the proof before it. Of the three, only the last has to wait until the user approves the payment. With the signature it runs in 0.77 s, however old the notes are. A wallet can prove the rest while the user reads the screen, and the result stays usable as long as its *anchor*, the ledger state that it refers to, is still accepted.

[The table](../../code/systems/arm-wallet-runs/tables.out) sums the measured parts of each payment and also holds the other times on this page. For every year that our two notes wait, the history proof gains around 206 lookups, or roughly 0.17 s, with a jump whenever the proof's table of lookups doubles in size. Larger payments are proved in groups of four inputs or outputs, so their cost grows with their size, and a second signer doubles the time on new notes.

| Payment | Lookups | Time, s |
| --- | --- | --- |
| Two inputs, new | 0 | 1.6 |
| Two inputs, 1 year old | 206 | 1.8 |
| Two inputs, 5 years old | 1,028 | 2.4 |
| Two inputs, 10 years old | 2,054 | 3.3 |
| Two inputs, 20 years old | 4,108 | 5.0 |
| Two inputs, 39.9 years old | 8,190 | 7.0 |
| Eight inputs, new notes | – | 4.7 |
| Eight inputs, a year old | 824 | 5.3 |
| Forty inputs, a year old | 4,120 | 20 |
| Two signers, new notes | – | 3.2 |

Some parts of the rows for larger year-old payments are borrowed. For forty inputs the steps are scaled from those for eight. A group of four year-old inputs needs a history proof of 412 lookups; its time comes from the runs of the graded tower below, which has the same history prover. From 1,028 lookups up, the tower's history proofs are within 1% of the recursive design's in time, and at 206 they need roughly a quarter more.

With AVX-512 and GFNI, a server core [needs 0.67 s](build-timings.md) with new notes and 1.2 s with old ones in a warm process, without the signature. Our times count a fresh start, from which new notes take that core 0.9 s. Eight threads of the Arm server reduce the 1.6 s to 0.5 s and the 3.3 s to 1.0 s.

The times count starting the prover from [47 MB of stored circuit files](../../code/systems/arm-wallet-runs/payment.out) (0.04 s), the three proofs together with the checks the prover runs itself, and a signature made on the same core. For grinding, the proof of work on the challenges, they assume average luck. Letting a separate hardware wallet sign would put [6 to 9 s](design-premises-and-costs.md#at-the-wallet) on top. Everything else a wallet does is missing from them: laying out the payment, encrypting it for the payee, assembling the lookups, wiping secrets, reading storage and uploading. That work is not timed here, and it may take longer than the proofs.

An observer who can time a wallet can learn something about the age of its notes. A wallet can pad its history proof to the age of the chain, but with padding, every payment in the chain's tenth year costs the ten-year figure, twice what new notes need.

There are two ways to move this work out of the user's way. One history proof can serve up to eight notes for a whole epoch, so a wallet could make it in advance. We leave open when that is safe, since timing can show whether a proof was ready (Section 4 of [the page on history proofs](../sets/pruned-epoch-nonspend.md)). Or a *stateful* wallet, which relies on its saved files, can keep a history proof and extend it.

A wallet that does not prove recursively has less to do. The design's bounded-depth variant gives up open-ended merging for a fixed stack of proofs, [the graded tower](../short-proofs/graded-tower-seal.md), and uploads 158 kB. It finishes in 1.1 s with new notes, of which 0.5 s comes after the approval, and in 2.8 s with ten-year-old ones. For [the short tower](../short-proofs/short-tower-block.md) the figures are 0.9, 0.4 and 2.7 s. These times include the grinding that the runs happened to need.

The design also has [variants with larger proofs](../short-proofs/self-verifying-proof-coding.md), which rest on different theorems about Reed–Solomon codes. The 104 kB variant runs in 1.8 s for new notes and 3.5 s at ten years, and the 128 kB variant in 3.5 s and 5.3 s. With new notes they need 185 MB and 242 MB. Memory also grows with age: the history prover alone peaks at 206 MB at twenty years and 293 MB at forty.

## Keeping up with the chain

A wallet proves only when it pays, but it must look for incoming payments all the time. Each payment like ours carries one ML-KEM-1024 ciphertext for its payee. Addresses that share an ML-KEM key can be linked, so an account spreads its addresses over eight keys, and the scanning wallet must try all eight on every ciphertext.

That turns out to be cheap. Decapsulation first decrypts, and then, at greater cost, re-encrypts to check the ciphertext. One re-encryption can serve all eight keys. The wallet decrypts under each, selects without branching the key under which the payment's data starts in a valid format, and re-encrypts under that key alone. It does the same work when no key passes or the check fails, since skipping it would show how a ciphertext decrypts or whose it is.

Theorem 1 of [the page on trial decapsulation](../delivery/trial-decapsulation.md) compares this with checking every key in full. The shortcut never accepts more. With hashes modeled as random oracles and $2^{64}$ classical queries, it misses a payment with probability at most about $2^{-60}$. Every wallet that reads the account must then refuse a ciphertext that fails re-encryption, as the specification requires.

With ciphertexts also processed in batches, [our code](../../code/delivery/trial-decapsulation) tries eight keys in 6.7 µs per ciphertext on a server core with AVX2, against 33 µs for eight decapsulations in the fastest library that we timed there. The Arm core [takes](../../code/systems/arm-wallet-runs/measured/trial.txt) 11 µs.

The download has no such shortcut. A wallet that skipped part of each ciphertext would have to fetch the rest on a match, and an ordinary fetch shows the server which payment is its own. A payment takes 2,272 bytes on chain. [The table](../../code/systems/arm-wallet-runs/sync_bytes.py) gives a day's download with block headers, and the Arm core's time to try the day's ciphertexts. The downloads are computed from these sizes, with an assumed header of 1,500 bytes. They are for a wallet that fetches each payment and header once, and leave out what it fetches again at each wake or restart. The times are computed from those of [full batches that share one short list of actions](../delivery/trial-decapsulation.md#5-what-a-scan-costs).

| Per day | 0.1 payments per second | 1 per second | 6.7 per second, the relay rule's cap |
| --- | --- | --- | --- |
| Download, MB | 21 | 198 | 1,310 |
| Trials for one account, s | 0.096 | 0.96 | 6.4 |
| The same for eight accounts, as the specification asks, s | 0.44 | 4.4 | 30 |

Hence at the cap the wallet fetches 1.3 GB per day, while its trials last half a minute. The cap binds only honest miners. Blocks filled to their limits would cost the wallet [7.3 GB per day](recursive-design-specification.md#attacks-that-win-by-design) and could hold 1.3 million ciphertexts. Those need roughly a minute at the speed of the last row, and a minute and a half at the speed for the longest lists. [Chapter 9](../../09-delivery.md) explores ways to find a payment without downloading all the others.

A restore from the seed must scan the past as well. At one payment per second, each year of the chain amounts to 72 GB, and six minutes of trials for one account, or 27 for all eight.

## Verifying

The scanning wallet does not verify block proofs, but it could afford to. On the Arm core a 60 kB block proof verifies in 10 ms, and a mergeable proof in 11 ms. The verifier needs 49 MB of memory and starts in 22 ms. For a day's 1,152 block proofs, verification totals 11 s and the download grows by 69 MB.

Other block proofs are in the same range. The short tower's runs in 5.5 ms, also with a light verifier that starts from [a file of 11 MB](../../code/systems/arm-wallet-runs/verifiers.out), and the bounded-depth variant's one-level *seal* takes 8 ms. [The extra layers that shorten a block proof](../short-proofs/recursive-backend-block-proof.md) raise the time to roughly half a second.

## What a port has to get right

With fixed randomness, the Arm builds produce proofs and signatures identical to those of the x86 builds, down to the byte, in all 36 runs that we compare. A build without carry-less multiplication does the same for new notes. Matching the server on test inputs is only part of a safe port. Our drivers are benchmarks and not wallets: they use fixed seeds and test keys, and they wipe nothing from memory.

**Precomputed data is trusted.** Both the prover and the verifier begin from circuit files read from storage. On the prover's side privacy depends on these files, and on the verifier's side soundness does. A wallet must therefore check the files against a digest compiled into its binary, and the program that generates them is as critical as the prover. Our light verifier for the short tower checks its file against a digest that it is given at run time, and [refuses](../../code/systems/arm-wallet-runs/verifiers.out) a file with one byte changed. Our provers compare their files with no such digest. The recursive prover does not hash them, so its times leave that cost out.

**Each binary needs its own tests.** No consensus rule names a wallet's code. A self-test on good and bad proofs catches a verifier that accepts everything or rejects everything, but can miss one that skips a single check.

**The signer must agree bit for bit.** [Our hash-based signature](../signing/recursive-hash-signer.md) signs for each of its lower trees with a one-time key. If one seed is used on two builds that compute such a tree or search for its digest differently, a one-time key signs two values. That opens our signature to the forgery which [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) found for faulty SPHINCS signers.

**Running time can leak.** A port must not add a shortcut that distinguishes an account with one owner from a shared one. [The recursive prover](../../code/shared/recursive-proof/README.md) is not constant-time: filling a table branches on the witness, and the x86 build without GFNI looks up tables at witness-dependent addresses. The history prover's time depends on its challenges and on the number of lookups; each proof's time and the signer's depend on their grinding. No test compares the branches and addresses of these provers on AArch64 for different witnesses. The scan is tested for constant time, without a proof, and handling a match takes variable time. Instructions whose time depends on their operands, power, faults and memory ordering are to be studied on the processor the wallet runs on.
