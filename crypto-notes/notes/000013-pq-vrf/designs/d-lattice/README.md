# The lattice VRF: an 886-byte VRF from module-LWE

With a VRF, the owner of a key can compute a pseudorandom output for any input and prove that this output is the only valid one. On lattices the natural function is a rounded inner product, but proving its value in the textbook way requires 128 Schnorr-like responses, more than a megabyte in total. In this design, the public key allows the verifier to compute all 128 of them from a single one. The central idea is this *fan-out*, and section 1 works through it on a toy.

**A proof is 886 bytes long, with a 323 kB public key.** A prover written to run in constant time, which passes [our tests of timing](#tests-and-attacks), requires 86 ms, and verification requires 17 ms. By our analysis the design meets [the full goal](../../README.md), within the limits below: it is stateless, supports 2^64 arbitrary inputs and requires no trusted setup, and its outputs are unique and unbiased even when the key is made maliciously. Its lattice problems have about ten bits of *margin* at NIST category 1. This is an estimate: [our estimator](../../model/lattice.md) prices the primal, dual and hybrid attacks on them at about 2^10 times their cost on ML-KEM-512 or more, and sets Arora–Ge, BKW and key search against key search on AES-128.

Uniqueness relies on nothing but the random oracle, just as the uniqueness of ECVRF (RFC 9381) does, and does not require a proof that the key is well formed. Pseudorandomness is proved from plain module-LWE in the quantum random-oracle model (QROM), in which SHAKE is treated as an ideal oracle. The proof avoids circular security and holds for a sampler of finite precision. After 2^64 proofs and about as much work on the hash, the theorem bounds the advantage, beside the module-LWE terms, only by about 2^-25, though none of our attacks on the design approaches that. A variant with a 348 kB key and proofs of unchanged size lowers this figure to about 2^-33, and to about 2^-64 against a classical attacker. At that point the module-LWE terms amount to about 2^-46 if they are linear in cost (*estimated*). The variant is implemented in Python and covered by the theorems, but it lies outside both the specification and our attacks (section 3).

Every byte is fixed by [SPEC.md](SPEC.md). The proofs are written out in [proofs.md](proofs.md), and for a byte-level model of the specification they are also [proved in Lean](../../lean/Vrf/Lattice/Statement.lean). A Rust implementation of the 886-byte parameter set is in [rust/](rust/README.md). Its translation to Lean is [proved](rust/README.md#what-is-proved) to compute that model. The crate runs more slowly than the C prototype, vrf.c, and has constant-time checks of its own. The measured times and the constant-time checks on this page concern only the C code. [The page on soundness](../../SOUNDNESS.md#words) explains the marks *measured*, *computed*, *estimated* and *sketched*, and *quoted* marks a figure taken from a paper or another page. Citations such as 2024/2052 are ePrint numbers.

## 1. Why it can be about a third of an ML-DSA signature

The function is the textbook one. Hash the input to a vector b of fractions, and round ⟨b, k⟩ modulo 1. The owner sends a *claim* v, with enough places to settle the rounding, and proves that it is close.

The textbook proof follows Schnorr. The prover commits to the leading digits of ⟨b, y⟩ for a mask y, receives a small integer c, and sends the *response* y + c·k. This yields one bit of soundness, because an even c does not detect a lie of 1/2. The proof therefore needs 128 responses, which come to more than a megabyte. Signatures avoid this by means of a single polynomial challenge. We cannot do the same, since one such challenge in 7,681 lets a well-chosen lie through. Our ring has ideals of norm 7,681. For a lie from the inverse of such an ideal, c times the lie depends, modulo 1, only on the class of c modulo the ideal, and a cheater can prepare for the likeliest class.

**But the verifier can compute all 128 responses from one.** Here is a toy with two. Work modulo X² + 1 and 10,000, and write pairs of coefficients. The function's key is k = 3. The public key encrypts "k, then a zero" under a short secret s = (1, 1):

> a = (4172, 6931), t = (3060, 8896), and t + a·s = (301, −1) ≈ 100·(3, 0).

The input hashes to b = 0.7183, so b·k = 0.1549 modulo 1. The owner claims v = 0.155.

| | The prover, before the challenge | The verifier, after c = (2, −1) |
|-|-|-|
| Holds | a mask y = (21, −17) | z = y + c·s = (24, −16) |
| Decrypts | a·y = (5439, 4627) | c·t + a·z = (6040, 4324) |
| Drops two digits | 54 and 46 | 60 = 54 + **2**·k, and 43 = 46 **− 1**·k |
| Test 0, modulo 1 | 54b = 0.7882 | 60b − 2v = 0.7880 |
| Test 1, modulo 1 | 46b = 0.0418 | 43b + v = 0.0419 |

The prover hashed the leading digits 7 and 0 to get its challenge, and the verifier finds the same two. Three things happened.

1. **A response for s turned into responses for k,** exactly, since rounding removed the noise. The step can therefore be repeated, and each secret may be longer than the one before it.
2. **The zero split the challenge.** A single polynomial response became two integer ones. Splitting by 4, 4, 4 and 2 yields 128.
3. **Nothing had to be trusted.** This is only decompression. A dishonest key may decrypt to anything, but the result must still pass the textbook tests. At full size, those tests also tie it to a single k.

The secret s, whose response is the one that is sent, therefore only has to stay hidden. It does not rely on SIS, calls for no large modulus, and need bear no relation to the function.

The table sets the parts of a proof beside those of an ML-DSA-44 signature. In both, *hints* let the verifier reproduce roundings that the prover made, and section 3 says which of ours need them. Our response, challenge and hints are coded together into a string of fixed length, and the padding is the part of it that they leave unused.

| Bytes | ML-DSA-44 | Lattice VRF |
|-|-|-|
| Response | 2,304: 1,024 coefficients of 18 bits | 701: 768 of 7.3 bits |
| Challenge | 32 | 54 |
| Hints for roundings | 84 | 85 |
| Claim; padding | – | 34; 12 |
| Total | 2,420 | **886**, which is 37% |
| Public key | 1,312 | 323,328 |

The drop from 18 bits to 7.3 is familiar from signatures. BLISS (2013/383) already gets by with fewer than ten, using Gaussian masks and a secret sign. The rest is due to Gärtner, who estimates a signature at 775 B (*quoted* from 2024/2052, Table 1). In ML-DSA the mask hides the whole of c·s in one go. Here the hash fixes c only modulo 2. The prover *walks* there one ±X^j·s at a time, choosing each sign so that the mask stays Gaussian. The mask therefore has to be only about as wide as s is long. **A VRF costs hardly more than such a signature. The rest of the cost shifts into the public key and the running time.**

## 2. Prices, and the catch

| | Proof, B | Key | Prove / verify, ms |
|-|-|-|-|
| ECVRF | 80 | 32 B | 0.1 / 0.1 |
| LaV (2022/141), a published lattice VRF | 10,640 | 5.9 kB | – |
| Our [Ascon VRF](../d-symmetric/README.md) | 3,464 | 56 B | 3.3 / 1.4 |
| **Lattice VRF** | **886** | **323 kB** | **86 / 17** |
| With 2 or 13 attempts to a proof, in place of 3 | 914 or 855 | 323 kB | 70 or 300 / 17 |
| With 2^-128 a request beside the lattice terms, in the bound on pseudorandomness (section 3) | 886 | 348 kB | 120 / 21 |
| Category 3 | 1,317 | 671 kB | 200 / 50 |
| Category 5 | 1,741 | 859 kB | 570 / 105 |

ECVRF's times are *estimated* in [model/timings.md](../../model/timings.md). LaV's sizes are *quoted* from its paper, at that paper's parameters, and count the value as part of the proof. The row of the Ascon VRF, which proves an evaluation of the Ascon permutation by VOLE-in-the-head, is *quoted* from its own page.

The bold figures are *measured* means from the quietest of three runs of C code, in integer arithmetic with AVX-512, on one core of a shared Cascade Lake Xeon. The two bold times are 125 / 24 ms when the code is limited to AVX2. With AVX-512 IFMA, on a newer Xeon (2.7 GHz, 480 MB of L3 cache), they are 50 / 8 ms. The remaining sizes, for the sets run in Python, are *computed* means, and the times for those sets are *estimated*. The sets with 2 or 13 attempts rest on the same argument as the bold set, but their constants in Theorems 3 and 4 are not worked out. For the bold set, proofs exceed 890 B at a rate of one in 1,500 and never exceed 951 B. Proving runs past 320 ms for one proof in a hundred. Key generation from a 32-byte seed completes in 6 ms, and evaluation completes in 1 ms. A new key is parsed in 4 ms and then occupies 1.1 MB. All keys share 3.8 MB of matrices, which are expanded in 14 ms. Starting from nothing, a verifier needs 35 ms altogether.

**The catch.**

- **It is slow.** It takes about 26 times as long as the Ascon VRF to prove, and 12 times as long to verify.
- **It is for keys that make many proofs.** Its key breaks even after 33 proofs against LaV, and after about 125 against the Ascon VRF.
- **One LWE instance has a 192-bit modulus,** of the size used in homomorphic encryption. The reduction draws on seven million scalar samples from it. Section 3 shows where the bits go.
- **The construction has had little study.** Section 3 and the last section give the evidence for it: the proofs and our own attacks.

**Against ECVRF.** In ECVRF the value is exactly linear in the key and the challenges lie in a field, which is why one response is enough. Our value is roughly linear, and the verifier reconstructs the repetitions that replace the field. This brings back arbitrary inputs, statelessness, a transparent setup, cheap evaluation and uniqueness against an owner limited only in hash queries, in return for eleven times as many bytes. The design gives up the small key, the speed, blinding (evaluation on an input hidden from the owner) and one-round sharing (evaluation in one round by a committee that shares the key).

## 3. The design

Everything lives in Z[X]/(X^256 + 1), and all secrets and noises are ternary. The first secret has exactly 512 nonzero coefficients of 768. The public key is a chain of *layers*, each of which encrypts the next secret under the last.

In the table, the rank of a secret is its number of ring elements. Layers 1 and 2 encrypt the next secret several times, at different *scales*: the secret is multiplied by the modulus divided by successive powers of a small base, and from each scale the verifier reads one digit of the next response in that base. Layers 3 to 6 split responses by zeros, as in the toy. The *binding rows* of layer 7 expand nothing, and serve to tie all the responses to one k.

| Layer | Encrypts | Modulus | Responses after it | Key, kB | Block size; margin in bits |
|-|-|-|-|-|-|
| 1 | rank 4 under rank 3, at six scales | 2^15 | 1 | 12 | 449; 10.1 |
| 2 | rank 9 under rank 4, at four scales | 2^20 | 1 | 23 | 461; 14.8 |
| 3, 4, 5 | rank 9 under rank 9, with three zeros to a coefficient | 48 bits | 4, 16, 64 | 166 | 443; 10.8 |
| 6 | k, of rank 36, with one zero to a coefficient | 48 bits | 128 | 111 | 443; 10.8 |
| 7 | zero under k, in eight *binding rows* | 48 bits | | 12 | 455; 14.3 |

The last column is *computed* by [our lattice estimator](../../model/lattice.py), and its last entry covers the function too. The block size is the one that lattice reduction needs in the primal attack. For comparison, the published block sizes for the LWE instances of ML-KEM-512 and ML-DSA-44 are 406 and 423 (*quoted*). [The public lattice estimator](../../model/lattice.md#against-the-public-lattice-estimator), in three settings, puts our instances' smallest margin at 10.2 to 11.5 bits. All these costs are heuristic, and the least margins exceed ten bits by less than the error of the costs.

As in the toy, each response has its *test*, a comparison of leading digits. Since the tests drop the lower digits, they cannot see a small enough error in a claim, and the tests' *slack* is the bound on that error. The function rounds several inner products with k, called *scalars* or samples, and their *places* are binary digits.

The scheme differs from the toy in four details.

**Roundings can go wrong, and that would leak.** Layers 1 and 2 have small moduli, so this happens often. Their 18,688 roundings get Gaussian masks, which the walk moves along with the response. A coded *hint* then corrects each one. The 1.6 million later roundings get no masks. The walk changes each coefficient of c by at most one, so it shifts them by at most 128 units in millions, and most by one or two. The prover just restarts if one ends within that public *guard band* of a boundary, as in ML-DSA. With the walk's own rejections, a proof takes 3.0 attempts.

**The tests must fix k.** Each test also commits to the binding rows' leading digits. Their matrix is hashed from the rest of the key. A proof is so short that, by counting, all the responses that it can ever expand to leave only one k. This is *binding by length*.

**The owner chooses c, apart from its parity.** By using multiples of 3 it can shift a claim by 1/3. So |c| ≤ 8, and the output rounds J·v, where J = lcm(1, 3, …, 15). This is ECVRF's clearing of the cofactor.

**The claim is as long as it needs to be.** It has four scalars, which give 34 bits each. It is the shortest prefix that is clear of a boundary by more than the tests' slack. So almost nothing of a sample's low places is ever shown, and the scheme needs no noise of its own.

### What is proved

The five items below summarise Theorems 1 to 5 of [proofs.md](proofs.md), in that order.

Let W be the attacker's work on the hash, scaled so that key search on AES-128 succeeds with probability W/2^128, classically or quantumly. W counts the honest parties' queries too.

1. **Uniqueness.** Every string offered as a key fixes one function, except for a 2^-2751 fraction of the hashed matrices. Any other output is accepted with probability at most W/2^128. Guessing the challenge attains this ([in Lean](../../lean/Vrf/Lattice/Witness/AnyKeyClaims.lean), within a factor of 8, for a classical attacker), so the margin does not apply here.
2. **Unbiasability.** Those functions' outputs are independent and uniform, so an owner can only try keys and inputs, or withhold.
3. **Completeness.** An input fails with probability below 2^-132, and even an attacker who knows the seed finds a failing one with probability at most W/2^132. For all but a 2^-132 share of keys and inputs, an attempt succeeds with probability at least 0.17.
4. **Pseudorandomness.** After N ≤ 2^64 classical requests for outputs or proofs, the advantage is at most twice the sum of seven module-LWE advantages, √(W/2^135) and (N + 1)/2^99. For a classical attacker the root may be dropped, leaving W/2^135. The bound includes the sampler's 128-bit precision, and all that SPEC.md lets the prover's timing show.
5. **Strong unforgeability.** Under the same assumption, a stranger makes or alters a proof with probability at most W/2^128 plus the sum of item 4, root and last term included, taken once.

**What the bound on pseudorandomness gives.** The seven advantages use up to four bits of the margin, if they are linear in cost. One reduction is so slow that it uses all of its instance's margin. Keeping ten bits there, by reducing from an instance of 180 bits in place of 192, changes nothing in the scheme, but **the last term becomes (N + 1)/2^90,** which with the factor of two is about 2^-25 after 2^64 proofs. None of our attacks comes near that. The root grows as large at W = 2^83.

**Where the 2^-90 comes from.** The function has no noise, but the reduction's LWE samples do, and it cannot answer a request whose claim that noise would change. At rank 36 the margin allows it a modulus of 180 bits. The noise takes 13.4 of them, and a typical claim 67.5. Four scalars, two sides and about 66 lengths of claim take nine more, which leaves 90. The sampler's precision adds only 2^-100.

**Bringing it to 2^-128 costs no bytes of proof.** Each further rank of k buys five bits, for 3 kB of key. Rank 44, a modulus of 2^224 for the value and a 160-bit sampler give 2^-128 a request, with the factor of two (proved in proofs.md, section 9) and the same margin (*computed*). The key takes 347,904 B, and proving and verifying take about 120 and 21 ms (*estimated*). SPEC.md does not cover this set. Section 9 of proofs.md lists what changes, and tight_vectors.json holds its test vectors. Against a quantum attacker the root then dominates, and is about 2^-33 at the work of 2^64 proofs (W = 2^67). Against a classical attacker the terms beside the module-LWE advantages are then about 2^-64. The reductions simulate every proof, at about 2^40 gates each, so those advantages, if they are linear in cost, come to about 2^-110 a proof, or 2^-46 after 2^64 proofs (*estimated*).

**Categories 3 and 5.** With the slowest reduction paid for in the same way, the last term is (N + 1)/2^93, or about 2^-28 after 2^64 proofs, and completeness is proved to 2^-128 or 2^-130, the chance of a bad key. A search for a failing input adds W/2^194 or W/2^258 to that (proofs.md, section 8). At category 5 the 32-byte seed holds the root at √(W/2^255), so the bound on pseudorandomness is [void](../../lean/Vrf/Lattice/Witness/Void.lean) from W = 2^253 and the bound on unforgeability from 2^255, below that category's 2^256, and the margin does not apply to them.

**Many keys.** The bounds on pseudorandomness and unforgeability cover a single key. [A hybrid argument](../../lean/Vrf/Lattice/Statement/Many.lean) handles n keys with no corruption by summing n such bounds, each at a larger W. After 2^64 proofs in all, at 2^-90 for each request, the sum gives no guarantee from 2^25 keys upward, however little the attacker works. At W = 2^128 it gives none from [6 keys](../../lean/Vrf/Lattice/Witness/Void.lean), or 64 against a classical attacker, and the n sets of module-LWE advantages, if they are linear in cost and the margin is kept, add up to 1 at about 2^7 keys. Because every key uses the same matrices in layers 1 to 6, an attacker's lattice reduction could be reused across them. The estimator's rough allowance for 2^64 such keys leaves the margins of those layers as they were (*computed* in [analysis/s-lattice.md](../../analysis/s-lattice.md)).

**The hash.** All these bounds model SHAKE128 as an ideal oracle. Against quantum calls to an ideal permutation, the bound on the sponge's distance from such an oracle after 2^64 proofs is only about 2^-4 ([proofs.md](proofs.md)).

**Composition.** We do not claim security under composition.

### Constant time

A Gaussian is drawn by scanning a table once or twice, and each step of the walk computes three fixed-point exponentials. The walk moves the prover's *state*, which consists of the challenge, the response and the masks of layers 1 and 2. Once the walk is over, the *guard* checks that no unmasked rounding has ended within its guard band. No part of the computation depends on which roundings lie near a boundary until the state has passed the guard. Beyond the guard the state is public. The entropy coder, which packs the challenge, the response and the hints into the proof, may therefore branch. The input and the claim count as public too, so an output that must stay secret should be computed with Evaluate, the algorithm of [SPEC.md](SPEC.md#4-the-function-and-the-claim) that gives the output without a proof. All of the prototype's arithmetic is on integers, done with the AVX-512 IFMA instructions where the processor offers them and with plain 32-bit products elsewhere. On some Intel cores the time of such products [depends on their operands](../../../000002-fast-p521-p384/writeup/13-constant-time.md#mxcsr-dependent-timing) unless all exception flags of the register MXCSR are set, so key generation, evaluation and proving set them and restore the caller's value. The prototype does not wipe secrets. That it runs in constant time is [tested](#tests-and-attacks) and not proved.

Code that calls the prototype is also responsible for three of SPEC.md's requirements: that a public key has the right length, that `parse` accepted it, and that the key passed to `prove` is the seed's own. The types of the Rust implementation enforce all three.

### Tests and attacks

Every result below is *measured*. run.sh builds the C program and writes the outputs that runs.toml names; calc.py prints the computed and estimated figures. To rerun the commands listed in [runs.toml](runs.toml), run `python3 run.py designs/d-lattice` in the note's folder.

- **Honest runs.** Each of the 2,000 proofs was made under a different key, and all of them verified. For the twelve category 1 proofs of vectors.json, ref.py (the Python reference implementation) and the C program produce identical bytes, whether the C program is built for baseline x86-64, AVX2, AVX-512 or IFMA. In the AVX2, AVX-512 and IFMA builds, arithmetic on extreme inputs gives the same results as the schoolbook method. A further implementation, in cleanroom/, was written using only SPEC.md and its vectors. It reproduces every test vector in all three categories, and with five parameters changed it also reproduces the vectors of the set of rank 44.
- **Alterations.** Not one of the 7,080 single-bit changes to a proof passed verification.
- **Shifts.** A cheating owner that moves its claim by 1/3 passes verification, and the output is unchanged. The same cheater had no success with shifts of 1/2, 1/17 and 1/7,681, or with a shift that moves J·v by one step of the output's rounding.
- **A key that encrypts k + 1/2.** The owner can choose its signs so as to get responses for k or for k + 1. When we let the owner choose the binding matrix as well, this gave it a *fork*: two accepted outputs for one input. Hashing the matrix, as specified, left the owner with no fork.
- **Leaks.** Throughout 776,519 steps, two statistics along the secret remained within 0.2 standard errors of their targets, whereas on the rejected walks they were off by 5 and 6. A simulator using a uniform key made proofs of the predicted length.
- **Branches and addresses.** MemorySanitizer, run with every secret tainted, found no secret-dependent branch or address in key generation, evaluation or proving, with IFMA or without. Since it does not follow a secret through a carry, the source spreads the taint over entire numbers after the draws and at the end of each transform, row of products and wide product. The checker then stops on each of nine controls: four planted branches, and five public values left marked secret. Valgrind found nothing in the AVX2 build either ([blind spots](../../code/taint/README.md)). Tracing every branch and address of evaluation and of the full prover under 120 keys, with and without IFMA, showed only the dependence that SPEC.md allows ([analysis/s-lattice.md](../../analysis/s-lattice.md#tests-and-attacks)).
- **Instructions.** The object code for four processor types has no floating-point or division instruction. Compiled by clang 18 for Cascade Lake, the optimised machine code of the sampler, the walk, a layer of ring products and the value executed the same 3,656,432 instructions under two keys, one of which had a walk rejected (taint.out).
- **Timing.** Timed on all-zero and on random secrets, the sampler, ring products, the value, the walk and the guard showed no difference, in a test that detects a planted delay of 1% of a call, or of half a call in one case of 16.

For constant time, the hash library, power and faults are not examined here.

## 4. Where the costs come from

The response and challenge by themselves amount to 755 B. Giving up the margin would save 48 B (*computed*), and we keep it because the estimator is heuristic.

A layer that splits by r has r rows for each element, so splitting by 128 uses 14 altogether. Guard bands determine the 48 bits, which determine the rank. The time is spent on 128 responses of 9,216 coefficients, and about an eighth of it goes to hashing (*estimated*).

The proof of uniqueness, [Theorem 1 of proofs.md](proofs.md#1-uniqueness-and-unbiasability), treats the decompression through layers 1 to 6 as an arbitrary map. It allows any decompression of the same length and range that does not read the binding rows, the input or the claim, as long as the binding matrix is hashed from all of the key that it does read. So a better one can replace layers 1 to 6 without risk to uniqueness. Lean proves [the count](../../lean/Vrf/Lattice/Statement/Binding.lean) for any such decompression, and the rest of the theorem for this one.

## 5. Prior art

Encrypting the long secret under a short one is borrowed from the [self-contained votes](../../../000001-threshold-ml-dsa/ideas/seeds/self-contained-votes.md#public-keys-as-key-switching-keys) of note 000001, on threshold ML-DSA, and follows key switching (2011/344) and 2021/1397, Appendix A.3. Turning one response into another is done with the rounding and lifting of Boyle, Kohl and Scholl (2019/129), which the algebraic homomorphic MACs of 2024/2073 use in much the same way. Splitting resembles succinct VOLE (2024/814).

Using rounding instead of noise goes back to 2011/401, and LaV (2022/141) builds a VRF on it. A verifier that refuses values near a rounding boundary appears in Waters' hidden-bits generator (2024/340). Soundness by counting is argued as in 2017/916, and cross-multiplying two responses to fix one secret is as in LB-VRF (2020/1222) and in Lyubashevsky and Neven (2017/122).

The walk's step is exactly Gärtner's (2024/2052, section 3.2). [Note 000012's sweep](../../../000012-pq-zcash/notes/keys/rerandomisable-lattice-signatures.md#3-a-sweep-sampler-for-cosets) reaches prescribed parities through a different step, one that allows crude tables. Lithium (2026/1790) already runs Gärtner's walk in constant time within a signature of 1,187 B, and includes an analysis of its precision and the same kind of coder. This design adds splitting by zeros, and unit steps that let guard bands stand in for masks.

## Further analysis

[analysis/s-lattice.md](../../analysis/s-lattice.md) repeats the computation of the sizes and security levels, and its measured times are 83 / 16 ms. Its separate implementation reproduced the test vectors and verified every one of 300 fresh proofs drawn from six of the lattice VRF's sets. Every proof with an altered and recoded hint failed to verify, and the C verifier was still exact on hostile keys.

Our attacks on the design are in [analysis/a-lattice.md](../../analysis/a-lattice.md). On a toy checked exhaustively, not one of 600 cases beat the bound of Theorem 1, on uniqueness, and six million toy proofs matched the simulator. **J must track the bound on c in any retuning.** Raising that bound from 8 to 9 lets in the denominator 17, which J does not clear, and at full size it led to three outputs for a single input.

Those attacks do not cover [the set with 2^-128 a request](../../analysis/s-lattice.md) (finding 6). Its 60 proofs all verified in Python.

The security levels of the lattice problems are heuristic, and the allowance for many keys is rough.
