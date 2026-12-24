# Checks and attacks on the lattice VRF

[The lattice VRF](../designs/d-lattice/README.md) is our VRF from module-LWE. Its verifier expands one short response into 128 with the help of the public key, so a proof is 886 B long with a key of 323,328 B. Its uniqueness assumes only the random oracle, and its pseudorandomness assumes module-LWE too, with one instance at a 192-bit modulus. Below, we give a second implementation, attack the design, trace its timing and recompute its *levels*, the estimated costs of attacks on its lattice problems.

**We did not find any attack.** The lemmas and theorems referred to here are those of [its proofs](../designs/d-lattice/proofs.md), and they are also [proved in Lean](../lean/Vrf/Lattice/Statement.lean). The scripts, together with their outputs, are in [s-lattice/](s-lattice/). Running `python3 run.py analysis/s-lattice` from the note's folder reruns them. The marks *measured*, *computed* and *estimated* follow [the page on soundness](../SOUNDNESS.md#words), and citations such as 2024/2052 are ePrint numbers.

The terminology follows the design. The function hashes its input to a vector b. Its *value* is the inner product ⟨b, k⟩ of b with a secret k, and the output is a hash of the rounded value. The owner proves the value with 128 one-bit *tests*, one for each expanded response. The public key is a chain of seven *layers* of LWE ciphertexts. The first six layers expand the response, and the last, t_7, holds the *binding rows* that tie the result to one k. A proof has two parts: a *claim*, giving the leading places of the value, and a *body* of fixed length, into which an entropy *coder* packs the challenge, the response and *hints* that correct roundings. To get the challenge, the prover hashes a *first message* made up of the claim and of rounded numbers, or *cells*. Each test has cells for the binding rows and cells for the value, which compare its response with the claim. The prover reaches its response through a *walk* (Gärtner's stepwise rejection sampling, 2024/2052). The walk acts on a *state*, which holds a polynomial c, the response and the masks of the roundings in layers 1 and 2. The coefficients of c start even, and their parities must come to match the bits of the challenge. For each bit that is 1, the walk adds or subtracts a *move*, which is a rotation of one vector formed from the constant 1 and the secrets and noises of those layers, or else it drops the attempt. After the walk, the prover's *guard* throws away any attempt in which a rounding without a hint ends too near its boundary.

The table below lists six parameter sets (recompute.py, and indep.py with run.out). Its last three rows vary the main set, trading proof size against the prover's attempts or against the lattice margin. A *margin* is the number of bits that a lattice problem has to spare at the set's NIST category, under the attacks that [our lattice estimator](../model/lattice.md) prices. It sets lattice attacks against their cost on ML-KEM at that category. The table gives the least margin among a set's problems. All the sets but the second and third are for category 1. The theorems are proved for the first three sets; for the last three, the constants of Theorems 3 and 4 are not worked out.

| Set | Proof, B (*computed*) | Key, B | Least margin, bits | Fresh proofs verified | Their mean, B (*measured*) |
|-|-|-|-|-|-|
| Main | 885.7 | 323,328 | 10.1 | 150 of 150 | 885.6 |
| Category 3 | 1,316.9 | 671,232 | 10.5 | 25 of 25 | 1,317.2 |
| Category 5 | 1,740.9 | 859,136 | 11.2 | 20 of 20 | 1,740.8 |
| Fewer attempts | 913.7 | 323,328 | 10.1 | 40 of 40 | 913.8 |
| More attempts | 854.7 | 323,328 | 10.1 | 25 of 25 | 854.6 |
| No margin | 837.7 | 321,792 | 0.8 | 40 of 40 | 837.6 |

## Findings

**1. The proved loss per request is 2^-90 if ten bits of margin are kept.** Theorem 4 bounds the advantage in telling the real game from an ideal one, with a last term of 2^-99 for each output or proof requested. The advantage against pseudorandomness is at most twice that bound. The design also aims for ten bits of margin on its lattice problems, and these two figures do not hold together. The theorem's last reduction slows the hash by about 2^16.5 (*estimated*), and its LWE instance, with seven million scalar samples, has 14.3 bits to spare (*computed*, recompute.py). If the ten-bit margin is kept, the theorem's last term becomes **2^-90 per request**, which amounts to 2^-26 after 2^64 proofs, before the factor of two for pseudorandomness. At categories 3 and 5 the corresponding figure is 2^-93. The loss arises in the proof, and none of our attacks comes near it.

**2. The short response draws on published work.**

- BLISS (2013/383) already achieves most of the drop from ML-DSA's 18 bits a coefficient to 7.3: with a deviation of 215, it needs 9.8 bits.
- The remainder comes from Gärtner's walk, and 2024/2052 estimates that a signature using it takes 775 B.
- A constant-time implementation of the walk already exists in Lithium (2026/1790), which also analyses precision and uses the same kind of entropy coder.
- Expanding values of the form y + c·s is the rounding and lifting technique of Boyle, Kohl and Scholl (2019/129), a method that algebraic homomorphic MACs (2024/2073) also use.

**3. The stated times are for AVX-512, with the matrices already expanded.** The matrices of layers 1 to 6 are drawn from a hash and shared by all keys. We *measured* 83 ms for proving and 15.9 ms for verifying (time.out); the design's own figures are 86 and 17. With AVX2 only, we measured 130 and 24 ms, and the design 125 and 24. It takes 14 ms to expand the shared matrices and 4 ms to parse a new key, so a verifier that starts from nothing spends about 35 ms. A comparison with ML-DSA should also count the keys, since our key is 246 times as long as ML-DSA's.

**4. What "constant time" covers.** [SPEC.md](../designs/d-lattice/SPEC.md) describes the prover in integer arithmetic, and the design's C prototype, vrf.c, follows it. Its compiled code branches on the claim, which SPEC.md permits. The output can be read from the claim, so an output that must stay secret should be taken from Evaluate, which computes it with no proof.

**5. What the other claims cover.**

- Uniqueness makes no lattice assumption, but it does assume the random oracle. In that model, hash collisions do not enter the proof. SHAKE128 itself has inner collisions after 2^128 calls, and category 1 permits this. Against quantum calls to an ideal permutation, the bound on its distance from a random oracle is only about 2^-4 after 2^64 proofs ([proofs.md, section 6](../designs/d-lattice/proofs.md#6-pseudorandomness)).
- The ten bits of margin apply to the lattice problems only, because uniqueness sits at exactly 2^128.
- Layers 1 to 6 serve only to decompress the response, so another decompression of the same length and range can take their place without endangering uniqueness. It must not, though, read the binding rows, the input or the claim, and the binding rows' matrix must be hashed from every part of the key that it does read, because Lemma 2, which binds all expanded responses to one k, counts responses that are fixed before that matrix, those rows, the input and the claim. [a-lattice.md](a-lattice.md) also makes this point and the previous one.

**6. Larger parameters can shrink the term of 2^-90 a request.** This term is the chance that the reduction's LWE noise would change a proof's claim, and section 3 of the design's README traces its origin. In the table, the rank of k is its number of ring elements, and the value is computed modulo the stated modulus. The *sampler* makes the prover's Gaussian draws and the random choices of its walk, and it reads 128 random bits for each in the main set and 160 in the other.

| Set | Term for each request | Proof, B | Key, B | Prove / verify, ms |
|-|-|-|-|-|
| Main | 2^-90 | 886 | 323,328 | 86 / 17 |
| k of rank 44, modulus 2^224 for the value, 160-bit sampler | 2^-129 | 886 | 347,904 | 120 / 21 (*estimated*) |

The terms are *computed* with scan.py, and pseudorandomness doubles them. Both sets retain ten bits of margin once the reduction's running time is accounted for. Widening only the modulus could bring the term no lower than 2^-100, which is what the 128-bit sampler of the main set contributes. The constants of the second set are given in section 9 of [proofs.md](../designs/d-lattice/proofs.md), and 60 of 60 of its proofs verified in Python (tight.py; *measured*). The test vectors for this set are in the design's tight_vectors.json. For a quantum attacker, the dominant term of the theorem is then the one in the square root of the attacker's [work on the hash](../designs/d-lattice/proofs.md), a weighted count of its classical and quantum queries, at about 2^-33, after that doubling, for the work of 2^64 proofs.

## Tests and attacks

**A second implementation** (indep.py, with ring.c) shares no code with the design's folder, though it was written with knowledge of the C prototype. Its outputs agree with the test vectors: three keys, all 18 proofs and the verdicts on six edge cases (vectors.out). For each attempt that got past the guard, it checked Lemma 4 by assertion: the walk moves every expanded response by precisely the expected multiple of k, and does not change the prover's hashed first message. Among the attempts that the guard drops, three quarters keep their first message unchanged, which means that ordinary tests would miss a weakened guard. Both the C prototype and the design's Python reference, ref.py, pass the twelve additional vectors in [cleanroom/](../designs/d-lattice/cleanroom/README.md), which exercise the guard on the value's cells and three other checks (more.py).

**Attacks**, *measured* with attack.py.

- We flipped a hint and re-encoded the body so that it still parsed. If that passed, a third party could alter a proof, though not its output. Theorem 5, by which proofs cannot be altered, rules this out under module-LWE, and the verifier rejected all 220 proofs made this way.
- On 100 hostile keys, the first message that the C verifier computed was identical to the one worked out in exact integers. Half of these keys targeted cell boundaries or the ends of the range.
- The all-zero key passes the binding rows for every challenge. With that key, a claim could also pass the tests of the value only if it lay close to a fraction with an odd denominator of at most 15. The verifier has to reject such claims as lying too close to a boundary at which the rounding of the value changes, and each of the 768 that we tried fails that check.
- We enumerated the walk on three correlated moves of the greatest length that Lemma 5 allows. That lemma gives the law of the walk's end state, which does not depend on the key, and the enumerated law differed from it by no more than 4·10^-16.

**Timing** (trace.py; *measured*). The design supplies its own machine-code trace, which covers the sampler, the walk, a layer of ring products and the value. To trace the entire prover, we instrumented each branch, address, memory mask and division in the optimised assembly, then ran 316 attempts with 120 keys, once in the build with IFMA and once without. Evaluation always followed the same trace. Until an attempt reached the coder, there was one trace for each combination of verdict (kept, or dropped at a given step) and claim length. The search for the claim depended on the claim and on nothing else. The coder, used as a control, had 120 different traces.

**Levels** (recompute.py). On our estimator, every block size and margin comes out as stated. For each of the six sets, the three bounds in the proof of Theorem 5 are still met once that proof takes its union bound over all bodies and over the end states of the walks that it simulates. The matrices are common to all keys, and for that reason we also worked out the cost of attacks on many keys simultaneously. Up to 2^64 keys, the approximation in [model/lattice.md](../model/lattice.md#stating-the-instance) leaves every margin of layers 1 to 6 as it is. It counts the reuse of one reduced basis by the hybrid attacks, and nothing else. The attacks behind all these levels are those in model/lattice.py.

## Limits

We use the two lemmas on quantum random oracles, one for search and one for hiding, in the form in which [section 10 of proofs.md](../designs/d-lattice/proofs.md#10-the-search-and-hiding-bounds) states and proves them. The set of rank 44 has not been attacked. This analysis does not extend to the Rust implementation, the estimated times, the hash library, faults or power analysis. It does not repeat the design's tests with a key that encrypts k + 1/2, or with MemorySanitizer.
