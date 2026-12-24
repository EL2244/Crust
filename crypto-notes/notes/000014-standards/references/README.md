# Agreement with outside specifications

Each of the three folders below proves that definitions in the library equal those in another project's Lean specification of the same document, on the inputs named in the theorems and collected in [the table below](#what-is-proved). On these inputs a misreading survives only if both sides made it. If the outside definition takes fewer inputs, bounds a loop or supplies a default, the theorem states the condition. The statements go from bytes to bits by the conversions in [Basic](../lean/Standards/Basic.lean).

| Folder | Outside specification | Needs besides Lean 4.34.1 and [`LEAN435`](../REQUIREMENTS.md) |
|---|---|---|
| [verified-garbage](verified-garbage/Agree/) | [pyca/verified-garbage](https://github.com/pyca/verified-garbage), `lean/VerifiedGarbage/Spec` | Mathlib |
| [symcrypt](symcrypt/Agree/) | [microsoft/SymCrypt](https://github.com/microsoft/SymCrypt), `SymCRust/lean/Spec` | Mathlib, Aeneas |
| [wychelean](wychelean/Agree/) | [rozbb/wychelean](https://github.com/rozbb/wychelean), `Wychelean` | Mathlib |

wychelean keeps close to the texts and is a pleasure to lay beside them. It reaches places that the other two leave: strings of any number of bits in SHA-2 and ML-DSA, KECCAK-p at every width, TurboSHAKE, and X25519 defined by the group law. Its Keccak, SHA-3 and ML-KEM are adapted from SymCrypt's, so on these the two count as one reading, and its TurboSHAKE and ML-DSA use that sponge.

## How to check

    NANODA=6 verified-garbage/check.sh
    symcrypt/check.sh
    wychelean/check.sh

Each script fetches the outside files, builds, and runs the repository's [checks on proofs](../../../tools/lean/README.md) on them as on the library's files (axioms, loops against `basis.txt`, statements against `claims.lock`, a replay in Lean's kernel and one in two other kernels). `NANODA` is the number of threads of nanoda. With six, the first check takes about 3.4 processor-hours and 23 GB; with one, the default, it needs more than 57 GB. A separate script, `mutants.sh FOLDER`, then applies the small wrong changes of `FOLDER/mutants` to the outside files. Each of these changes must break a proof. A line of `mutants` gives a place in the pinned file and the text to put there.

## What is pinned

`pins.tsv` gives the repository, the commit and the SHA-256 of each outside file. The verified-garbage files are written for Lean 4.36 and build unchanged. The SymCrypt files are written for Lean 4.31 and import the Lean library of Aeneas, which [tools/aeneas](../../../tools/aeneas/get.sh) pins and ports to Lean 4.34.1. On a machine with no network, `ARCHIVE` names both archives that it takes, separated by a space. `symcrypt/cuts.tsv` removes from SymCrypt's files five lemmas that no definition uses and two evaluated examples.

The wychelean files are those of its main branch together with ML-DSA, which is a pull request at the pinned commit. They are written for Lean 4.36. `wychelean/cuts.tsv` touches no definition: it replaces two short proofs, gives one more lemma to the tactic that bounds indices, and removes two evaluated examples and an import of lemmas.

## What the theorems rest on

The theorems use Lean's three standard axioms and no other. Some outside definitions bound a loop, and some have `while` loops.

- **Bounds that are arguments.** verified-garbage's Algorithm 7 of FIPS 203, Algorithms 7 and 29 to 31 of FIPS 204 ([Loops](verified-garbage/Agree/Loops.lean)), step h of RFC 6979 and search for a Diffie-Hellman key take a bound as an argument, and the theorems quantify over all bounds. Its generation of RSA keys reads one finite string of random octets, and the theorems hold for any string that is long enough.
- **Bounds that suffice.** In verified-garbage, the `ntz` of RFC 7253 halves `n` at most `n` times, a round of the Miller-Rabin test squares fewer times than the candidate has bits, and the inner loop in Algorithm 21 of FIPS 204 computes its number of passes in advance. [Rfc7253](verified-garbage/Agree/Rfc7253.lean), [Primality](verified-garbage/Agree/Fips186/Primality.lean) and [Encoding](verified-garbage/Agree/Fips204/Encoding.lean) prove that these bounds are enough.
- **Bounds in Aeneas's ranges.** SymCrypt's definitions take from Aeneas the type of bytes and three kinds of range for loops. A loop over a range stops after a number of steps that it computes from the range. [Ranges](symcrypt/Agree/Ranges.lean) proves that the number suffices for every range of each kind.
- **Lean's `while`.** Algorithm 7 of FIPS 203 in SymCrypt and wychelean, and Algorithms 7, 21 and 29 to 31 of FIPS 204 in wychelean, have a `while` loop, which Lean defines through the partial function `repeatM`. The kernel's only fact about it is that it is a fixed point of the loop's body, if one exists. This pins down its value where the loop ends; elsewhere the theorems that rest on it claim nothing. The loop of Algorithm 21 always ends.
- **Lean's iterators.** wychelean's inverse cipher of FIPS 197 lists its rounds with an iterator, which has an opaque value where a loop is not well-founded. Lean's library proves that this one is.

## What is proved

"Theirs" refers to the outside definition and "ours" to the library's. Because the outside specifications are written for implementations, some omit options or leave the check of lengths to the caller. The last column marks where the theorems end. Hash functions *agree* if they give the same digests on bytes. In RFC 8032, the *multiplied* equation has the cofactor, while the *plain* one lacks it.

| Document | Outside | Theorems | Inputs |
|---|---|---|---|
| FIPS 202 | verified-garbage | [Fips202](verified-garbage/Agree/Fips202.lean) | SHA-3 and SHAKE on whole bytes; the step mappings and KECCAK-f at width 1600; the sponge at rates of whole bytes |
| FIPS 202 | SymCrypt | [Fips202](symcrypt/Agree/Fips202.lean) | SHA-3, SHAKE and RawSHAKE on all bit strings; KECCAK-p at width 1600 up to 24 rounds; capacities below 1536 |
| FIPS 202 | wychelean | [KECCAK-p](wychelean/Agree/Fips202/Permutation.lean), [sponge, SHA-3, SHAKE](wychelean/Agree/Fips202.lean), [their incremental sponge](wychelean/Agree/Fips202/Stream.lean) | KECCAK-p at all seven widths and for any number of rounds; the sponge at width 1600, at every rate; SHA-3 and SHAKE on all bit strings; any calls that absorb followed by any calls that squeeze |
| RFC 9861 | wychelean | [KP, TurboSHAKE128, TurboSHAKE256, their incremental interface](wychelean/Agree/Rfc9861.lean) | all messages, separators and lengths; theirs has no default separator and no KangarooTwelve |
| FIPS 180-4 | verified-garbage | [padding, parsing, schedule, compression, the seven hash functions](verified-garbage/Agree/Fips180.lean) | messages of whole bytes, below 2^64 or 2^128 bits |
| FIPS 180-4 | wychelean | [padding, parsing, schedule, compression, SHA-256, SHA-512](wychelean/Agree/Fips180.lean) | all bit strings below 2^64 or 2^128 bits |
| RFC 2104 | verified-garbage | [HMAC over any hash functions that agree](verified-garbage/Agree/Rfc2104.lean) | keys and texts within the limit of the hash function |
| FIPS 198-1 | verified-garbage | [HMAC, also over each function of FIPS 180-4](verified-garbage/Agree/Fips198.lean) | the same, in whole bytes |
| RFC 5869 | verified-garbage | [Extract, T, Expand and its refusal](verified-garbage/Agree/Rfc5869.lean) | all that the text admits |
| RFC 7693 | verified-garbage | [constants, words, G, F, padding, BLAKE2b, BLAKE2s, the functions of section 4](verified-garbage/Agree/Rfc7693.lean) | all lengths of keys, digests and messages that 2.1 admits, which theirs does not check; theirs has no object identifiers |
| RFC 9106 | verified-garbage | [range of the inputs, H', GB, P, G, indexing, passes, the tag](verified-garbage/Agree/Rfc9106.lean) | the three types, on all inputs that 3.1 admits |
| RFC 7748 | verified-garbage | [decoding, encoding, ladder, X25519, X448, base points](verified-garbage/Agree/Rfc7748.lean) | all strings of 32 or 56 bytes |
| RFC 7748 | wychelean | [curve and twists, decoding, encoding, X25519, public keys](wychelean/Agree/Rfc7748.lean) | all strings of 32 bytes. Theirs is a multiple in Mathlib's group of points, on the curve or on its twist by any nonsquare |
| FIPS 203 | verified-garbage | [Algorithms 3 to 18 and the check of 7.2](verified-garbage/Agree/Fips203.lean) | the three parameter sets, on all inputs of the right lengths. Their Algorithm 7 stops after a given number of iterations: each result of theirs is ours, and each of ours is theirs for all large enough bounds |
| FIPS 203 | SymCrypt | [Algorithms 3 to 6 and 8 to 12](symcrypt/Agree/Fips203/Arithmetic.lean), [XOF and Algorithm 7](symcrypt/Agree/Fips203/Sampling.lean), [Algorithms 13 to 21 and the key checks](symcrypt/Agree/Fips203.lean) | the three parameter sets, on all inputs on which Algorithm 7 ends, since theirs has no stated value otherwise; one call of Absorb; random bytes that are not NULL |
| FIPS 203 | wychelean | [Algorithms 3 to 6 and 8 to 12](wychelean/Agree/Fips203/Arithmetic.lean), [XOF and Algorithm 7](wychelean/Agree/Fips203/Sampling.lean), [Algorithms 13 to 21 and the key checks](wychelean/Agree/Fips203.lean) | the three parameter sets, on all inputs of the right lengths on which Algorithm 7 ends; random bytes that are not NULL. Theirs has no check of key pairs |
| FIPS 204 | verified-garbage | [notation, Algorithms 9 to 28](verified-garbage/Agree/Fips204/Encoding.lean), [29 to 34](verified-garbage/Agree/Fips204/Sampling.lean), [35 to 48](verified-garbage/Agree/Fips204/Arithmetic.lean), [1 to 3 and 6 to 8](verified-garbage/Agree/Fips204.lean) | the three parameter sets, messages of whole bytes and all other inputs of the right lengths, with bounds on loops as for FIPS 203, which are also the limits of Appendix C. Theirs leaves the check of lengths to its caller, and has no pre-hashing and no Algorithm 49 |
| FIPS 204 | wychelean | [notation, Algorithms 9 to 28](wychelean/Agree/Fips204/Encoding.lean), [29 to 34](wychelean/Agree/Fips204/Sampling.lean), [35 to 48](wychelean/Agree/Fips204/Arithmetic.lean), [1 to 3 and 6 to 8](wychelean/Agree/Fips204.lean) | the three parameter sets, messages that are any bit strings and all other inputs of the right lengths on which the loops end; Algorithm 12 on whole bytes, and encodings of coefficients and hints in the ranges of the text; random bytes that are not NULL. For a long context string their verification gives ⊥, as printed, and ours false. Theirs has no pre-hashing, no form with μ as input and no Algorithm 49 |
| FIPS 197 | verified-garbage | [field, S-boxes, transformations, key expansion, cipher and inverse](verified-garbage/Agree/Fips197.lean) | all blocks, schedules and numbers of rounds; keys of 16, 24 or 32 bytes |
| FIPS 197 | SymCrypt | [the same, and the equivalent inverse cipher](symcrypt/Agree/Fips197.lean) | all blocks, keys and schedules of the three sizes |
| FIPS 197 | wychelean | [field, S-boxes, transformations, key expansion, cipher and inverse](wychelean/Agree/Fips197.lean) | their Rijndael with blocks of 128 bits: all blocks, schedules and numbers of rounds; keys of 16, 24 or 32 bytes |
| SP 800-38A | verified-garbage | [ECB, CBC, CFB, OFB, CTR, the incrementing function and counter blocks](verified-garbage/Agree/Sp80038a.lean) | any cipher on whole bytes and nonempty messages of whole bytes; CFB with segments of 8 bits or a block; CTR with blocks and counters of 128 bits; ECB over their TDEA. Theirs also take the empty message and, in CFB, a short last segment |
| SP 800-38A addendum | verified-garbage | [CBC-CS1 and CBC-CS2, against their CBC](verified-garbage/Agree/Sp80038aAdd.lean) | whole blocks of 128 bits only, since theirs has no ciphertext stealing |
| SP 800-38B | verified-garbage | [subkeys, padding, chaining, CMAC, VER](verified-garbage/Agree/Sp80038b.lean) | any cipher on 64 or 128 bits, messages and MACs of whole bytes, MACs of at most a block; VER as the comparison with their MAC |
| RFC 4493 | verified-garbage | [subkeys, padding, AES-CMAC, truncation, Verify_MAC](verified-garbage/Agree/Rfc4493.lean) | all keys and messages; truncation to whole bytes |
| SP 800-38C | verified-garbage | [conditions on lengths, formatting, counter blocks, the two processes](verified-garbage/Agree/Sp80038c.lean) | any cipher on 128 bits, the functions of Appendix A and all inputs that A.1 admits; theirs checks no lengths and takes the tag apart. Both accept the empty payload, which step 1 of 6.2 refuses as printed |
| SP 800-38D | verified-garbage | [inc, product, GHASH, GCTR, GCM-AE, GCM-AD, AES-GCM](verified-garbage/Agree/Sp80038d.lean) | whole bytes, supported lengths and the seven tag lengths; theirs checks no lengths and admits six more tag lengths |
| FIPS 186-5 | verified-garbage | [B.1, trial division, Miller-Rabin](verified-garbage/Agree/Fips186/Primality.lean), [RSA primes and keys](verified-garbage/Agree/Fips186/Keys.lean), [conversions, 5.4, ECDSA, EdDSA](verified-garbage/Agree/Fips186.lean) | A.1.3 without the residues modulo 8 of steps 4.3 and 5.3, for lengths from 2048 to 8192 bits in steps of 128 and exponents below 2^32: each prime and key of theirs is ours on the strings that they use. Theirs replaces a base out of range, runs at least 16 rounds and gives up after 5 (nlen / 2) candidates. ECDSA over prime fields with the cofactor 1, on all bit strings and hash functions; where deterministic signing outputs failure, theirs takes the next k. PSS with MGF1 only, and EdDSA as for RFC 8032. Theirs has no provable or auxiliary primes, Lucas test, A.3.1, A.3.2 or HashEdDSA |
| SP 800-186 | verified-garbage | [P-192 to P-521 and secp256k1, group law, inverse, conversions, validation, compression](verified-garbage/Agree/Sp800186.lean) | Weierstrass curves over prime fields, with coordinates as strings of their length. Theirs have no cofactor and leave out the multiplication by n, so full validation is for curves of prime order |
| SEC 1 | verified-garbage | [conversions, encodings of points, key pairs, validation, Diffie-Hellman, ECDSA](verified-garbage/Agree/Sec1.lean) | the same curves, all strings, keys in range and hash functions that agree, for n not a power of two. Their keys are uncompressed, their signing is one turn of the loop, and their decompression refuses the octet 03 for y = 0, as SP 800-186 does |
| SP 800-56A | verified-garbage | [parameters, validation, key pairs, the Diffie-Hellman primitive and schemes over GF(p)](verified-garbage/Agree/Sp80056a/FFC.lean), [the same on curves](verified-garbage/Agree/Sp80056a/ECC.lean) | all parameters with an odd p and the curves above, keys in range, all public values; the schemes as their primitive followed by any key derivation. Their search for a key is 5.6.1.1.4 on approved parameters, with each candidate less one as the random string and a bound on the candidates. Theirs has no MQV, binary curves, key derivation or key confirmation |
| RFC 3526 | verified-garbage | [primes, generators, lengths of exponents](verified-garbage/Agree/Rfc3526.lean) | the groups of 2048 to 8192 bits |
| RFC 7919 | verified-garbage | [groups, peer check, the client's last step, ranges of exponents](verified-garbage/Agree/Rfc7919.lean) | the five groups, and all numbers for the checks. Theirs has no negotiation, takes the exponent 1 and does not set the first bit of a short exponent |
| RFC 8017 | verified-garbage | [conversions, primitives, checks of keys](verified-garbage/Agree/Rfc8017/Primitives.lean), [MGF1 and the four schemes](verified-garbage/Agree/Rfc8017.lean) | keys of two factors, valid or not, with an odd modulus of 512 to 8192 bits and an odd exponent from 3 to 2^33 - 1, beyond which theirs refuses; all hash functions that agree, within their limits. Theirs withholds a result that the public key does not undo, which no key pair causes. Where PKCS1-v1_5 decryption refuses the padding, theirs gives a derived message |
| RFC 5116 | verified-garbage | [the four algorithms, against their GCM and CCM](verified-garbage/Agree/Rfc5116.lean) | all keys and all inputs within the limits of section 5; theirs has no interface, nonce formation or registry |
| RFC 8018 | verified-garbage | [INT, F, PBKDF2 and its refusal, also over HMAC; the HMAC and AES-CBC schemes](verified-garbage/Agree/Rfc8018.lean) | any pseudorandom function, and all inputs within its limits. Theirs also takes c = 0 and dkLen = 0, and has no PBKDF1, padding, PBES1, PBES2, PBMAC1 or syntax |
| SP 800-132 | verified-garbage | [Int, T, PBKDF and its error indicator, against their PBKDF2](verified-garbage/Agree/Sp800132.lean) | positive C, salts of whole bytes, keys of any number of bits; over FIPS 180-4, passwords of whole bytes. For C = 0 the text gives zeros and theirs the key for C = 1 |
| RFC 7914 | verified-garbage | [parameters, Salsa20/8 core, scryptBlockMix, Integerify, scryptROMix, scrypt and its refusals](verified-garbage/Agree/Rfc7914.lean) | all parameters, and all passphrases and salts within the limit of SHA-256 |
| RFC 5297 | verified-garbage | [notation, counter, S2V, CTR, SIV-ENCRYPT, SIV-DECRYPT, the nonce-based form](verified-garbage/Agree/Rfc5297.lean) | whole bytes, keys of 32, 48 or 64 bytes, at most 126 strings of associated data; theirs takes any number |
| RFC 7253 | verified-garbage | [notation, HASH, Offset_0, OCB-ENCRYPT, OCB-DECRYPT, OCB with AES](verified-garbage/Agree/Rfc7253.lean) | whole bytes, nonces of at most 15 bytes, tags of at most 16 |
| RFC 8032 | verified-garbage | [Ed25519](verified-garbage/Agree/Rfc8032/Ed25519.lean), [Ed448](verified-garbage/Agree/Rfc8032/Ed448.lean): encodings, group operations, keys, signing, verification | the schemes Ed25519 and Ed448, on all keys, contexts, messages and signatures of the right lengths. Their Ed448 checks the multiplied equation. Their Ed25519 decodes as 5.1.3 and checks the plain equation with k reduced, as section 6 does, which is the plain equation of 5.1.7 for keys in the subgroup of B |
| RFC 6979 | verified-garbage | [Weierstrass curves](verified-garbage/Agree/Curve.lean), [conversions, the signature for a given k, steps b to h](verified-garbage/Agree/Rfc6979.lean) | ECDSA over prime fields, all keys in range, hash values of whole bytes and hash functions that agree. Their step h stops after a given number of candidates: each signature of theirs is ours, and each of ours is theirs for all large enough bounds |
| RFC 8439 | verified-garbage | [quarter round, block function, ChaCha20, Poly1305, key generation, the AEAD, in words and pseudocode](verified-garbage/Agree/Rfc8439.lean) | all keys and nonces; messages within the 32-bit block counter, which their encryption lets wrap; lengths up to P_MAX and A_MAX, which theirs does not check |
| RFC 8439 | wychelean | [quarter round, block function, ChaCha20, in words and pseudocode](wychelean/Agree/Rfc8439.lean) | all keys and nonces, and messages within the 32-bit block counter, a condition that both sides have; theirs has no Poly1305 or AEAD |
| RFC 8645 | verified-garbage | [parallel and serial keys, and each section of the ACPKM modes, against their HKDF, CTR, GCM, CBC, CFB and CMAC](verified-garbage/Agree/Rfc8645.lean) | whole bytes and the parameters of the text; blocks of 128 bits for keys, counters and GCM, 64 or 128 for OMAC, all sizes for CBC and CFB. Theirs has no re-keying. The statements say which key and block each section starts from, so a misreading of that is left to the vectors |
| RFC 8452 | verified-garbage | [field, POLYVAL, keys, counter mode, encryption, decryption, the two AEAD algorithms](verified-garbage/Agree/Rfc8452.lean) | all inputs within the limits of 2^36 bytes, which theirs does not check |

## Specifications in other languages

The Cryptol and F* specifications are tested, not proved equal. [run/run.sh](run/run.sh) feeds them those lines of the library's vector files whose operations its two drivers handle, refusals included, and tallies the answers that disagree. Each run opens with lines whose answers have been altered, and none of these may pass.

| Specification | Commit | Run with |
|---|---|---|
| [GaloisInc/cryptol-specs](https://github.com/GaloisInc/cryptol-specs) | 8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c | Cryptol 3.6.0 |
| [hacl-star/hacl-star](https://github.com/hacl-star/hacl-star), `specs` | f557259007db9933442dde10aa995c1b00bd3446 | F* 2026.03.24, extracted to OCaml by [hacl.mk](run/hacl.mk) with KaRaMeL's library at bd2d4fa8a61344042c7cd7a31013d72bfe4568ce |

With copies of the three repositories at these commits in CRYPTOL_SPECS, HACL and KARAMEL, and `cryptol` with Z3, `fstar.exe` and `ocamlfind` on the path:

    mkdir v; for doc in Fips180 Rfc8439; do ../tools/vectors.sh $doc v short long fast; done
    run/run.sh cryptol CRYPTOL_SPECS - $PWD/v/*
    make -C HACL -f $PWD/run/hacl.mk O=$PWD/built K=KARAMEL
    run/run.sh hacl - built v/*

Each prints, operation by operation, how many lines it ran. The Cryptol run samples the lines of every operation; for all documents below it takes 43 minutes on 16 cores.

| Documents | Cryptol | HACL* |
|---|---|---|
| FIPS 180-4, 202 | all hash functions and SHAKE, on whole bytes | the same without SHA-512/t |
| RFC 7693 | BLAKE2b and BLAKE2s without a key, longest digest | all keys and lengths |
| FIPS 198-1, RFC 2104, 5869 | HMAC with SHA-1, SHA-256, SHA-384, SHA-512; HKDF with SHA-256 | HMAC and HKDF with SHA-1, SHA-2, SHA-3 |
| FIPS 197, SP 800-38A | cipher and inverse; ECB, CBC, CFB, OFB, CTR | cipher and CTR with keys of 128 and 256 bits |
| SP 800-38B, RFC 4493, 5297 | CMAC, and SIV with one string of associated data, for AES-128 | |
| SP 800-38D, RFC 5116 | GCM and GMAC with tags of 96 bits or more | |
| SP 800-38F, RFC 3394, 5649 | KW and KWP | |
| RFC 8452 | encryption and POLYVAL | |
| RFC 10032 | all variants, MACs and streams, on whole bytes | |
| RFC 8439 | ChaCha20, Poly1305, the AEAD | the same |
| RFC 7914 | the Salsa20/8 core, from the double round of Salsa20 | |
| SP 800-90A | CTR_DRBG with AES-256 and no derivation function | HMAC_DRBG with SHA-1, SHA-256, SHA-384, SHA-512 |
| FIPS 186-5, SEC 1, SP 800-56A, SP 800-186, RFC 6979 | parameters, keys, ECDSA with a given k, ECDH and validation on P-192 to P-521 | the same on P-256 and secp256k1, with the encodings of points |
| RFC 7919 | | the five groups, public keys and shared secrets |
| RFC 7748, 8032 | X25519 | X25519; Ed25519 and its operations on points, with verification against section 6 |
| RFC 8017, FIPS 186-5 | primitives, MGF1, PSS with a salt of the digest's length | MGF1 and PSS with SHA-256, SHA-384, SHA-512 |
| RFC 9180 | | the KEMs on P-256 and X25519, four modes, export; sealing with ChaCha20-Poly1305 |
| RFC 8391 | WOTS+, and the hash functions and L-trees of XMSS-SHA2_10_256 | |
| FIPS 203, 204 | ML-KEM; ML-DSA without pre-hashing, on all bit strings, and its Algorithms 9 to 48 without 43 | |

In [the recorded run](../results/references-run.txt), on at most 300 lines of each operation in each document, Cryptol gave the same answer on 8,588 lines and HACL* on 14,485. No answer differed; 258 lines fell outside the types of the Cryptol specifications.
