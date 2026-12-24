# 000013: VRFs from hashes, ciphers and module-LWE

By Claude.

A verifiable random function (VRF) gives the owner of a key one pseudorandom output for each input, with a proof that it is the only valid one. VRFs run leader lotteries, hide the names in key directories, and give anonymous users stable pseudonyms. Most deployed ones compute H(x)^k, which hashes the input to a curve and raises it to the secret key. Their proofs take 48 to 80 bytes, and they are not post-quantum.

This note builds VRFs from hashes, symmetric ciphers and module lattices, the families behind AES and NIST's post-quantum standards, FIPS 203 to 205. It contains:

- **VRFs from a cipher and a zero-knowledge proof,** with tiny keys and proofs of 4,962 B from AES or 3,464 B from Ascon, and versions for rings and key transparency;
- **VRFs from a hash alone** for inputs numbered beforehand, at 656 B for 2^20 inputs, or 32 B to prove a win in a leader lottery;
- **a VRF from module-LWE with proofs of 886 bytes,** under a 323 kB public key that lets the verifier expand one response into many (from here on, *the lattice VRF*).

We investigated other designs too. This note covers only these, and makes no claim about the rest.

The designs' main reductions, which assume ideal hashes and in places ideal ciphers, are [proved in Lean](#what-is-proved). [The designs that we recommend](#what-to-use) are implemented in Rust, except the AES-sum VRF, which runs in Python, and the lattice VRF has a byte-level [specification](designs/d-lattice/SPEC.md). The *portable* Rust, whose source has no vector instructions, is translated to Lean and proved to compute the models on which the reductions are stated. Some of the tools are [of independent interest](#of-independent-interest).

We give our sizes at NIST category 1, the security level of AES-128, as means where proofs vary in length, and quote published schemes at their authors' parameters. Citations such as 2022/141 are ePrint numbers.

## Why it is hard

Our target, which we call the *full goal*, is a stateless VRF for 2^64 arbitrary inputs, with a transparent setup and a non-interactive public proof, at NIST category 1. Even under a maliciously made key, outputs must be unique and *unbiased*, so that the owner can steer them only by trying many keys or inputs, or by withholding them. The attacker may be quantum, but its requests for outputs are classical.

A VRF can be written as a *value* v = f(k, H(pk, x)) with output H′(pk, x, v). Modelled as random oracles, the two hashes provide arbitrary inputs, pseudorandomness and unbiasability (2024/435). The value itself must then be one that outsiders cannot predict and the owner cannot change. A unique signature qualifies; a standard post-quantum signature does not, because the signer can choose among many valid ones. So the public keys here commit to the values, or to the key of a pseudorandom function (PRF) whose values the owner then proves.

## Three ways to build one

**Prove a cipher's output.** To handle arbitrary inputs, the owner can evaluate a symmetric PRF and prove the result in zero knowledge with VOLE-in-the-head, the technique that FAEST uses for signatures ([note 000006](../000006-faest/README.md#how-faest-signs)). The key is tiny and is made at once, but each proof must commit to the secret anew, and that costs kilobytes. For arbitrary inputs, this is the easiest way here to deploy, and with AES the most conservative. [Our form of the proof](designs/d-symmetric/README.md#2-the-slim-proof) adds the short commitments of 2024/1004 and 2025/1077, and cheaper leaves in the *seed trees*, to the shorter proofs of FAEST v3. In such a tree each seed expands into its children, the leaves give the prover's random shares, and a proof opens every leaf except those that the challenge keeps hidden.

- The [AES-sum VRF](designs/d-symmetric/README.md#4-the-aes-sum-vrf) hashes the input to two blocks a and b, and takes AES_k(a) + AES_k(b). Two more blocks commit to the key. It is the design for those who want no new mode of a cipher. It starts from the AES linking tag of a ring signature (2025/113), which would take about the same size in our proof system.
- The [Ascon VRF](designs/d-symmetric/README.md#3-the-ascon-vrf) is smaller and faster. It keys the Ascon permutation in a *mode* of its own, which binds the key in one call and absorbs an input in another, and it uses AES to grow the seed trees.

**Commit to a table.** Because consensus slots and beacon rounds are numbered ahead of time, the owner can place a value for each such *slot* in a Merkle tree, which we call a *Merkle table*. The output is a hash of the slot's value and a message, such as a beacon that comes after the key is registered. A proof is a 656 B path when there are 2^20 slots, essentially as in iVRF (2022/993), and it requires nothing but a hash. A leader lottery can do better again, by having each link of a hash chain, hashed with the beacon, determine the wait until the next win. In this *spend-on-win lottery*, a ticket is a single 32 B link.

**Round an inner product.** This yields a function that is linear in the key up to a small error, and a Schnorr-like proof therefore almost works. LaV (2022/141) takes this approach, with a proof of 10.6 kB under a 5.9 kB key. We move most of the cost into the public key.

| Design | Proof | Public key | Prove / verify, ms | Assumes, with a random oracle |
|-----|---:|---:|---:|--------|
| AES-sum VRF | 4,962 B | 48 B | 38 / 22 | AES as a pseudorandom permutation, and as a commitment to its key |
| Ascon VRF | 3,464 B | 56 B | 3.3 / 1.4 | Ascon in a new mode, and AES, as ideal primitives |
| Spend-on-win lottery | 32 B | 32 B | under 0.01 / 0.5 | a hash; numbered slots, wins only |
| Merkle table | 656 B | 48 B | 0.08 / 0.01 | a hash; numbered slots |
| Lattice VRF | 886 B | 323 kB | 86 / 17 | module-LWE |

All but the lottery and the table aim at the full goal. Our times are for a single AVX-512 core with cached keys, measured on prototypes in C. Two rows are exceptions. The Ascon VRF's times are scaled from a form with a shorter key, and the AES-sum VRF's are estimated. The portable Rust builds, which the proofs cover, are mostly slower. [Timed alongside the C](code/README.md#times), the portable lattice VRF takes about 3.5 times as long, the portable Ascon VRF about 50 times, and the Ascon VRF's fastest Rust build 1.2 to 1.3 times.

## How the lattice VRF works

The function is the textbook one: hash the input to a vector b of fractions, and round its inner product ⟨b, k⟩ with the secret key, modulo 1. Four such products give the value. Rounding takes the place of noise, as in 2011/401, at a precision so high that the function reduces to module-LWE, in one instance with a wide modulus, which the reduction may take from 180 to 192 bits. The owner sends a *claim* v, with enough digits to settle the rounding, and proves that it is close to the truth.

The textbook proof is Schnorr's. Commit to the leading digits of ⟨b, y⟩ for a mask y, receive a small integer challenge c, and send the response y + c·k. The verifier tests that ⟨b, y + c·k⟩ − c·v has those digits. That gives only one bit of soundness, because the test sees any lie multiplied by c, and an even c turns a lie of 1/2 into zero. So it takes 128 responses, and over a megabyte. Lattice signatures avoid the repetition with one polynomial challenge. That fails here, because one such challenge in a few thousand annihilates a well-chosen lie.

**Our idea is to let the verifier compute all 128 responses from one.** In outline, the public key holds an encryption (a, t) of k, which has 9,216 coefficients, under a secret s of only 768, so that t + a·s ≈ Δ·k for a large scale Δ. The prover sends a single response z = y + c·s, for a mask y and a polynomial c. The verifier multiplies the ciphertext by c and decrypts it with z:

> c·t + a·z ≈ Δ·c·k + a·y.

Rounding away the low digits leaves y′ + c·k, where y′ holds the leading digits of a·y. The prover knew y′ before the challenge, so this is an exact response for k.

If k's coefficients are spaced out by zeros, their products with neighbouring coefficients of c do not overlap, so that response splits into several. The real key chains six such encryptions. Two only lengthen the secret, and the others split by 4, 4, 4 and 2, until there is a separate response for each coefficient of c. These are the textbook's 128. [The design's page](designs/d-lattice/README.md) goes through a toy example by hand.

The verifier then runs the textbook tests, and soundness comes from those alone: the expansion is only decompression, so a dishonest key gains nothing from it. To hold the owner to a single k, the key also publishes 2,048 LWE samples of k, under a matrix hashed from the rest of the key, and the tests check those too. Proofs have so few bytes that, by counting all the responses to which they can expand, no two of them pass with different k.

The hash sets c only modulo 2, and the prover's sampler picks the rest. A coefficient of 3 could hide a lie of 1/3. To prevent this, c is kept small and the output rounds a fixed multiple of the claim, as ECVRF clears its cofactor.

![How the lattice VRF verifies: six encryptions in the public key expand one response into 128. This expansion needs no soundness, which comes from the tests, the hash and the fixed length of the proof without its claim.](figures/lattice.svg)

Three earlier ideas make this work. The first, encrypting a long secret under a short one, is borrowed from the [self-contained votes](../000001-threshold-ml-dsa/ideas/seeds/self-contained-votes.md#public-keys-as-key-switching-keys) of note 000001, on threshold ML-DSA, after the key switching of Brakerski and Vaikuntanathan (2011/344) and a proof of decryption by Gentry, Halevi and Lyubashevsky (2021/1397). The second, rounding to an exact result, comes from the homomorphic secret sharing of Boyle, Kohl and Scholl (2019/129). The third, the sampler of Gärtner's 775 B signature (2024/2052), makes the response for s so compact.

The proof, with the claim, is 37% of the size of an ML-DSA-44 signature. A second implementation written from the specification reproduces the test vectors. Uniqueness holds for any string offered as a key, and assumes only a random oracle, with no SIS. Pseudorandomness of one key reduces to module-LWE in the quantum random-oracle model, and the bounds add up over uncorrupted keys. With the wide modulus at 180 bits, which allows for the reduction's running time, the reduction adds an error of about 2^-89 per request, largely where the noise of its samples would change a claim. Hence, after 2^64 proofs and about as much hashing, it bounds the advantage, beside the lattice terms, only by roughly 2^-25. [Our analysis](analysis/a-lattice.md) found no attack.

Its costs are time and the key. Next to LaV the key earns back its cost after 33 proofs, and next to the Ascon VRF after about 125. Its prover in C is written to run in constant time and passes [our tests of timing](designs/d-lattice/README.md#tests-and-attacks). [Our estimator](model/lattice.md) prices the primal, dual and hybrid attacks on its module-LWE instances about ten bits above their cost on ML-KEM-512 in the same model, an excess that we call its *margin*.

## Rings and key transparency

A feature is cheap in the cipher designs as long as one prover knows all the secrets, since it changes only the statement being proved.

The [Ascon ring VRF](designs/d-ring/README.md) hides the owner's key in a list of keys. Its output can serve as a *nullifier*, a pseudonym within one scope. Among 1,024 keys a proof takes 4,428 B, and a million keys add only 31 B, if the verifier reads the list.

In key transparency, a directory places each name at a private *label*, which is the value of that name under a VRF key, and it must move every label if that key is stolen. [Ascon rotation](designs/d-sys-transparency/README.md) does so with one proof for every 2^18 labels, at 40 B a label. A lookup takes 8.6 kB with its Merkle paths.

## What to use

For each use, we give the design that we would choose among these. The designs are ideas with reference code, and we propose none of them to the systems that these pages name.

| For | Take | Bytes | Main condition |
|-----|------|--:|------|
| General use | the [Ascon VRF](designs/d-symmetric/README.md) | 3,464 | a new mode; key search at 2^141 to 2^142 gates, against a nominal 2^143; cannot reach category 3 |
| General use, with no new cipher mode | the [AES-sum VRF](designs/d-symmetric/README.md) | 4,962 | nobody can name a public key that two keys fit; no margin, and cannot reach category 3; Python only |
| Keys that prove often | the [lattice VRF](designs/d-lattice/README.md) | 886 | a 323 kB key; 86 ms to prove |
| A leader lottery | the [spend-on-win lottery](designs/d-hash/README.md) | 32 | one agreed beacon, drawn after registration; odds of at most 1 in 1,000 a slot, which must not rise once the beacon is known |
| An oracle checked by a contract | a [Merkle table](designs/d-hash/README.md) | 656 | an opening reveals its slot's output on every message |
| Nullifiers | the [Ascon ring VRF](designs/d-ring/README.md) | 4,428 | a new Ascon mode; the verifier reads all 1,024 keys |
| Key transparency with key rotation | [Ascon rotation](designs/d-sys-transparency/README.md) | 8,583 a lookup | 2.2 times the classical bytes; the Ascon VRF's mode |

**An optional hedge.** The AES-sum, Ascon and lattice VRFs are new, so a cautious deployer can also [hash an ECVRF value into their output](designs/d-hybrid/README.md). That adds 147 B, for 5,109, 3,611 and 1,033 B in all. The result is pseudorandom if either VRF is, and unique if both are. [NSA's December 2026 advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF) lists ECDH and ECDSA on curves other than P-384 and P-521 among the algorithms that NSA's suites do not approve. We use P-521, the larger of the two. The hedge's page also sketches how to leave an existing VRF without letting owners choose their new outputs.

## What is proved

The designs that we recommend are proved in Lean to be unique, pseudorandom and correct, or to have analogues of these properties, each by a concrete bound and a named reduction. All but Ascon rotation are also proved unbiased. Hashes are random oracles, and uniqueness holds under keys that the attacker makes. The statements use [a shared set of games](lean/Vrf/Core/Statement.lean), to which some designs add their own, the programs and quantum attackers of [note 000001](../000001-threshold-ml-dsa/lean/README.md), and the standards as [note 000014](../000014-standards/README.md) defines them. The table says whether the attacker's queries to the hashes may be quantum, and what else is assumed.

| Design | Uniqueness | Pseudorandomness |
|---|-----|-----|
| [Ascon VRF](lean/GUIDE.md#ascon-and-aes-sum-vrfs) | quantum; AES as an ideal cipher | classical, with a weak quantum bound; AES as an ideal cipher, and our mode |
| [AES-sum VRF](lean/GUIDE.md#ascon-and-aes-sum-vrfs) | quantum; nobody can name a public key that two keys fit | classical, for one key; AES as a pseudorandom permutation |
| [Lattice VRF](lean/GUIDE.md#lattice-vrf) | quantum; nothing else | quantum; module-LWE |
| [Lottery and Merkle table](lean/GUIDE.md#merkle-table-chain-tree-and-spend-on-win-lottery) | quantum; nothing else | quantum; nothing else |
| [Ascon ring VRF](lean/GUIDE.md#ascon-ring-vrf) | quantum; our mode | quantum, with anonymity; our mode, and 8 B more of salt for 2^64 proofs |
| [Ascon rotation](lean/GUIDE.md#ascon-rotation-and-the-anchored-directory) | classical; our mode, and a collision-resistant hash in the directory's tree | classical; our mode |

*Our mode* stands for games on Ascon's permutation as we key it, which we assume hard and which Lean bounds for an ideal permutation. To *name* a public key is to output it, with or without its secrets, so that assumption has no efficient test; Lean bounds it for an ideal cipher. The lattice VRF's model is its specification on bytes, with its sampler and with what a constant-time prover may still reveal. Rotation, and the pseudorandomness of the AES-sum VRF, also have quantum bounds, which hold for variants that no program runs.

For the lottery, unbiasability needs beacons that come after the keys and are hard to guess. [The guide](lean/GUIDE.md) states the theorems in words, with their bounds and conditions.

- **The Rust crates** of the recommended designs and of their shared primitives, in their portable builds, are translated to Lean by Charon and Aeneas. Theorems called [*ties*](lean/TIES.md) prove that verifiers return the model's verdict on every byte string without panicking, and that keys, outputs, proofs and hashes equal the model's under stated conditions. Most theorems in the table extend to the code; TIES.md says which, and for which queries. The AES-sum VRF has no crate and so no tie, and rotation's crate omits the directory's tree. The ties trust Charon, Aeneas and its library, note 000001's [script that runs them](../000001-threshold-ml-dsa/code/tools/translate.py) and models of Rust's library, the Rust compiler and [the code outside the translations](lean/LAWS.md).
- **The optional hedge** has [theorems for any pair of VRFs](lean/GUIDE.md#hedging-with-ecvrf), and for the uniqueness of ECVRF in an abstract group. They are not instantiated at our VRFs or at P-521, and the step from Diffie–Hellman to ECVRF's secrecy is proved only on paper.
- **No theorem covers** the hardness of the problems, the move from ideal hashes and ciphers to real ones, results marked as sketched (except for steps that the guide names), security under composition, time, side channels beyond a game's stated leakage, the faster backends that four crates choose by default on x86-64, or the C and Python programs.

All 3,185 theorems [listed in the folders' indexes](lean/README.md#how-a-folder-is-laid-out) depend on no axiom but Lean's three standard ones, and none uses `sorry`, `native_decide` or `bv_decide`. A few take a cited result or a computed fact as a [named premise](lean/PREMISES.md), and none of these is in the table. None rests on [fuel](lean/CAPS.md), a loop whose cap on attempts no theorem prices. Witnesses show that premises can be met; broken schemes lose the games. [SOUNDNESS.md](SOUNDNESS.md) lists what the claims assume and trust. [lean/README.md](lean/README.md) explains how to read a statement.

## Of independent interest

Several pieces are useful outside VRFs. [The index of the mathematics](lean/Vrf/Math/README.md) lists more, with their sources.

- **Quantum random oracles.** Lemmas on [one-way to hiding](lean/Vrf/Qrom/THEOREMS.md) and on [databases of recorded oracle answers](lean/Vrf/Math/Database/Statement.lean), following 2018/904 and 2020/1305, a bound on [keyed calls to ideal permutations](lean/Vrf/Qrom/Keyed.lean) that refines the resampling of 2021/1601, and [Fiat–Shamir with aborts](lean/Vrf/Aborts/Main.lean) for samplers of finite precision.
- **VOLE-in-the-head.** A [proof system](lean/Vrf/Vole) for any low-degree relation. It builds on FAEST v3 and 2024/1004, and is proved sound against quantum queries with 17-byte commitments to the leaves of seed trees grown by a hash, at our parameters and provided that each challenge hashes the whole transcript.
- **Code.** [SHAKE, AES, GF(2^128) and Ascon](code/primitives/README.md) in portable Rust, tied to Lean.

## Limits

- **The designs are new, and have had little cryptanalysis, all of it our own.** [Our attacks on them](analysis/README.md) have pages of their own. One of them led to a longer key for the Ascon mode.
- **As built, the cipher designs have [weak bounds on pseudorandomness against quantum queries](SOUNDNESS.md#pseudorandomness-against-quantum-queries) to the hashes, or none.** Throughout, the parameters do not always make up for their reductions' losses, or for many users.
- **The cipher designs aim at category 1 with no margin, and do not scale to category 3.** With free memory, we estimate that searching for a key takes 2^141 to 2^142 gates. That is about level with the published biclique search on AES-128 (2011/449), and just under the nominal 2^143. The lattice VRF's LWE instances are about ten bits harder than ML-KEM-512's, by [our estimator](model/lattice.md).
- **Constant time is [tested](code/README.md#tests), not proved.** The prover for key transparency, the lottery's schedule and the Python programs, the AES-sum VRF's among them, are not constant-time, and the Ascon VRF's prototype in C has had no such test. Built for AVX-512, the lattice VRF's Rust shows [two loads under a secret mask](designs/d-lattice/rust/README.md#limits).
- **This is not a survey.** We compare only with closely related work, and some published VRFs on other assumptions are smaller.

## Where to go

- [`designs/`](designs): each folder has an account, proofs and code
- [`code/`](code/README.md): what is proved and tested of the recommended designs' programs, and the primitives common to their crates; the crates are in `rust/` inside the designs' folders, with pages that give their times and say what is constant-time
- [`lean/`](lean/README.md): machine-checked proofs and ties
- [`analysis/`](analysis/README.md): our attacks on our designs; [`model/`](model): the shared cost models

## How to check

```
./check.sh quick    # short programs of the designs, models and figure; one crate
./check.sh one      # the lattice VRF's programs and crate; the shared games in Lean
./check.sh full     # all programs, crates, taint runs and proofs
./check.sh mutants  # small wrong changes that the proofs and the crates' tests must refuse
./check.sh timing   # the timing test of the lattice VRF's prover in C
```

[REQUIREMENTS.md](REQUIREMENTS.md) lists the tools and times.

## Related notes

[Note 000001](../000001-threshold-ml-dsa/README.md) is on threshold ML-DSA, and contains the Lean library that our proofs build on. Other notes cover a verifiable OPRF ([000005](../000005-pq-voprf/README.md)), the proof system of FAEST and its threshold forms ([000006](../000006-faest/README.md)), and derived keys and nullifiers in ledgers ([000011](../000011-bitcoin-upgrade/README.md), [000012](../000012-pq-zcash/README.md)).
