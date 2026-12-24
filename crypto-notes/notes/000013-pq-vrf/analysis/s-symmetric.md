# Attacks and checks on the symmetric VRFs and their slim proof

[The symmetric VRFs](../designs/d-symmetric/README.md) prove each value against a commitment to the key. Their [*slim proof*](../designs/d-symmetric/README.md#2-the-slim-proof) is a shortened form of VOLE-in-the-head. Its prover grows trees of seeds, commits to the leaves, and opens every leaf but one in each tree, as the last challenge directs. The seeds are expanded by a hash (*hashed trees*) or, more quickly, by AES under keys fixed for the proof (*AES trees*). We attack the designs and the slim proof, and check both. Below, "the design" means that page and its folder, and lemmas and theorems are numbered as in [its proofs](../designs/d-symmetric/proofs.md).

**We found no break.** The slim proof's soundness and hiding theorems are right for hashed trees, which lets other designs use it under [the conditions below](#for-designs-that-borrow-the-slim-proof). One lemma of the soundness proof fails for the AES trees, and all the measured times use those trees (finding 1). Those trees have a separate proof, for an ideal cipher, in §10 and §11 of [the design's proofs](../designs/d-symmetric/proofs.md). The scripts used here, with their outputs, are in analysis/s-symmetric/. Two more programs belong to the design: lean.py specifies and prices the slim proof, and lean.c implements it with AES trees. Their names have no link to the Lean prover.

The marks in italics are those of [the page on soundness](../SOUNDNESS.md#words). A number is *measured* if it is read from runs, *computed* if a program derives it from a formula, and *estimated* if it comes from a heuristic or a cost model.

Each design is named for the function that computes its value: the Ascon permutation, a sum of two AES blocks (*AES-sum*), or one AES call keyed by the hashed input (*AES-mode*). The Ascon VRF has a 136-bit key, and its public key is [*self-binding*](../designs/d-symmetric/README.md#3-the-ascon-vrf): it binds the key whatever the permutation is. Its *128-bit form* has a key one byte shorter, and its public key is a seed with the function's value at the hash of that seed.

A proof gets shorter as its prover works longer, so the design [chooses parameters for a budget of proving time](../designs/d-symmetric/README.md#6-bytes-against-time). "Ascon within 4 ms" is the shortest proof within that mean time. It is the main setting of the Ascon VRF, which also has a *fast* setting for 0.5 ms and a *slow* one for 30 ms. In the table, the columns in bytes give the size of a proof. A design *holds* if the best attack that we found is on a par with bicliques on AES-128, at 2^141 gates, or costs more, as in [the analysis of the modes](a-cipher-modes.md). The nominal cost of AES-128 key search is 2^143 gates, and "five bits short" is counted from it.

| Design | The public key binds | AES trees, B | Prove / verify, ms | Hashed trees at a similar time, B | Result |
|-|-|-|-|-|-|
| Ascon | for any permutation | 3,464 | 3.3 / 1.4 | 3,879 | holds (finding 3) |
| Ascon, slow | for any permutation | 3,204 | 23 / 9.7 | 3,497 | holds |
| Ascon, 128-bit form | by assumption (finding 2) | 3,455 | 3.2 / 1.4 | 3,867 | five bits short |
| AES-sum | by assumption (finding 2) | 4,415 | 29 / 17 | 4,962 | holds |

Times are *measured* for Ascon's 128-bit form. The other Ascon times are scaled from that form, and those of AES-sum are partly *estimated*. [A faster key search](a-cipher-modes.md) leaves the form with a 128-bit key five bits short, which is why the design's main form has 136 bits.

## Findings

### 1. Our Lemma 1 does not extend to our AES trees

The slim proof shortens the commitment to each leaf to 17 bytes, so one commitment can fit several seeds, and soundness depends on counting the *openings* that this allows, the ways to hide one leaf in each tree and give seeds that fit the commitments of the others. A node is *ambiguous* if two seeds fit it, and a *twig* is a parent of two leaves. Lemma 1 (§6 of [the proofs of the design](../designs/d-symmetric/proofs.md#counting-openings-proved)) states that it is hard to find an ambiguous twig. It is *proved* for hashed trees. In an AES tree, however, all leaves share one commitment function, and all twigs share one cipher key.

Take 2^16 leaves. Querying the commitment at 2^124 points puts a fraction 2^-16 of all points in known collisions. One query at the twigs' key then gives a seed for every twig at once, and about one of their 2^16 leaves is in a known collision. One further query tests the other seed, and succeeds with probability 2^-128. So about 2^126 queries succeed with probability 2^-4, where the lemma allows 2^-8 (*estimated*).

**This gives no forgery.** A twig of this kind doubles the openings of just two hidden leaves. Lemma 2 bounds the number of openings when no twig is ambiguous, and the [*line check*](../designs/d-symmetric/README.md#residue-masks) has to tolerate them. As in FAEST v3, this check replaces the consistency check of v2: for four random combinations of the verifier's values, the prover states the line on which each lies as a function of the last challenge. It can accommodate at least 2^16 times as many openings as Lemma 2 counts at the main parameters of Ascon, those of the proof of 3,464 B (*computed* by sizes.py). The factor is about 2^5.8 at the fastest parameters, Ascon within 0.5 ms with 17-byte commitments (*computed* from the design's calc.out).

Theorem B (§10 of [the proofs of the design](../designs/d-symmetric/proofs.md)), the soundness theorem for AES trees, counts these twigs instead. Any design that reuses the slim proof with AES trees, and with more than 12 trees or 116 challenge bits, must check the length of its commitments against that theorem, because lean.price, the function of lean.py that chooses parameters, does not do so. For example, with 14 trees and 117 bits, commitments of 19 bytes meet the bound of the theorem and commitments of 17 bytes miss it (*computed* by counts.py), although we know of no attack on them.

We searched every top seed of the tree in lean.c, scaled to 14-bit seeds and 128 leaves, for the commitments with the most openings. In the second row below, random permutations stand for AES under its fixed keys, so the nodes of a level share one. In the first row each node has a random function of its own. Each cell gives the mean and the worst over 40 salts (*measured* by trees.py).

| Commitment bits beyond the seed's | 2 | 4 | 8 |
|-|-|-|-|
| Hashed trees | 196.0, 201 | 156.6, 160 | 136.1, 138 |
| Trees from shared permutations | 196.1, 202 | 155.9, 160 | 135.7, 138 |

No node immediately above a twig was ever ambiguous.

Theorem 4 of 2026/615 gives 6q/2^128 for hiding with AES trees when cipher keys collide in pairs, a loss of 2.6 bits. Theorem C, the hiding theorem for AES trees (§11 of [the design's proofs](../designs/d-symmetric/proofs.md#11-the-aes-trees-hide-for-an-ideal-cipher)), loses two bits if salts are unpredictable, while the best attack that we found on our trees gains one.

### 2. What the short commitments assume

With 17-byte commitments to the leaves, the proof has no extractor. The public keys of AES-sum and AES-mode, which are made of AES blocks, and the 128-bit form of Ascon therefore rely on the assumption that nobody can *name* a public key with two secrets, that is, output one with or without knowing the secrets. That assumption is not efficiently falsifiable. If the commitments take 32 bytes, collision resistance of the key's commitment is enough (on paper and for hashed trees, §6 of the design's proofs); the sizes are then **3,590 B** for that form of Ascon and **5,097 B** for AES-sum with hashed trees (*computed* by the design's calc.py). The self-binding Ascon key is unaffected.

The combination of short commitments, correlated AES trees and a check that restores binding in VOLE-in-the-head already appears in 2025/1077. Lemma 1 follows Lemma 5 of 2024/1004.

### 3. Key search against our mode's 136-bit key

For the 128-bit key, the search interpolates six rounds forwards and four backwards as polynomials in the key, and matches the two halves ([a-cipher-modes.md](a-cipher-modes.md), §1). It relies on our mode showing the whole 320-bit output, which Ascon's standard modes do not. **The 136-bit key defeats this search and the variants that we tried.** Ascon's state is five 64-bit *lanes*, numbered from 0. The key is added to the input as (k1, 0, k3, 0, k2), where k1 and k2 fill a lane each and k3 is the extra byte. The last row below targets many users simultaneously, whose keys have 160 bits in our ring VRF, [d-ring](../designs/d-ring/README.md). Costs are gate counts assuming free memory, and are *estimated* by counts.py.

| Search | Cost |
|-|-|
| Interpolate both halves, with three inputs sharing the forward one | 2^145.4 |
| Run backwards, and meet after round 3 | 2^141.7 |
| Interpolate against 2^30 keys of d-ring, with four inputs sharing the forward half | 2^141.1 |

We *measured* with counts.py that after round 3 every linear form of the state depends on k3, even when the two unkeyed lanes of the input, lanes 1 and 3, are all zeros or all ones. Consequently, the backward search cannot cheaply meet at a later round. In the call used for the public key, k3 appears at both ends, and we found no shortcut through that call.

In the last row, attacking many keys together uses up the protection that the longer key gives. This leaves the largest deployment of d-ring, with 2^30 keys, no margin. Here "holds" means on a par with bicliques, rather than at the nominal 2^143.

### 4. One input proved under two parameter sets

Consider a prover that derives its seeds from the key and the statement (pk, x, y), which is the public key, the input and the value, and its salt from the statement alone, but neither from the proof's parameters. Two proofs of one input under two parameter sets then expand the same tree but open it differently, and each reveals the leaves that the other hides. Mixing is natural, because the output of a VRF does not depend on its proof.

The *coins* are the prover's randomness. *Grinding* is the proof of work that shortens the last challenge: the prover tries values of a counter until one is valid. Beside the slim proof, the design keeps a longer form on FAEST's single tree (§1 of [its proofs](../designs/d-symmetric/proofs.md#1-the-proof-system-with-residue-masks)).

To close the leak from mixing parameter sets, the design hashes the whole parameter set and the relation into the coins and the salt, at no cost in bytes. Its prover must take the first valid grinding counter, because two counters also give two openings. From two honest proofs, designs/d-symmetric/tests.py recovers the key of the Ascon VRF's 128-bit form when the parameters are left out of our salt, in both forms of the proof, and fails with them (*measured*).

Deriving the salt from the statement saves sending it, and is safe only with one proof per statement. A signed message or a ring must enter the salt and the coins, and a prover with fresh coins must send a random salt.

### 5. With AES-128, our AES mode is two to three bits short, even with little memory

This finding explains why the AES-mode VRF evaluates with AES-192. The mode's value is AES_a(k + b) + k, where the hashed input (a, b) supplies the cipher key a. One AES call under a tests one guess at k for each input that hashes to that a. With AES-128, store some pairs of inputs that share a, and hash further inputs against that table.

| Stored pairs | 1 | 2^20 | 2^40 | 2^60 |
|-|-|-|-|-|
| Key recovery, in AES calls (*computed*, estimates.py) | 2^127 | 2^125.8 | 2^125.3 | 2^124.9 |

If a hash is charged as six AES calls, the middle columns rise by 0.2 bits. The AES-mode VRF of the design therefore evaluates with AES-192, which loses one bit. Another option is to hash the input to all eleven round keys. This removes the attack at a cost of 0 B, since the key schedule lies outside the proof, but the cipher is then not standard AES.

The Ascon VRF's 128-bit form loses one bit likewise: a search without memory finds, in 2^96 steps, two inputs that collide in the three unkeyed lanes.

## Recomputed and run

- **Theorem 2 (soundness, for hashed trees).** The theorem's bound for q queries is 1.03·q/2^128 plus hash collisions, and sizes.py gets 1.024 for its constant.
- **Theorem 3 (hiding, for hashed trees).** The *offset* is the 128 witness bits to which the leaves in each tree sum. Every hash takes the salt and a position, and each position has at most one hidden entry, an argument that the prover hashes and the verifier cannot compute. So a query tests at most one guess at the offset, and the key may serve as the offset. The roots are salted, so the key recovery of 2026/1542, which needs unsalted roots, does not apply.
- **Theorem 4 (AES-sum is unpredictable).** Its bound is 10q/2^128 beyond the advantage against AES as a pseudorandom permutation, and sizes.py gets 9.39 for its constant.
- **Theorems A and B, for the Ascon key and the AES trees.** Theorem A bounds the chance of naming a self-binding public key with two secrets, and counts.py puts this binding error at 2^-141.0 per query. For Theorem B it counts 2^122.5 openings for Ascon within 4 ms, while 2^128.8 are allowed.
- **Grinding.** AES-256 tests each counter. The cipher key is all 256 bits of the transcript's digest, and the counter is 32 bits long. An attacker therefore gains nothing by sharing a call between transcripts, or by inverting.
- **Sizes.** sizes.py reproduces six sizes from witness counts of its own: three for Ascon's 128-bit form, two for AES-sum and one for AES-mode.
- **The 136-bit Ascon VRF.** lean.c makes proofs of 3,464 B, 4,103 B at the fast setting and 3,204 B at the slow one. In cprover.py its verifier rejected all 32,824 one-bit changes to a fast proof (*measured*). A second implementation of the formulas for the public key and the value, in formulas.py, agreed on 20 keys.
- **The AES circuits.** The circuits have two gadgets for the inversion in F_256 inside an S-box. One checks a claimed inverse against its input. The other computes the inverse from a committed four-bit *hint*, and checks the result. Both accept the inverse and nothing else, zero included. circuits.py puts a fault into one committed byte or hint and recomputes everything later. One of 488 such faults was accepted, and it changed no output (*measured*). That is expected, because at a zero input any hint passes and gives zero (§4 of [the design's proofs](../designs/d-symmetric/proofs.md#4-the-ascon-and-aes-modes-on-ideal-primitives)).
- **Times.** times.py twice timed the complete prover and verifier of lean.c at Ascon's three speeds, in its 128-bit form. At each speed, the faster run came within 8% of the design's figure (*measured*). The trees of AES-sum and AES-mode ran 1.4 to 1.5 times slower, on a machine whose load at times slowed Ascon by as much.

## For designs that borrow the slim proof

- Each hash query can test one guess at the first 128 witness bits (about four in the bound for AES trees), which leaves them open to guessing. That is an extra assumption unless they are fresh, or a whole cipher key. With hashed trees they must not all be zero.
- The commitments must be long enough. With hashed trees, if Lemma 2 allows 2^B openings over all the trees, a parameter set needs 2^(3B−512)/6 ≤ 2^-128, and lean.price lengthens the commitments until this holds.
- There is no extractor. A statement that is always true, such as knowledge of some ring member's key, calls for a value that commits to the key, or for 32-byte commitments.
- Where AES trees are used, an attacker must not be able to predict salts. An attacker who could predict them could search for many equal cipher keys and gain two to three bits, as in finding 5, or more with more memory. Here the salt hashes the VRF's value, which is secret until it is shown, and that rules it out.

Two rules from the findings apply as well. A salt that is derived from the statement allows only one proof per statement (finding 4). With AES trees, beyond 12 trees or 116 challenge bits, the length of the commitments must be checked against Theorem B (finding 1).

## Limits

These results concern classical queries. Against quantum queries the slim proof is still sound with either kind of tree, though the bound for AES trees rises above 1/2 at [work](../designs/d-symmetric/README.md#summary) 2^121. The Ascon VRF as built, with AES trees, has only a weak quantum bound on pseudorandomness ([the page on soundness](../SOUNDNESS.md#pseudorandomness-against-quantum-queries)). The results leave aside side channels, and the design's prices at the two presets, small and fast, of [our shared cost model](../model/proofs.md). Our attacks on [the Ascon mode](a-cipher-modes.md) have their own page.
