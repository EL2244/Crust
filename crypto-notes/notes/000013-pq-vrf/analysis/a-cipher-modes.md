# Attacks on our Ascon and AES modes, and on our AES seed trees

Our symmetric VRFs, in [d-symmetric](../designs/d-symmetric/README.md), run Ascon's permutation and AES in modes that we designed. The [*Ascon mode*](../designs/d-symmetric/README.md#3-the-ascon-vrf) adds the key at both ends of the permutation. The *AES mode* computes AES_a(k + b) + k, for a key k and a hashed input (a, b), with a of 192 bits. Their VOLE-in-the-head proofs grow trees of seeds, either with a hash (*hashed trees*) or, more quickly, with fixed-key AES (*AES trees*). We attack those modes and the AES trees, taking as the target 2^143 gates, the nominal cost of searching for an AES-128 key.

**The best attack we found on the modes is a cheaper way of trying every key. It leaves our Ascon mode with a 128-bit key five bits below the target. A key one byte longer defeats it, and makes a proof 9 B longer.** The Ascon VRF uses that longer key, and we call the mode with the shorter one its *128-bit form*. We also outline two arguments from [d-symmetric's proofs](../designs/d-symmetric/proofs.md). One shows that the *plain* VRF, whose verifier knows the public key, is unique with no assumption on Ascon. The other proves the AES trees for an ideal cipher. The folder analysis/a-cipher-modes/ holds the scripts and outputs.

Two more designs use Ascon in such modes and appear in the table: d-sys-transparency for key transparency, and d-ring for ring VRFs. The sizes in the table are those of the Ascon VRF's proof.

| Object | Attack, log2 of gates | Verdict |
|-|-|-|
| For scale: AES-128 by search (2023/940) and by bicliques (2011/449) | 142.9 and 141 | |
| Our Ascon mode, 128-bit key (the 128-bit forms of d-symmetric and [d-sys-transparency](../designs/d-sys-transparency/README.md)) | **138.2** | five bits short; 3,455 B, against **3,464 B** with 136 bits |
| Our Ascon mode, 160 bits ([d-ring](../designs/d-ring/README.md)), or the 136 of section 1 | about 142, or about 141 among 2^30 keys of d-ring | holds |
| Our AES mode and AES trees | about 141 | hold |

Costs cover the whole key space and assume free memory. The cost in bold is *computed* by gates.py, while those marked "about" are *estimated*. These marks are those of [the page on soundness](../SOUNDNESS.md#words): a computed number is derived by a program from a formula, an estimated one comes from a heuristic or a cost model, and a *measured* one is read from runs. "Holds" means that the best attack we found is level with the best published attack on AES-128, which is itself two bits below the nominal 2^143.

## 1. Faster key search on our mode, with all twelve rounds

The VRF's proof keeps its degree low by working from both sides: its constraints [equate rounds computed forwards with rounds computed backwards](../designs/d-symmetric/README.md#3-the-ascon-vrf). The search below uses the same idea. In it a *column* is the five bits of the state on which one of a round's 64 S-boxes acts.

Ascon's state is five 64-bit lanes, and in the 128-bit form of our mode the key is two lanes, k1 and k2. The mode adds (0, k1, k2, 0, 0) to a hashed input, applies Ascon's twelve rounds, and adds the key again. It shows the whole 320-bit output, and the same 128 bits mask both ends. So an attacker can compute from both sides, as the proof does. Ascon's standard authenticated encryption places its key similarly, but shows only 128 of the 320 output bits. The backward half of this search needs the rest, so the search does not apply to it.

Count a monomial's degree by the S-box columns whose key bits it uses. Six rounds forwards then have degree 32, and four backwards have degree 27. A typical monomial has degree 48, so 2^112 keys suffice to interpolate. A Möbius transform then lists a polynomial of degree d at all keys, for d XORs each.

Every output of Ascon's S-box is one product of two linear forms plus a third form. So checking one S-box of round 8 takes only 30 forward and 5 backward polynomials, and discards 31 keys of 32. Dinur and Shamir speed up exhaustive search on Hamsi-256 in this way, by evaluating a few output bits as polynomials of low degree (2010/602). Fast exhaustive search for polynomial systems over F_2 is from 2010/313.

One S-box checks five bits at the input of round 8. The third row below checks seven, chosen from two S-boxes. It also uses two hashed inputs that are equal in the three lanes to which no key is added, so that one forward computation serves two keys. The last row interpolates fewer rounds in fewer variables, and so stores fewer coefficients.

| Search (*computed*, gates.py) | Gates a key | In all |
|-|-|-|
| Plain | 19,968 | 2^142.3 |
| Interpolated, from the public key alone | 1,801 | 2^138.8 |
| With seven bits checked, and two inputs equal in the unkeyed lanes | 1,163 | **2^138.2** |
| With those inputs and 54 MB of coefficients, in place of 2^117 bits | 4,962 | 2^140.3 |

**What ran** (*measured* on the full 320-bit state, using degrees.c and keysearch.c).

- Summing over as many as 2^33 keys showed degrees of exactly 32 and 27.
- On twelve rounds, the check kept all 10^7 right keys, and one in 32.00 of the wrong ones.
- From one known value, the interpolated search recovered all 10 keys on seven rounds with 24 unknown bits, and all 3 on nine rounds with 28.
- It used 3.00, 4.00, 7.95 and 8.84 XORs per key at degrees 3, 4, 8 and 9.

We extrapolate the full cost from these runs. The attack still visits every key and has no practical meaning; even so, d-symmetric lengthens its key.

**The 136-bit key.** Add the key to the input as (k1, 0, k3, 0, k2), in the lanes that [d-ring](../designs/d-ring/README.md) uses. Here k3 is one more key byte, which enters on the input side only. Interpolation then costs over 2^144, and the best search that we found runs backwards through nine or ten rounds (*estimated*, gates.py). The price is one byte in each seed tree. The longer keys of d-ring have this protection too. [s-symmetric.md](s-symmetric.md) (finding 3) prices variants of the search against them and against the 136-bit key.

## 2. The plain VRF's key can bind with no assumption on Ascon

In the 128-bit form, the public key is a seed and the mode's value at that seed's hash. Uniqueness then assumes that nobody can name a public key with two *openings*, that is, two secrets that fit it. Such an assumption is not efficiently falsifiable.

Given the value, round 12 and the last key addition say only that the state after round 11 is a public affine function of the key and k1 AND k2, which are bits of the proof's witness. In the public key, replace them by adding a *random* linear function of those witness bits. Draw its first 160 rows from the seed, and the other 160 from the seed and the first half of the result.

The first half leaves at most 2^10 keys, and the second separates them. So **an owner who is bounded only by q hash queries names a key with two openings with probability at most 1.01·q/2^141, whatever the permutation** (*proved*, Theorem A in §9 of [d-symmetric's proofs](../designs/d-symmetric/proofs.md)).

d-symmetric calls this public key *self-binding*. The change adds no bytes. It removes that binding assumption, so the Ascon VRF's uniqueness needs only random oracles with hashed trees, and an ideal cipher besides with AES trees (section 3). Pseudorandomness then also assumes that this single eleven-round call hides the key. It keeps the same ten inner rounds, 2 to 11, which are not affine in the key and k1 AND k2.

Real proofs with this public key and the longer secret of section 1 came to **3,464 B**, or to 3,879 B with the parameters chosen for hashed trees at a similar proving time (hardened.py). For the 3,464 B proofs, the C prover was at most 2% slower than the prover of the 128-bit form (analysis/s-symmetric/cprover.py; all *measured*). The trick does not serve rings, whose keys are hidden.

This work did not find a reduction of pseudorandomness to a standard Ascon mode at this cost. The design that has a reduction to a standard primitive is [d-symmetric's AES-sum VRF](../designs/d-symmetric/README.md#4-the-aes-sum-vrf), and its value is a sum of two AES blocks.

## 3. The AES trees have a proof

The prover builds trees of seeds, commits to the leaves, and opens every leaf but one in each tree. Section 6 of [d-symmetric's proofs](../designs/d-symmetric/proofs.md) deals with hashed trees, while its provers in C and Rust use AES trees. Those trees are also sound and hiding for an ideal cipher (*proved*, Theorems B and C, in §10 and §11 of the same page). Soundness holds against quantum queries as well, with a bound that rises above 1/2 at [work](../designs/d-symmetric/README.md#summary) 2^121, and the account below is for classical ones.

The commitments to the leaves are short, so one commitment can fit several seeds. Soundness therefore depends on the number of *openings* of a list of commitments, here the ways to hide one leaf in each tree and give seeds that fit the others. The [line check](../designs/d-symmetric/README.md#residue-masks), in which the prover states the lines on which random combinations of the verifier's values lie, tolerates a bounded number of them. d-symmetric [chooses its parameters for a budget of proving time](../designs/d-symmetric/README.md#6-bytes-against-time), and "within 4 ms" names the shortest proof within that mean time.

**Soundness.** The proof for hashed trees uses d-symmetric's Lemma 1, by which an attacker is unlikely to find two seeds that fit one pair of sibling leaves. That lemma fails for our AES trees, because one query serves every pair. In its place we count the openings of every list of commitments, over all seeds. Except for a fraction 2^-140 of salts there are at most 2^122.5 for the Ascon VRF within 4 ms (trees.py), where the line check allows 2^128.8. So the count asks of real AES-128 only a statistical property of random keys, and known-key distinguishers do not bear on it directly.

This covers the rows of d-symmetric's [calc.out](../designs/d-symmetric/calc.out) with AES trees and a budget of at least 1 ms for proving. Any other set has to be checked against the bound, which trees.py evaluates. At 0.5 ms the count needs an extra 28 B for the Ascon VRF, which is included in the 4,103 B of its fast setting; we know of no attack if these bytes are left out. The proof of Theorem B needs distinct cipher keys and the node's index, which is added to each input of the cipher, and the C prover, designs/d-symmetric/lean.c, has both. A scaled-down run with 6-bit seeds stayed within that proof's bounds on the chance that nodes of one level have equal inputs (its Fact 3), and exceeded them when the index was removed (*measured*, trees.py).

**Hiding.** With hashed trees, each of the attacker's queries tests one guess at the witness's first 128 bits, if these are not all zero. With AES trees and 2^64 proofs it tests at most four, except with probability 2^-36, provided that salts are unpredictable. That loses two bits. The best attack that we found on our trees gains one of them, by testing two keys with one query.

## 4. Families that stop short

| Family | Rounds reached | Evidence |
|-|-|-|
| Linearisation in the key | 7 of 12 | It has 2^49 unknowns. Eight rounds have 2^74 (*computed*, gates.py). |
| Linear trails, with key guessing | about 6 | Four-round trails need 2^88 values (2022/1377). |
| Differentials and cubes on hashed inputs | none useful | After 2^128 hashes the closest pair differs in seven columns, and there is no cube of dimension 3 (*computed*, gates.py). So the cube attacks of 2025/1029 do not apply. |
| Two keys with one value, from any 320 input bits | 2 run, at most 6 expected | A SAT solver failed at three rounds in 300 s (binding_sat.py), which is weak evidence. Published semi-free-start collisions reach four (2025/1542). The best published six-round trail has probability 2^-305, and twelve-round trails at most 2^-258 (2022/1377). |
| The twelve-round zero-sum (2022/1335) | does not apply | It starts from chosen middle states, and gives neither a collision nor inputs that fit a hash. |
| Preimages of fixed-key AES | 7 of 10 or 12 | This is Sasaki's attack. Those in 2019/607 that go further vary the cipher key, which is hashed here. |

**A linear structure in the first two rounds leads nowhere.** In the 128-bit form, suppose that lanes 0 and 4 of the hashed input are complementary, which takes 2^64 hashes. For one value of k1 + k2, the first two rounds are then linear in the remaining 64 key bits. Seven rounds have degree only 32 (*measured*, degrees.c). But that is half the number of variables, so interpolation gains almost nothing.

## Limits

These attacks include no automated search for trails, rebound attacks or meet-in-the-middle attacks, and no measurement on real AES. Quantum gates are left uncounted, even though Ascon has a shallower circuit than AES. The attacks do not address FAEST's own tree, or d-ring's tree of Ascon calls. Nor do they address the inverse of the mode, or labels planted by an intruder, which [d-sys-transparency](../designs/d-sys-transparency/README.md#3-rotatable-permutations) treats on its own page.

A variant of our mode with a 128-bit key is open to the search of section 1, five bits under the target, wherever it shows a whole value or public key.
