# Ring VRFs and scoped nullifiers

In a ring VRF, a proof shows that an output belongs to one of a list of public keys, the *ring*, without revealing which. Each member has one output per input, which lets the output serve as a *scoped nullifier*: a pseudonym that is fixed within one scope and unlinkable across scopes. Our construction combines the Ascon permutation with a VOLE-in-the-head proof, as in [FAEST](../../../000006-faest/README.md#how-faest-signs), for a verifier that reads the ring. We also sketch a form for a verifier that holds only the root of a tree (§4).

[rust/](rust/README.md) contains an implementation of the 4,428 B Ascon ring VRF for rings of 1,024 keys. Its README reports the Rust timings, what is proved of the code and the constant-time checks. [The C prototype](c/README.md) runs faster.

## Summary

**Among a million keys, a ring VRF comes to 4.5 kB if the verifier reads the ring.** The proof takes about 19 ms to make, and relies on Ascon and on hashes. A larger seed tree brings it to 4.1 kB in about 30 ms. Below, the three Ascon rows are proofs for a single function, and they share the same 40-byte public keys and the same outputs. The output is independent of the ring and can also be proved *by name*, that is, under one stated public key and without anonymity. It can be neither biased nor claimed by another key. Because the proof signs a message, this is also a scoped nullifier.

Sizes are *computed* by calc.py, using the "small" preset of [the shared model](../../model/proofs.md), the calculators that price the note's designs on the same terms. That preset permits as many leaves in the *seed tree* (the tree of seeds inside each proof, which is not the tree of the ring), and as many hashes for grinding (a proof of work on the last challenge), as FAEST v2's set 128s. The "fast" preset permits as many as its set 128f. Sizes marked † are also *measured*, on proofs produced by ref.py, the program that specifies the protocol. Times marked † are *measured* on the complete C prototype in c/, taking medians on one AVX-512 core. Our other times are *estimated* from a loop measured by bench.c and the shared model. The commands are listed in [runs.toml](runs.toml), and running `python3 run.py designs/d-ring` in the note's folder repeats them.

[The page on soundness](../../SOUNDNESS.md#words) explains the marks *computed*, *measured*, *estimated*, *proved* and *sketched*, the last of which means that a proof is given only in outline. A *quoted* figure is taken from the paper named. Citations such as 2025/113 are ePrint numbers.

Our proofs hide the prover's constraint polynomial under the [*residue masks*](../d-symmetric/README.md#residue-masks) of FAEST v3, in the form that [d-symmetric](../d-symmetric/README.md) gives. In the tables, the column "Stock" gives the size with the longer masks of FAEST v2 in their place, and "Slim" the size in the shorter [*slim proof*](../d-symmetric/README.md#2-the-slim-proof) of that folder. The AES tag in the first table is the linking tag of the ring signature of 2025/113.

**A verifier that reads the ring** (in bytes; the last three columns refer to 2^10):

| Design | 2^5 | 2^10 | 2^20 | Prove / verify, ms | Stock | Slim |
|-|-|-|-|-|-|-|
| AES tag of 2025/113 (*quoted*) | | 10,090 | 10,530 | 17 | | |
| **Ascon** | 4,419 | **4,428**† | 4,459 | 2.1 / 1.5† | 5,374 | 4,053 |
| The same, with a larger seed tree | 4,026 | 4,033† | 4,059 | 8.5 / 6.1† | | |

**A verifier that holds only a root** (the last two columns refer to 2^20):

| Design | 2^10 | 2^20 | 2^30 | Prove / verify, ms | Stock |
|-|-|-|-|-|-|
| Classical, trusted setup (2023/031, *quoted*) | 560 | | | | |
| STARK of Xue et al. (2024/553, *quoted*) | 29,000 | | | | |
| Ascon tree (*sketched*) | 10,571 | 19,385 | 28,199 | 13 / 7 | 21,178 |

The slim proof was not run here, the bounds of §2 on extraction and simulation are not stated for it, and its seed trees require AES to be an ideal cipher. Most of the gain over 2025/113 comes from the proof system, which makes high degrees cheap and so commits to fewer bits. At the same preset, [the AES-sum VRF](../d-symmetric/README.md#6-bytes-against-time) proves an AES circuit of about the size of that paper's in 5,674 B. The table is not a comparison of AES with Ascon.

- **Reading the ring costs little time.** Scanning 2^20 keys takes 8 ms (*measured* by bench.c). But the verifier must hold them all, which is 42 MB.
- **A weak device can hand the ring over to an untrusted host,** at the cost of one extra round trip of about 1 kB (*sketched*, §5). The host learns who proved, and can show this to others.

**Against the classical construction.** Because the classical function H(x)^k is a bijection in the key k and has a linear relation, it can be blinded and rerandomised. We regain the bijection by sending a value of the keyed function that is twice the length of the key. We retain pseudonyms that survive changes of ring, proofs by name and outsourcing, all with a transparent setup. At 2^10 the price is 8 times the classical proof with a trusted setup, or 19 times if our verifier too holds only a root. We give up unlinkable reuse of one membership proof.

**The catches.**

- The theorems are stated in the random-oracle model, with static corruption. We use Ascon in a new mode, whose properties are proved only for an ideal permutation. Deploying more than 2^30 keys requires longer keys.
- For quantum queries, our proof of anonymity and unforgeability for 2^64 proofs requires each proof's own salt to have 24 bytes in place of 16, which adds 8 B to the sizes shown. The evidence for our mode of Ascon then extends to 2^58 queries and the bounds on pseudorandomness and left-or-right anonymity to 2^56 (§2). These figures are for the 4,428 B proof.
- The tree is only sketched, and was not run. It needs a beacon, and someone trusted must have computed or checked its root, as the validators of a ledger do. Its proving times do not include finding the path. A member must store the tree, or fetch its path privately. From about a million members, a general succinct proof of a Merkle path may well be smaller.
- The times treat AES as ideal, in the seed tree and in expanding the challenges. With AES as an ideal cipher, the 4,428 B proof is covered for uniqueness and bias, and for anonymity and unforgeability up to 2^32 proofs, at a loss of √Q for Q proofs even against classical queries, or up to 2^64 with the longer salt (§2). For the other sizes, the theorems use hashes for both. Using SHAKE costs no bytes, but takes the times of the bold row to 4.7 / 4.1 ms†.
- Where we have both, the estimated times exceed the measured ones by a factor of 1.4 to 2.2, so comparing estimated rows with measured ones favours the measured rows.

## 1. What breaks when the key leaves the hashes

A plain VRF, such as those of [d-symmetric](../d-symmetric/README.md#1-the-common-frame), evaluates a keyed function at a hash of the input, and hashes the resulting *value* to get the output. Both hashes cover the public key. The following attacks on a ring of N arise only after a plain design drops the public key from its hashes.

| Weakness | Attack |
|-|-|
| A 128-bit key | All members evaluate at the same points, so some key falls in 2^128/N tries. 2025/113 and 2023/1573 both note this loss. |
| A 128-bit value | Trying 2^128/N keys gives one that duplicates some member's nullifier. |
| A value that ignores some key bits | One lucky key becomes many public keys, and each wins by name. |

Two rules eliminate all three. **The key gains log N bits of security, and the value commits to every bit of the key.** N counts every key ever made for a deployment, so each deployment includes its own label in the hashes. ref.py and the C and Rust code carry no such label. Any deployment built on them must add one, or else share its N with every other user of that code.

## 2. The function

Ascon's state of 320 bits consists of five 64-bit *lanes*, numbered 0 to 4. H and H′ are hashes, and sums of bit strings are XORs.

The key is two 64-bit lanes k1 and k2 and a half lane k3. With P the 12-round Ascon permutation and Λ its linear layer,

    F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2),
    pk = F(k, H("key")),    v = F(k, H("input", x)),    output = H′(x, v).

Evaluation takes about 1 µs. A proof is v, with an argument that some k gives both v and a public key in the ring. Its first hash covers the parameters, the ring's hash or root, x, the message and v. Each proof has fresh coins and its own 16-byte salt, since one value may be proved many times. The ring stays out of v, or whoever chose the ring would get fresh outputs.

F is *committing* if an observer of the attacker's oracle queries can label each pair (h, v) with one key when it first appears, and the attacker never finds another key for it. Write ε_com for the failure probability, and ε_prf for the advantage against F as a weak PRF under all honest keys together.

The proof system has two errors of its own. Write ε_ext for the chance that no witness can be extracted from an accepted proof whose statement was never simulated, and ε_zk for the error in simulating proofs from their statements. Bounds on all four terms follow the theorem.

**Theorem 1 (*proved*, [proofs.md](proofs.md#2-theorem-1) §2).** <sup>[Lean](../../lean/Vrf/Ring/THEOREMS.md)</sup> For maliciously made keys and adversarial rings and inputs, up to negligible collision terms:

1. **Uniqueness.** Each string pk has at most one output on each input, and every accepted output belongs to a listed key. So c keys give at most c outputs, across all rings and messages. The error is ε_ext + ε_com. With a tree the root must be the ring's, and here and below ε_ext also counts the chance of a path from an unlisted key (§4).
2. **Unbiasability.** With the same error, an owner who makes q hash queries does no better than with q queries to a random function of (key, input).
3. **Pseudorandomness and anonymity.** Honest members can be replaced by random functions, with proofs made without knowing who proves. The error is ε_zk + ε_prf.
4. **Unforgeability and non-frameability.** Nobody else can prove a new statement for an honest ring, or with an honest member's output. The error is the sum of all four.

The proof system's errors of extraction and simulation are **ε_ext ≤ 3q/2^128 and ε_zk ≤ 5q/2^128**. For an ideal P and up to 2^29 keys, **ε_com ≤ q²/2^287 and ε_prf ≤ 3q/2^128**. For 2^30 keys the last is 4q/2^128. All four are *proved* (proofs.md §1 and §3), for up to 2^94 honest proofs, and the first two up to terms in q²/2^256. Here q also counts the hashes of honest proofs, which alone give about 2^-44 at 2^64 proofs.

The proof system evaluates P's circuit, so the theorem is used with the real P, and the last two bounds are the evidence for its ε_com and ε_prf. Parts 3 and 4 take ε_prf at up to four calls of P for each query (proofs.md §2). No observer sees calls to the real P, so there the observer is unbounded and names any key that fits, and its failure has no efficient test. For an ideal P that observer adds 2^-158 for each proof. In place of ε_com, part 4 and the count in part 1 need only collision resistance in the key (proofs.md §3). As in any ring VRF, a stolen key identifies its past outputs.

Theorem 2 restates Theorem 1 for an attacker that queries the hashes and ciphers in superposition. With c classical queries and q quantum ones in D rounds, its *work* is W = (√c + 2√(qD))², where c also counts the calls of each verification and, for soundness, of each simulation, under 2^22 a proof. A *request* is a classical call on an honest member for a value or a proof, and a *test* is a call to an oracle that checks a guess at a member's key. The code has two *suites*, which expand the seed tree and the challenges with SHAKE128 or with AES.

**Theorem 2 (*proved*, [proofs.md](proofs.md#5-quantum-queries-and-aes-trees) §5).** <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Headline.lean), [AES](../../lean/Vrf/Ring/Cipher/Statement/Headline.lean)</sup> For the 4,428 B proof, all four parts hold against quantum queries of work W. They hold on the code's own calls, with SHAKE or with AES as an ideal cipher, for keys that prove in one suite alone.

Parts 1 and 2 cost an error of soundness, below 6/2^28 at W = 2^100 and 1/2 at 2^122, and the chance of naming a value that two keys fit. Part 3 costs an error of simulation, 5√(W/2^128) + 2^-42 after 2^64 proofs, a weak-PRF advantage with tests of the key, and small terms. Part 4 adds the error of soundness and 2W²/2^256. **The figure for simulation needs a 24-byte salt, so 4,436 B.** With the code's 16 bytes it grows by √Q for Q proofs, and on AES is stated up to 2^32 proofs.

For an ideal P and up to 2^29 keys and 2^65 requests, the two terms on F are W/2^160 and √(8W/2^128) + 2^-59, where each request counts as a round. After 2^64 proofs the second, in a form that counts requests apart, is known to be below 1/2 only up to 2^58 quantum queries. Pseudorandomness and left-or-right anonymity pay it and the error of simulation twice, and their bounds stay below 1/2 up to 2^56.

## 3. A verifier that reads the ring

Constraints cost nothing in VOLE-in-the-head. Each committed bit adds 11 bits to the proof, and every degree of the constraints adds 55 B.

The prover commits to a *selector* s of t one-hot vectors, whose lengths multiply to at least N. A vector of length b takes b − 1 bits. Each bit times the sum of its predecessors must vanish, and the last entry is one plus their sum. The constraint is F(k, H("key")) = T(s), for the *table polynomial*

    T(s) = Σ pk[i_1, …, i_t] · s_1[i_1] ⋯ s_t[i_t].

Spare places repeat a member. Taking t to be the degree that F already needs, the selector has 11 bits at 2^10 and 34 at 2^20. The verifier evaluates T once, with three products in F_2^128 for each member. The times assume that both sides have cached the ring's hash, which takes 88 ms at 2^20 (*estimated* in calc.py, at the 2.1 ns a byte of SHAKE128 in [the shared timings](../../model/timings.md)).

Ascon's S-box never multiplies lane 2 by lanes 0 or 4. So rounds 1 and 12 are affine in the key and k1 AND k2, wherever the rest of their state is public. The witness is those 224 bits, the state after round 6 of both calls, and the state after round 11 of the key's call. Rounds are checked three forwards against two backwards, at degree 9. A proof by name needs no last state, and takes 3,972 B. At the "fast" preset, a ring of 2^10 takes 5,484 B and 0.9 / 0.5 ms. For scale, a proof whose witness is only a 128-bit key takes 2,455 B at the "small" preset.

## 4. A verifier with only a root

The table can be replaced by a path in a tree of Ascon calls with 160-bit nodes. Such short nodes resist second preimages but not collisions. So the tree is salted by a *beacon*, a public random value that appears once the keys are fixed, and a changed ring needs a new salt and a new tree. A proof comes to 10,571 B at 2^10 and 19,385 B at 2^20, with 13 / 7 ms, or to 15,109 B with a larger seed tree and 104 / 67 ms (*sketched*, [proofs.md](proofs.md#4-the-host-and-the-ascon-tree-sketched) §4).

**The root has to be computed from the ring.** Anyone who knows the salt first can find a collision in 2^80 steps. A dishonest root is therefore not guaranteed to limit the number of members. It cannot frame any of them, and a proof under it hides the prover, though only among the honest keys that have a path to that root.

## 5. A weak device and an untrusted host

Each committed bit is the slope of a line, and the verifier learns one point on each line. The ring enters only through the polynomial T(sX + u), where u holds the intercepts of the selector's lines.

1. Given the ring's hash, x and the message, the device expands a fresh seed tree, and sends its index and u.
2. The host returns the lower coefficients of T(sX + u).
3. The device takes its own public key as the top coefficient, and finishes the proof of section 3.

The device sends 176 B at 2^10 or 544 B at 2^20, and receives 432 B of coefficients. **It must use each seed tree once,** since two openings reveal the key. The statement salts that tree, so no step can precede the input. Steps 1 and 2 could, if all proofs hashed the statement only into the first challenge (*sketched*).

The host learns nothing about other inputs, and it cannot alter the message (*sketched*, proofs.md §4). Yet, as in PLUME (2022/1255), **a hosted proof counts as made by name.** By replying with zeros, a host ends up holding a proof that anyone can check against the member's key.

## 6. Proofs, tests and prior art

Every result on this page that is marked *proved* has a proof in [lean/Vrf/Ring](../../lean/Vrf/Ring/THEOREMS.md). Theorem 1 applies to classical queries to random oracles. It is proved for any function, ring and proof system, and then for the circuit of §3 on a ring of any size, with its parameters checked at 4,428 B. What these proofs still assume are the two properties of Ascon's mode in §2 (committing and weak PRF). Each is expressed as the advantage of a named program, counting its calls but not its time. Lean does not apply the theorem to stock masks, the slim proof, the shorter circuit of a proof by name or the tree, and has no theorem on the host.

For the 4,428 B proof the hashes are those of the code's SHAKE suite, on which Theorem 1 counts each of the attacker's queries twice, and in Theorem 2 those of both suites. Theorem 2 assumes the quantum forms of these properties. For a verifier that holds only a root, its reductions are proved in a general form, which gives no bound for the tree (proofs.md §5).

ref.py made and verified the 4,428 B proof, directly and through a host, and in c/crosscheck.py the 4,033 B proof too. It rejected five naive cheats: an outsider, a false value, another message, a lying host and a selector that sums three keys (*measured*). [The C prototype](c/README.md) and [the Rust](rust/README.md) have longer tests.

Ring VRFs are from 2023/002, whose UC definition, unlike our games, allows adaptive corruption. Linkable ring signatures call a scope an event (2024/553). The selector is from 2023/1573 and 2025/113, and the latter also has a bound key with a PRF tag. Shorter selectors appear in 2026/1722, together with a ring signature from syndrome decoding whose key already pays for 2^20 users. It has no output or linking tag. Its size is 3,563 B at 2^10 and 3,673 B at 2^20 (*quoted*, Table 10), which is smaller than our rows. 2026/772 proposes a ring VRF from lattices, with a proof that is linear in the ring. Adding a random string at each level of the tree is Bellare and Rogaway's idea (1997/009). The ring signature of 2018/475 also proves a key and its Merkle path in the head. At 2^10, the tree of 2024/1414 comes to 60 kB (*quoted*, Table 1).

The linkable ring signature of [note 000012](../../../000012-pq-zcash/notes/keys/hash-ring-signature.md#ring-signatures) does not prove a hash. With 128-bit seeds it takes 2,796 B at 2^10 and 3,151 B at 2^20, and each of its keys has one tag and eight uses.

## 7. Open problems

1. Hide the member from the host, or reuse a membership proof unlinkably.
2. Prove Theorem 1 under adaptive corruption, and prove Theorem 2 without the longer salt.

## Analysis and limits

[Our analysis](../../analysis/s-ring.md) does not break the design. It recomputes the sizes, tests the circuit and the order of the host's messages, and shows that a host can name the member. The sizes with a larger seed tree come from calc.py alone, unless marked †, and so do the proof by name and the tree at 2^30 or with stock masks.

Our dedicated cryptanalysis of the Ascon mode is brief ([a-cipher-modes](../../analysis/a-cipher-modes.md)). Against this design's 160-bit key it finds nothing better than key search, at roughly 2^142 gates. Among 2^30 keys a variant of it costs about 2^141, the same as bicliques on AES-128 (*estimated*: analysis/s-ring.md, finding 3), so a larger deployment calls for a longer k3. The tree and the host are sketched. The provers that read a ring of 2^10 are the only ones that were timed from start to finish. The analysis leaves out quantum attacks on the mode and the "Slim" column.
