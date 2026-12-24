# The plain VRF from a committed key and a VOLE-in-the-head proof

A VRF can be built in much the way that FAEST builds a signature ([note 000006](../../../000006-faest/README.md#how-faest-signs)). The public key is a commitment to a secret key, the value is a keyed function of the hashed input, and a VOLE-in-the-head proof shows that one key fits both. We first shorten that proof (§2), and then put two functions inside it: the Ascon permutation (§3) and a sum of two AES blocks (§4). A variant uses AES in the way that the first uses Ascon (§5).

The proof grows *seed trees*. Each seed expands into its children, the leaves give the prover's random shares, and a proof opens every leaf except those that the challenge keeps hidden. *Hashed trees* expand their seeds with a hash. *AES trees* do so more quickly, with AES under keys that are fixed for the proof (§2).

[rust/](rust/README.md) implements the Ascon VRF with AES trees, at all three speeds: the recommended parameter set, a fast set with longer proofs and a slow set with shorter ones. Its README lists times and constant-time checks for that implementation. The times measured on this page come from the C prototypes, which run faster.

## Summary

**A VRF that meets the full goal, at the estimated costs of the attacks cited and analysed here, with a public key of 56 bytes and 4 ms to prove, takes 3.5 kB from Ascon. With 40 ms, one from AES with no new mode takes 5 kB.** The *Ascon VRF* is the smaller and faster, but keys the permutation in a way of our own. The *AES-sum VRF* is the most conservative design on this page, because its pseudorandomness reduces to AES as a pseudorandom permutation (PRP).

The [*full goal*](../../README.md) is a stateless VRF for 2^64 arbitrary inputs, with a transparent setup and a non-interactive public proof. Its outputs are unique and unbiased even under a maliciously made key, all at NIST category 1, the level of AES-128. The attacker may be quantum, but its evaluation requests are classical.

Each design is named for the function that computes its value. Besides Ascon and the AES sum, the *AES-mode VRF* makes one AES call keyed by the hashed input (§5). A *mode* is a way of making the keyed function from a permutation or a cipher, and the modes of the Ascon and AES-mode VRFs are new. The *128-bit form* of the Ascon VRF has a key of 128 bits in place of 136, and a key search leaves it short of category 1.

The table compares them with ECVRF (RFC 9381) and with the *linking tag* of 2025/113, an AES function of the ring and the message, under the signer's key, that makes a ring signature linkable. The *bare key* of the last row is a proof whose whole witness is a 128-bit key. Our rows use AES trees unless the row says otherwise, and later sections call the two rows in bold the *bold rows*.

[The page on soundness](../../SOUNDNESS.md#words) explains the marks *proved*, *sketched*, *measured*, *computed* and *estimated*. A *quoted* figure is taken from the paper named. Citations such as 2025/113 are ePrint numbers.

| Design | Uniqueness needs, beside a sound proof | Pseudorandomness rests on | Proof, B | Key, B | Prove / verify, ms |
|-|-|-|-|-|-|
| ECVRF | | discrete logarithms | 80 | 32 | 0.1 / 0.1 (*estimated*) |
| Linking tag of 2025/113, with a ring of eight (*quoted*, Table 1) | | ideal AES | 9,840 | 32 | 12 |
| **Ascon VRF** | nothing more | Ascon in a new mode | **3,464** | 56 | 3.3 / 1.4 |
| The same, fast | | | 4,103 | 56 | 0.53 / 0.23 |
| The same, slow | | | 3,204 | 56 | 23 / 9.7 |
| Its 128-bit form, which is five bits short (§3) | Ascon binding the key | | 3,455 | 56 | 3.2 / 1.4† |
| **AES-sum VRF**, with hashed trees | AES binding the key | AES as a PRP | **4,962** | 48 | 38 / 22 (*estimated*) |
| The same, with AES trees | | | 4,415 | 48 | 29 / 17 |
| AES-mode VRF | AES binding the key | AES in a new mode | 3,799 | 48 | 25 / 13 |
| A bare 128-bit key | | | 2,150 | | 3.0 / 1.6† |

Hashes are random oracles in all our rows. The sizes are *computed* by calc.py, and for our designs in this table they are also *measured* on real proofs. A † marks a time *measured* on a complete C implementation. The times for the Ascon VRF are scaled from its 128-bit form; run side by side, that form was up to 8% faster (*measured*; binding_key.out and analysis/s-symmetric/cprover.out). For the two AES designs on AES trees, the proof system is measured and the AES circuit is *estimated*. The times are from the fastest run; under load the machine ran up to 2.5 times slower.

An evaluation without a proof runs in about 1.5 µs with Ascon (*measured*, bench.json), and in about 1 µs with AES (*estimated*). The [lattice VRF](../d-lattice/README.md) has shorter proofs, of 886 B, but needs a 323 kB key.

**The catches.**

- **The times of our rows with AES trees assume AES to be an ideal cipher inside those trees,** and uniqueness needs that assumption too. The theorems are *proved* for hashed trees, and for that cipher in sections 10 and 11 of [proofs.md](proofs.md). For the fast Ascon VRF, the soundness proof for AES trees needs the commitment to each leaf to have 19 bytes in place of 17, and the table's fast row counts the 28 B that this adds. Hashed trees, at a similar time, bring the Ascon VRF up to 3,879 B.
- **The modes are new.** They appear in no standard, and their pseudorandomness reduces to games that are bounded only for ideal primitives. They have had only our own cryptanalysis, which is in [a-cipher-modes](../../analysis/a-cipher-modes.md). Since a query can test two keys, the AES mode and the AES trees lose one bit. The bound for the trees loses two.
- **Counting memory as free, a key search costs about 2^142 gates through Ascon and 2^141 through the AES trees.** The target is 2^143, the nominal cost of a search for an AES-128 key, yet the published bicliques on AES-128 (2011/449) take 2^141 as well (all *estimated*).
- **These designs do not reach category 3,** the level of AES-192. Ascon's 320-bit state limits its mode to 160 bits of security, by the birthday bound. The AES-sum VRF stops at 128 bits whatever its key length, because an input hashes to two blocks.
- **Uniqueness assumes more in three designs.** The AES-sum VRF, the AES-mode VRF and Ascon's 128-bit form assume that nobody can *name* a public key with two secrets, that is, output such a key, whether or not they know the secrets. This assumption is not efficiently falsifiable. For 15 B more in each tree, which lengthen the leaf commitments to 32 bytes, collision resistance of the key's commitment is enough (on paper and for hashed trees, proofs.md §6).
- **Many users.** Pseudorandomness of the whole VRF is proved for many users, with no factor for their number, only for the Ascon VRF. For the others it is proved for one key, and n users can lose a factor of n. No bound here lets the attacker corrupt an honest user.
- **As they stand, these designs are not universally composable.** If the keyed function is pseudorandom at chosen inputs, an efficient simulator cannot recognise a corrupt owner's value before it sees the proof (*sketched*). Against classical queries, a protocol that needs this must make a proof of knowledge of the secret, of a few kB, part of the public key that is registered and hashed.
- **A large part of the gain over 2025/113 is in the proof system.** For Ascon the bulk of it comes from [residue masks](#residue-masks), a cheaper commitment to the random field elements that hide the prover's constraint polynomial. These come from FAEST v3, and signatures would share the remainder.
- Neither the AES-sum VRF nor the AES-mode VRF has a complete prover in C.

**Quantum queries.** The bounds on this page concern classical queries, in the random-oracle model (ROM), and unless we say otherwise those on prediction are for one key. An attacker with c classical queries, and q quantum ones in D rounds, does *work* (√c + 2√(qD))², and D is its *depth*. Soundness, and with it uniqueness, also holds against quantum queries for both kinds of tree (proofs.md §6 and §10). The bound rises above 1/2 at work 2^121 for AES trees, and at about 2^124.4 for hashed trees whose challenges hash digests of the earlier rounds ([proofs.md §8](proofs.md#soundness-proved)).

For pseudorandomness, [proofs.md §8](proofs.md#8-quantum-queries) handles quantum queries without added bytes in the proof. Its tight reductions are for hashed trees, with a prover that follows [three rules](proofs.md#hiding-under-three-rules-proved), under which the coins do not derive from the witness. **No program here follows these rules.** Under them the AES-sum VRF still reduces to AES as a PRP (§4). The bounds for Ascon count each *request* for an output or a proof as a round, so with hashed trees, the 128-bit key and an ideal permutation they cover only 2^53.7 quantum queries after 2^64 sequential requests. For derived coins and for AES trees, as in our programs, only the Ascon VRF has a bound, which loses a further factor of 4D + 1. With AES trees, one key owner, 32-byte inputs and an ideal permutation, that bound reaches 1/2 at roughly 2^49/(4D + 1) quantum queries after 2^64 requests, for D up to 2^19, and at roughly 2^81/(4D + 1) after 2^32, for D up to 2^32 <sup>[Lean](../../lean/Vrf/Symmetric/Statement/CrateIdeal.lean)</sup>. The salt hashes the value, and the loss comes from salts that are hashed before their proofs. Removing it, at any depth, is an open problem.

**Against ECVRF.** Like ECVRF, these designs have arbitrary inputs, no state, small keys made at once, uniqueness under any key, unbiasability, and batch proofs under one key. In bytes, the bold rows are 43 and 62 times larger. The fast Ascon VRF is 51 times larger in bytes, but only 5 times slower to prove and 2 times slower to verify. All of them lose the key homomorphism, by which adding two keys multiplies their values, along with the cheap sharing, blinding and public key derivation that it brings. Unlike BLS proofs, theirs are not unique and do not aggregate.

## 1. The common frame

The secret is a key k. The public key is a random 16-byte seed with a deterministic commitment to k. On input x the owner computes

    h = H(pk, x),    y = F(k, h),    output = H'(pk, x, y)

and sends y with a proof that one k fits both pk and y. Three things are needed.

- The commitment must bind k against its owner.
- F must be unpredictable at random h. The attacker may hash 2^128 inputs before choosing which to ask for, so h needs 256 bits.
- The constraints must determine y for every key, including keys aimed at a zero S-box input.

Each input then has one true value, and unbiasability follows from H' (2024/435). The value alone need not commit to the key, so pk must stay in both hashes.

The proof's salt is not sent. It hashes the relation, the parameters, pk, x and y, and the prover is deterministic. **Two different proofs under one salt reveal the key.** A variant that signs a message, adds a ring or uses fresh coins should send a random salt. The [rules for FAEST signers](../../../000006-faest/README.md#recommendations-for-signers) on counters and keys apply too. Take the least valid counter in the proof of work of §2, and take pk from one's own key, since a proof of a false statement leaks.

## 2. The slim proof

In VOLE-in-the-head the prover grows τ trees of seeds, and a final challenge Δ of b bits hides one leaf in each. For each committed u the verifier then holds a *tag* uΔ + v in K = F_2^128, where the prover knows v. Constraints are free. Only the *witness* (the ℓ committed bits) and the degree d cost bytes. We change the proof of FAEST v2 (2026/164) in three ways. The first is that of FAEST v3 ([note 000006](../../../000006-faest/README.md#security-proof)), and we add the other two. We call the result the *slim proof*. Files, programs and identifiers call it lean (lean.py, lean.c, `leanQuantum`), with no link to the proof assistant Lean.

### Residue masks

Each degree requires one random u in K as a mask. FAEST v2 commits to u bit by bit in every tree, using 176 B with eleven trees. FAEST v3 uses 55 B by the steps below (specification v3.0, §6), and we do the same.

1. Give tree i its own irreducible polynomial p_i over F_2, and let Δ mod p_i be its hidden index. The tree yields shares of uΔ mod p_i for a random u, with nothing sent.
2. The polynomial uΔ is determined by 127 further bits of residues. At small moduli these take 312 products f(u)·g(Δ) of linear forms over F_2.
3. The tags of the first 128 witness bits, δ, give the verifier a label L + g(Δ)·δ, as in free-XOR garbling. So each product costs one bit: Hash(L) + Hash(L + δ) + f(u).
4. A *line check*, as in FAEST v3, replaces the consistency check of v2. The verifier picks four random combinations of all tags and, unlike in v3, of all quadratic constraints. The prover states the line in Δ on which each lies, under four more masks.

### Leaf commitments that do not bind

The prover commits to each leaf. An *opening* is a list of seeds that gives every leaf but the hidden ones, such that these leaves fit their commitments. Once the commitments are sent, each opening fixes a challenge Δ and the verifier's tags.

A cheat can make the tags any function of Δ, so soundness is a union bound over triples of openings. A triple that is not collinear passes the line check with probability 2^-512. That bound has room for 2^128 openings, and b is only about 112.

So a leaf's commitment can have 17 bytes in place of 32. An owner can find several seeds for one commitment. But the tree ties the leaves together, and the *average* number of seeds for a leaf stays near one. With hashed trees at the bold rows' parameters, there are fewer than twice as many openings as challenges. For AES trees the proved count is looser, at 2^122.5 for Ascon (proofs.md §10).

### Cheap leaves and grinding

*Grinding* is a proof of work on the last challenge. MQOM is an MPC-in-the-head signature ([note 000008](../../../000008-threshold-mpc-in-the-head/README.md)). In one of its variants the seed trees are *correlated*: their leaves sum to a given offset. The next paragraph describes the AES trees. Hashed trees have the same shape, with a hash in place of AES in the trees and in the proof of work.

The leaves of each tree sum to δ, as in MQOM, so those 128 bits cost nothing. Leaves come from AES under keys fixed for the proof (2026/615, §4.6). For the Ascon VRF they take 25 ns each (*estimated* in calc.py, by a formula fitted to lean.c), against about 80 in [the cost model](../../model/proofs.md) that our folders share. The proof of work that shortens Δ uses AES-256 (after 2026/1625), and is set so that a forgery needs 2^128 calls.

### Size and security

With M = 4 masks at degree 2, and M = d + 3 otherwise, and commitments of c bytes, the proof takes

    16·b + τ·(c + (ℓ − 128)/8) + 55·M + ⌈b/8⌉ + 4 + |y|   bytes.

The bold rows have (τ, b) = (9, 112) for Ascon and (9, 115) for AES-sum, both with c = 17. The formula counts the parts of the proof in Lean, and gives our bytes in the summary and in the first table of §6 (*proved* <sup>[Lean](../../lean/Vrf/Symmetric/Rows/Statement/Size.lean)</sup>).

**Soundness (*proved*, Theorem 2 of proofs.md).** <sup>[Lean](../../lean/Vrf/Vole/Statement/Numbers.lean)</sup> With hashed trees, at the parameter sets of the summary and of the first table of §6, a false statement passes after q queries with probability at most 1.03·q/2^128, plus 7q²/2^256 for hash collisions. Theorem B gives this bound with 19 in place of 7 for the rows with AES trees, under ideal ciphers, with longer commitments for Ascon within 0.5 ms (proofs.md §10 <sup>[Lean](../../lean/Vrf/Vole/Statement/CipherSound.lean)</sup>). The slim proof is known to be a proof of knowledge only with 32-byte commitments. Our VRFs do without that, because nobody can name a public key of theirs with two openings, which is proved for the Ascon VRF and assumed for the others.

**Hiding (*proved*, Theorem 3).** <sup>[Lean](../../lean/Vrf/Vole/Statement/Direct.lean)</sup> With hashed trees and a nonzero δ, proofs can be simulated, except that each query tests one guess of δ. With AES trees and unpredictable salts, the bound allows about four guesses for each query (Theorem C, proofs.md §11 <sup>[Lean](../../lean/Vrf/Vole/Statement/CipherHide.lean)</sup>). So δ must be unguessable, even to those who know other parts of the witness ([note 000011](../../../000011-bitcoin-upgrade/17-faest-pitfalls.md#the-key-must-come-first)). In our VRFs only the owner knows any part of the witness, and δ is the first 128 bits of the key, so those guesses amount to key search.

**Prior art.** Commitments that do not bind, and the idea of [Lemma 1 of proofs.md](proofs.md#counting-openings-proved), which bounds the chance that two seeds fit one parent of two leaves, are from 2024/1004. Such commitments appear in VOLE-in-the-head in 2025/1077, together with correlated AES trees and a consistency check that restores binding. Residue masks and the line check are taken from FAEST v3, which also has 312 products at 128 bits and d + 3 masks (specified in [note 000006](../../../000006-faest/faest-v3-security/tex/scheme.tex)). The vole-mole project of Cloudflare Research showed that a hidden label tests a guess of δ ([note 000006](../../../000006-faest/README.md#security-proof)). Correlated trees are from Half-Tree (2022/1431), and the key is used as the offset in 2023/1685 and 2024/1004 ([note 000008](../../../000008-threshold-mpc-in-the-head/tex/sec-related.tex)).

## 3. The Ascon VRF

Ascon's 320-bit permutation is wide enough to bind a key in one call and to absorb an input in another, and narrow enough that a state is cheap to commit. Let P be its 12 rounds and Λ its linear layer. The state has five 64-bit lanes, numbered 0 to 4, and a tuple lists them in that order. The key is two lanes k1 and k2 and one byte k3, and h has 320 bits.

    F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2)

Ascon proper, too, adds the key at both ends of its initialisation. F departs from that initialisation in the input's lanes, in hashing all 320 input bits, and in placing the second addition before the last linear layer.

The public key is *self-binding*: it commits even a dishonest owner to one secret, whatever the permutation is. Let w be the 200 bits (k1, k2, k1 AND k2, k3), and let P_11 be the first eleven rounds. With three independent hashes, the public key is (seed, p1, p2).

    (z1, z2) = P_11(H(seed) + (k1, 0, k3, 0, k2)),   in halves of 160 bits
    p1 = z1 + M1·w,   where M1 is a random matrix drawn from H(seed)
    p2 = z2 + M2·w,   where M2 is a random matrix drawn from H(seed, p1)

The witness is w and the state after round 6 of each call: 840 bits. The S-box never multiplies lane 2 by lanes 0 or 4, so rounds 1 and 12 are affine in w. A round has degree 2 forwards and 3 backwards. The constraints equate three rounds forwards with two backwards, after round 4 and after round 9, at degree 9. FAEST v3 meets in the middle of AES's rounds in the same way (its §7.2).

**Security.** At most 2^10 keys share p1, and M2 separates them. So the key binds whatever the permutation is, with error 1.01·q/2^141 (*proved*, proofs.md §9 <sup>[Lean](../../lean/Vrf/Symmetric/Keys/Statement/Stages.lean)</sup>).

For an ideal permutation, prediction succeeds with probability at most 1.01·q/2^128 after 2^64 values (*proved*, proofs.md §4 <sup>[Lean](../../lean/Vrf/Symmetric/Sharp/Statement.lean)</sup>). The same section proves 1.03·q/2^128 for many honest keys, where q counts each key and value twice. Here a list of guesses that holds k1 and k2 also counts as a prediction, and pseudorandomness reduces to prediction in this sense (*proved* for many uncorrupted users and all three speeds under one key, proofs.md §9 <sup>[Lean](../../lean/Vrf/Symmetric/Many/Statement/Ascon.lean), [Lean](../../lean/Vrf/Symmetric/Sets/Statement/Crate.lean)</sup>).

With AES trees the reduction makes four guesses for each call, honest calls included, and after 2^64 proofs it adds at most 2^-36 + N/2^131 + (2N/2^128)², where N counts all calls, the honest ones three times. Each of up to 2^64 keys adds 2^-130, and if one key serves all three speeds, each request counts as three proofs. These figures are for a finite set of inputs.

For the real permutation the hardness of such prediction is the assumption, and the margin lies in the ten inner rounds. The nearest published attack recovers the key from 9 rounds of the initialisation in 2^124, given the full state and chosen nonces (2025/1029). Our attacker has only hashed inputs, and every linear trail over six rounds has squared correlation at most 2^-132 (2022/1377).

**Why the key is 136 bits long.** The *128-bit form* adds (0, k1, k2, 0, 0) to the input, and has F(k, H(seed)) as its public key. This saves a byte in each tree. Against that, the whole output is public, which allows six rounds forwards and four backwards to be interpolated in the key. An exhaustive key search in this form costs 2^138.2 gates and 2^117 bits of memory, or 2^140.3 using little memory (*computed*, [a-cipher-modes](../../analysis/a-cipher-modes.md)). The byte k3 lifts that search to about 2^145, and the best search then runs backwards, in about 2^141.7 (*estimated*, [s-symmetric](../../analysis/s-symmetric.md)). On hashed inputs, our attacks short of exhaustive search reach [seven of the twelve rounds](../../analysis/a-cipher-modes.md#4-families-that-stop-short). These searches are on our mode. They rely on its showing all 320 bits of the output, which Ascon's standard modes do not.

## 4. The AES-sum VRF

The Ascon VRF asks the reader to trust a new mode. This design uses AES in the ordinary way, under a secret key, and pays for that in bytes.

One block would not do. About 2^64 hashes find two inputs with the same 128-bit block, and the value of one gives away the other's. So hash the input to two blocks, h = (a, b), and add their encryptions.

    F(k, h) = AES_k(a) + AES_k(b)
    public key = (seed, AES_k(c), AES_k(c + 1)),   where c = H(seed)

**Why the sum is unpredictable.** Draw each hashed input as an edge between its two blocks. Around a cycle every block's encryption appears twice, so the values add to zero, and the last follows from the others. But this graph is unlikely to have a cycle until there are nearly 2^127 edges, so no value is a sum of others. If AES were a random function, each unopened value would then be uniform. A random permutation makes any event on the 2^65 blocks in use at most 7.4 times as likely, so a guess remains nearly as hard.

> **Theorem 4** (*proved*, proofs.md §7 <sup>[Lean](../../lean/Vrf/Symmetric/AesSum/Statement.lean)</sup>). Let q ≤ 2^126, where q also counts the hash of each evaluated input. An attacker who sees 2^64 values lists k or the value of a chosen unopened input, among q guesses, with probability at most ε + 10q/2^128. Here ε is the advantage against AES as a PRP, with 2^65 + 4 queries and two further AES calls for each guessed key.

The output is a hash of the value, so it is pseudorandom for as long as the value cannot be guessed. The proofs add only guesses at the key (Theorem 3), which this bound covers. With hashed trees, pseudorandomness thus needs only a PRP and the random oracle: for one owner and classical queries, the advantage is at most ε + (10q + 1)/2^128, plus terms for hash collisions and for a failed proof of work (*proved*, proofs.md §7 <sup>[Lean](../../lean/Vrf/Symmetric/Rows/Statement/Table.lean)</sup>). With AES trees the trees' ciphers are taken as ideal, and as independent of the AES inside the function.

**Quantum queries.** Even an attacker who hashes in superposition finds a cycle or a large component with probability at most about 3W/2^128, for work W ≤ 2^124. So with hashed trees and a prover under the three rules, one owner's VRF reduces to the same PRP, queried classically, and to the chance that a second key fits the honest public key. At W = 2^100 the other terms add to less than 2^-12, and count twice (*proved*, [proofs.md §8](proofs.md#the-aes-sum-vrf-proved) <sup>[Lean](../../lean/Vrf/Symmetric/Rows/Statement/QuantumSum.lean)</sup>). For the prover of lean.py, whose coins derive from the key, we have no such bound.

**Uniqueness** needs one more property of AES, since a PRP promises nothing about keys that the owner chooses. The public key's two blocks put 256 conditions on a 128-bit key, and we assume that nobody can name a public key that two keys fit. That holds for an ideal cipher (*proved*, proofs.md §4 <sup>[Lean](../../lean/Vrf/Symmetric/Keys/Statement/Calls.lean)</sup>), and Lean keeps it as a term for AES itself. With 32-byte leaf commitments the proof has an extractor, and it is enough that nobody can *find* two such keys (on paper and for hashed trees, proofs.md §6). This takes 5,097 B in place of 4,962 B.

**Cost.** The proof covers the key schedule and four AES calls, which take 1,856 witness bits at degree 15, against Ascon's 840 at degree 9. The constraints fix each S-box's output even at a zero input, so an owner gains nothing by aiming a key at one (*proved*, proofs.md §4 and §6).

**Prior art.** The design starts from the linking tag of 2025/113, which was made for threshold ring signatures and has a circuit of the same size. So the summary's gap in bytes is not due to the function, and in our proof system that tag would tie with this design. The AES constraints extend FAEST's: the norms of v2, and the meeting in the middle at high degree of v3. The argument about cycles is that of the Benes construction (Aiello and Venkatesan, Eurocrypt 1996; see 2005/004).

## 5. The AES-mode VRF

This variant is the Ascon VRF's idea with AES alone. Take h = (a, b) and F(k, h) = AES_a(k + b) + k, with a of 192 bits. Two such calls to AES-128 bind the key. As in FAEST-EM the cipher keys are public, so their schedules stay outside the proof, and committing to about every third state gives 1,152 bits at degree 15. That saves about 600 B over the AES-sum VRF on AES trees, but the mode is justified only for an ideal cipher. There, prediction succeeds with probability at most about 2.04·q/2^128 for q ≤ 2^120 (*proved*, proofs.md §4 <sup>[Lean](../../lean/Vrf/Symmetric/AesMode/Statement.lean)</sup>). Uniqueness needs the same assumption on naming a key as in §4. Against quantum queries, the bound for an ideal cipher covers the function but not a key that two calls bind (proofs.md §3).

**Why a has 192 bits.** One AES call under a tests a guess at k for every input that hashes to that a. With 128 bits an attacker could collect five such inputs, and find the secret in 2^125.8 calls with 2^20 memory (*computed*, calc.py and [s-symmetric](../../analysis/s-symmetric.md#5-with-aes-128-our-aes-mode-is-two-to-three-bits-short-even-with-little-memory)).

## 6. Bytes against time

These are the fewest bytes within a mean proving time. Most of that time can go on the proof of work, which varies geometrically. Ascon appears in both tables in its 128-bit form, to which the 136-bit key adds at most one byte per tree. The columns up to 30 ms are for AES trees, and † marks the rows with a complete C implementation. At 0.5 ms, the soundness proof for AES trees needs longer leaf commitments, which take 28 B more for Ascon. The bare key needs none. FAEST v2 signs in 0.5 ms with its set 128f and in 3.9 ms with 128s (*quoted*, 2026/164, Table 5), and v3 in 0.35 and 2.2 ms (*quoted*, its Table 9.1).

| Design | 0.5 ms | 1 ms | 4 ms | 30 ms | Hashed trees, 4 ms (*estimated*) | The same, 40 ms |
|-|-|-|-|-|-|-|
| AES-sum | | | 5,412 | 4,415 | 6,940 | 4,962 |
| AES-mode | | | 4,299 | 3,799 | 4,975 | 4,170 |
| Ascon† | 4,061 | 3,714 | 3,455 | 3,197 | 3,867 | 3,488 |
| A bare key† | 2,250 | 2,216 | 2,150 | 2,069 | 2,315 | 2,183 |

The next table shows what the changes of §2 save at equal work. It gives bytes at [the cost model's](../../model/proofs.md) two presets, small / fast, which allow as many leaves and hashes as FAEST v2's 128s and 128f. The middle row is in essence FAEST v3's proof system, and has most of the saving. [The ring VRF](../d-ring/README.md) and [key transparency](../d-sys-transparency/README.md) build on it.

| Proof system | Ascon | AES-sum | AES-mode |
|-|-|-|-|
| FAEST v2's, as the cost model prices it | 4,858 / 6,518 | 6,946 / 9,758 | 5,802 / 7,990 |
| Residue masks on FAEST's tree, as in v3 (`crtmask.price`) | 3,912 / 4,696 | 5,674 / 7,210 | 4,706 / 5,714 |
| The slim proof (lean.py) | 3,762 / 4,458 | 5,476 / 6,956 | 4,508 / 5,460 |

## 7. What limits further gains

**The seeds.** Of the Ascon VRF's 3,464 B, seeds take 1,792 and leaf commitments 153. Masks take 660, the witness 801 and the rest 58. Each bit of challenge costs a seed, and a quarter of a second of proving lowers the bare key only to 2,002 B. ECVRF's size is out of this proof's reach.

**The function.** A bare key takes 2,150 B in this proof with AES trees at 4 ms. So no choice of function saves more than about 1.3 kB over Ascon.

**A long-lived public key takes over little.** The trees cannot move into it, because a known Δ checks nothing that is chosen later. With an ideal primitive alone, two calls are necessary under a mild condition on the relation (*proved*, proofs.md §5 <sup>[Lean](../../lean/Vrf/Symmetric/Keys/Statement/OneCall.lean)</sup>), and the Ascon VRF makes two.

## 8. Files

calc.py prints the prices. lean.py specifies the protocol and runs the three VRFs, at full parameters and with hashed trees. In lean.py the Ascon VRF is named `ascon-self-binding`, and `ascon` is its 128-bit form. lean.c uses AVX-512 and runs both forms with AES trees. It also produces the times, and it makes the test vectors of the crate in rust/. bench.py drives it, and the measured times are kept in bench.json. The ciphers' circuits, and the proof with residue masks on FAEST's own tree (proofs.md §1), are in ref.py, crtmask.py and onetree.py. The checks are in tests.py. Each saved output has the suffix .out. [runs.toml](runs.toml) lists the commands. To rerun them, use `python3 run.py designs/d-symmetric` in the note's folder.

Because lean.py and lean.c differ in their hashes and encodings, their keys, outputs and proofs cannot be exchanged. The Rust crate produces the same bytes as lean.c. Unlike the crate, lean.c accepts only 32-byte inputs, and its verifier writes an output even when it rejects a proof. The caller must therefore check the verdict. The verifier in ref.py does not check a proof's length itself but leaves that to the caller. If the caller omits the check, the verifier accepts a proof with zero bytes appended.

## What we checked

[s-symmetric](../../analysis/s-symmetric.md) recalculates the sizes and the constants of the theorems, subjects the AES circuits to 488 faults, and reproduces Ascon's times at 0.5, 4 and 30 ms within 8%. [a-cipher-modes](../../analysis/a-cipher-modes.md) attacks the modes and the AES trees. Neither finds a break. The attack that gains most is the key search on the 128-bit form of our Ascon mode (§3).

tests.py checks Lemmas 1 and 2 of proofs.md by exhaustion on toy trees. It recovers the key from two proofs that share a salt, and confirms that hashing the parameters into the salt stops this. It also alters proofs from lean.c and lean.py, and none is accepted. These checks do not cover quantum queries.
