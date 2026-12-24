# Key transparency with private labels and key rotation

With key transparency, a messaging service can publish its directory of users' public keys so that anyone can audit it. To keep names private, the server stores each entry at a *label*, a VRF value of the name. To recover from theft of the VRF key, the server *rotates*. It moves every entry to its label under a new key, and proves that nothing else has changed. The period that one key serves is a *generation*. We rebuild both private labels and rotation from post-quantum primitives below.

## Summary

**Symmetric primitives rebuild the entire system, yet no single design here matches every classical price.** One design rotates the key at roughly the classical cost, with lookups 2.2 times as large. Another, with an honest auditor, answers lookups of present names at the classical cost, and its server spends five to six times as much on each rotated entry. In both designs, a proof that a name is absent requires four times the bytes, and about 30 times the server's time.

1. A **rotatable permutation** is a keyed permutation that gives the labels, so that a new label is a function of the old label and the two keys (section 3). It takes the place of the VRF in the published systems SEEMless (2018/607), Parakeet (2023/081) or ELEKTRA (2024/107), without changing their trees. Each rotation is a single sumcheck between two public lists, the old labels and the new, whose only secrets are the two keys. The [alternating Ascon VRF](#the-alternating-ascon-vrf), [recommended by the note](../../README.md#what-to-use) as *Ascon rotation*, works for any name. Its labels come from a keyed form of the Ascon permutation in even generations and from its inverse in odd ones. For telephone or account numbers plain AES is enough, and the labels of this *AES permutation* are half the classical size.
2. The **anchored directory** uses the VRF once per name, to place the name's first entry in a generation, its *anchor*, and lets the auditors check it. Each later entry of the generation sits at a *pointer*, a label that the entry before it fixes (section 4). Lookups of present names then include no zero-knowledge proof.
3. If users check rotations themselves, **any VRF will do**, with one proof per lookup. The VRF places a name's first entry, and each later one sits at a pointer, here the hash of a salt in the entry before. Mobile numbers need no proof at all, because a *snapshot*, a Merkle tree with a first entry for each number, registered or not, replaces the VRF (section 5).

The figures below are for WhatsApp's scale (section 1) and count Merkle paths. The download is what an auditor fetches for one rotation. Sizes are *computed* by calc.py, and a † marks those whose zero-knowledge proofs ref.py, our reference implementation in Python, *measured*. Times are *estimated* except where marked; the measured times for the sumcheck of section 2 come from prover.c, a prover in C. [runs.toml](runs.toml) holds the commands, and running `python3 run.py designs/d-sys-transparency` from the note's folder repeats them.

The rows that rest on DDH are the classical baselines for cost. *Rotatable ECVRF* rotates by raising every label to a secret power, as in Chen et al. (2022/1264), and it is *tuned*: its proofs are batched, its lookups are timed by [our yardstick for a fast ECVRF](../../model/timings.md#yardsticks), and its rotations use a faster curve (section 1).

The zero-knowledge proofs of the bold rows use VOLE-in-the-head (2023/996), the proof system of [FAEST](../../../000006-faest/README.md#how-faest-signs), in which the prover commits by growing trees of seeds. They take the form from [d-symmetric](../d-symmetric/README.md) that keeps FAEST's own trees, which we call the *plain proof*. The rows for d-symmetric's Ascon VRF and the lattice VRF take the sizes and times of those VRFs from their own pages.

| Design | Lookup, B | Absent name, B | Labels of a lookup: server / client, ms | Rotation: server / auditor, core-days | Download, TB | Pseudorandomness rests on |
|-|-|-|-|-|-|-|
| *Auditors check rotations* | | | | | | |
| Rotatable ECVRF, tuned | 3,828 | 1,308 | 0.24 / 0.14 | 14.5 / 3.5 | 3.2 | DDH |
| **Alternating Ascon VRF** | 8,572† | 5,156† | 3.5 / 2.4 | 9.2 / 0.4 | 4.0† | Ascon |
| **AES permutation**, short names | 9,670† | 6,302† | 9 / 3 | 17 / 0.3 | 1.6† | AES |
| Rotatable ECVRF, on a tree as small as the next row's | 3,444 | 1,180 | 0.24 / 0.14 | 0.9 / 0.2 | 0.2 | DDH |
| **Anchored directory** | **3,356** | 5,028† | 0.003 / 0.006 | 5.0 / 0.2 | 0.8† | Ascon |
| *Users check rotations* | | | | | | |
| ECVRF and pointers | 3,380 | 1,180 | 0.1 / 0.1 | 0.4 / none | none | DDH |
| [Ascon VRF](../d-symmetric/README.md#3-the-ascon-vrf) and pointers | 6,764 | 4,564 | 3.3 / 1.4 | 0.05 / none | none | Ascon |
| [Lattice VRF](../d-lattice/README.md) and pointers; a 323 kB key each month | 4,186 | 1,986 | 86 / 17 | 36 / none | none | module-LWE |
| Snapshot of mobile numbers | 3,372 | 2,302 | 0.07 / 0.02 | 0.4 / none | none | a black-box hash |

Of the server's time in our audited rotations, nine tenths is *measured*, on one *shard*, one of the pieces in which a long list is proved (section 2). Repeated runs were up to 43% slower, and in the runs beside the Rust code Ascon's sumcheck took 1.2 to 2 times as long ([rust/bench.out](rust/bench.out)). We count times that lie within a factor of two of each other as ties. The download figures assume that the auditor has kept the old tree. We leave out rebuilding the prefix tree, even though it dominated in ELEKTRA's tests.

[rust/](rust/README.md) implements the alternating Ascon VRF and its rotation, with keys of 128 and of 136 bits. Because it hashes decimal text one call at a time, it spends 100 ms proving the three labels of a lookup (section 1) and 92 ms verifying them. It proves a rotation in 12 µs per label and audits it in 1.4 µs (all *measured*, with 136-bit keys). Not all of the proving in this code is constant-time; its README explains why and gives the timings.

**The catches.**

- **The anchored directory has conditions of its own.** Two lookups under one root agree only if an honest auditor has checked it. It must rotate regularly, and a single malformed update halts the audit of a rotation. Its privacy at NIST category 1, the level of AES-128, needs the keyed mode of Ascon in section 3 to be a weak PRF under many keys simultaneously. Because it removes old versions from the tree, it should be compared with the row above it in the table, which leaves out the cost of checking what was removed.
- **Lookups are slow for the server.** With the two rotatable permutations, Ascon and AES, a lookup costs the server 14 to 37 times as much as with ECVRF on Curve25519. Relative to GLS254, the faster curve used for the classical rotations, the factor is 43 to 110. These times assume that AES expands the seeds in a proof's trees (*AES trees*), with AES as an ideal cipher. If a hash expands them (*hashed trees*), a lookup with the plain proof is slower by roughly 7 ms on the server and by as much on the client, and for the Ascon VRF the factor of 14 becomes 43.
- **Ascon is used in a mode of our own,** which shows the whole state. In that mode 128-bit keys can be searched in 2^138 gates with free memory, while the target is 2^143. With 136-bit keys this rises to about 2^141 or 2^142, level with the published biclique search on AES-128 (section 3). **For the audited designs, the tables and ref.py use the shorter keys. At category 1, a lookup is 8,583 B with the alternating Ascon VRF and 3,358 B in the anchored directory,** and a lookup of an absent name is 5,167 and 5,039 B respectively. A rotation still takes 40 B per label.
- **Category 1 rests on estimates of attacks,** and the proved bounds do not reach it. For the hashes used by ref.py and the Rust code, the theorems cover only the Ascon VRF, in the classical random-oracle model (ROM) and with hashed trees. The theorems for the AES permutation and the anchored directory assign separate hashes to each kind of proof. Those on quantum queries, and on the AES trees that the times need, cover a form of the proof that no program here runs, with *changed hashes*, which differ from those of the code. Privacy is proved as a game rather than through ELEKTRA's simulation. [The last section](#what-is-proved-and-what-is-doubtful) gives the figures.
- None of these rows recovers *update tokens*, which let another party move labels to a new key without being able to compute a name's label, or *small audits*, which take tens of kilobytes. Section 6 gives the price of each.
- Labels already published under ECVRF still depend on ECVRF for their privacy.

## 1. What must be rebuilt

The server places each version of each name in an append-only Merkle prefix tree, at a label that is the VRF value of the name and version. Auditors see the labels added in each *epoch*, the interval between two published roots, and check that nothing else changed. A SEEMless lookup shows that two labels are present and one is absent (2018/607). An OPTIKS or ELEKTRA lookup of a name with two versions does the same (2023/1515, 2024/107). Every row of the Summary's table prices such a lookup.

For its rotations ELEKTRA uses the rotatable VRF of Chen et al. (2022/1264). It raises every label to a secret power and passes the old and new labels to auditors in pairs. It needs no shuffle, since a thief has already seen the directory, and what returns is the privacy of later entries. OPTIKS instead begins a new tree every month, and each user checks that their key was copied.

We take 10^11 entries and 1,250 updates every second (*quoted*, 2026/1681), and assume 3·10^9 names. A monthly tree then reaches 6.2·10^9 entries. A proof in a tree with n leaves occupies 32·(log₂ n + 0.33) + 48 bytes, excluding the user's key and the root's signature. The classical rows batch their proofs. Lookups in those rows are timed on Curve25519 and rotations on GLS254, which runs three times as fast (2023/1688).

The published lookups of OPTIKS, SEEMless and WhatsApp, at 4.9, 8.4 and 18.3 kB (*quoted*, 2023/1515 and 2026/1681), are easier to match than this baseline. The alternating Ascon VRF would scale them by factors of 1.95, 1.55 and 1.25.

## 2. One tool: the list proof

Every audit below asserts that **one Boolean circuit, with a committed key, accepts every row of a public list**. We call the proof of such a statement a *list proof*. All wires follow from the rows and the key, and so nothing is committed row by row.

A sumcheck carries a random claim about the outputs back through the circuit, one layer of AND gates at a time. The auditor evaluates the last claim on the list. Each message is sent under a one-time pad. One VOLE-in-the-head proof commits to the keys and pads and shows that the sumcheck verifies. It is the *plain* proof of designs/d-symmetric, on FAEST's tree (section 1 of that folder's proofs.md). With 2^ν rows, a layer of G gates takes 2ν + 2⌈log₂ G⌉ + 3 messages, at 55 B each. Long lists are cut into shards. Theorem 1 needs exactly 2^ν rows in each, so a verifier must refuse any other length. The design has no rule for a short last shard, although repeating its last row would serve. proofs.md gives the protocol.

**A false list passes with probability about 3q/2^128** after q hashes (*proved*, Theorem 1). No proximity test is involved. The proof hides both keys as long as one is unknown (*proved*, from d-symmetric's Theorem 3).

**Used here, d-symmetric's smaller [*slim proof*](../d-symmetric/README.md#2-the-slim-proof) would leak the new key.** That proof shortens the commitments to the leaves of the seed trees, and makes the leaves of each tree sum to the first 128 witness bits. Knowing those bits unlocks the remainder of the witness. When the stolen key comes first, the thief reads the new key from one proof (*measured*). The plain proof avoids this: its seeds are independent, and only a guess at the whole witness unlocks its masks ([proofs.md, section 1](proofs.md#1-the-list-proof)).

The table prices the four circuits that our audits use. The Ascon and AES rotations check that an old label and a new one have the same input (section 3). The other two serve the anchored directory (section 4). The *anchor check* shows that each new anchor sits at the VRF label of the name that it encrypts, and the *carry check* shows at a rotation that each new anchor continues the right history. The last row is the classical rotation, for comparison.

| Circuit | AND gates | Rows | Proof, B† | Sumcheck, µs a row (*measured*) | In all: server / auditor, µs |
|-|-|-|-|-|-|
| Ascon rotation | 7,680 | 2^18 | 79,392 | 7.5 | 8.0 / 0.33 |
| AES rotation | 11,520 | 2^18 | 129,314 | 14.3 | 14.7 / 0.23 |
| Anchor check | 15,360 | 2^18 | 117,628 | 18.1 | 19.6 / 1.1 |
| Carry check | 35,200 | 2^16 | 120,092 | 38.0 | 40.8 / 1.9 |
| Diffie–Hellman rotation | | | | | 12.6 / 3.0 |

The prover is in C, with AVX-512 and PCLMUL. It takes the circuit as input, and no branch or address in it depends on a secret. The sumcheck's times are the lowest medians on a shared machine; the highest in [passes.out](passes.out) exceeded them by up to 43%. The first row's total sets aside 0.2 µs to compute each new label. The Rust computes one in 0.16 µs from an odd generation and 0.36 µs from an even one (section 3). A separate Python verifier, in ref.py, worked from the bytes of each proof. It accepted every one, and rejected all 28 altered copies, with a wrong bit, order, message, length or key.

The layered sumcheck is that of Goldwasser, Kalai and Rothblum, and Thaler adapted it to many copies of one circuit (2013/351). Committing to its messages and proving that it verifies follows Hyrax (2017/1132), after Ben-Or et al. The one-time pads come from 2024/2010. The Fiat–Shamir attack of 2025/118 needs a circuit that computes the challenge hash. Our circuits are fixed and contain no SHAKE.

## 3. Rotatable permutations

**The idea.** If a label is a keyed permutation of its input, then the new label is a function of the old label and the two keys, and a list proof therefore rotates it without the names. Hashing and re-encrypting is known, without verification, as updatable tokenization (2017/695).

### The alternating Ascon VRF

Let P be Ascon's 12-round permutation of five 64-bit lanes, and Λ its linear layer. For a key of two lanes, the 128-bit form of [d-symmetric's function](../d-symmetric/README.md#3-the-ascon-vrf)

    E_k(h) = P(h + (0, k1, k2, 0, 0)) + Λ(0, 0, 0, k1, k2)

is a permutation of 320 bits. Its inverse rounds are dearer, so generations alternate between E and its inverse, and every rotation can be read forwards. This needs no further assumption, because a random point on a permutation's graph looks the same whichever side was drawn first. Products are in F_2[X]/(X^320 + X^4 + X^3 + X + 1), and H is SHAKE.

- **Key.** Draw k and a 16-byte seed, whose first bit is the generation's parity. Publish pk = (seed, E_k(H(seed))), which is 56 B, and give auditors a proof of knowledge of k. Let (α, β) = H(pk), with α nonzero. **Every root hashes pk. Auditors must check its parity bit, and that it changes only at a rotation.**
- **Label.** Let u = H(directory, x), where x is an injective encoding of the name, its version and any flags. The label y is E_k(αu + β) in even generations, and E_k^-1(αu + β) in odd ones. As a plain VRF, the output is H(pk, x, y). ref.py and the Rust hash the word "directory" itself, where a deployment would put its own identifier.
- **Direct proof.** Send n labels with one VOLE-in-the-head proof that one key fits pk and all of them. It takes 3,448 + 480n bytes, and has fresh coins and its own salt.
- **Rotation.** Mark the odd and even generations by o and e. Let γ = α_e/α_o and δ = γβ_o + β_e. Publish the new labels in the order of the old, and prove y_e = E_ke(γ·E_ko(y_o) + δ) on every row. Auditors check that the old list is exactly the old tree's labels, and that the new tree holds the same leaves at the new labels and nothing else.

**For category 1,** give every key one more byte k3, including the keys r of section 4, and add (k1, 0, k3, 0, k2) on the input side ([analysis/a-cipher-modes.md](../../analysis/a-cipher-modes.md)). A proof grows by 11 B for each key, and the circuits gain no AND gates (*measured*, [analysis/s-sys-transparency.md](../../analysis/s-sys-transparency.md)). Key search then takes about 2^142 gates. In odd generations an attacker picks points on the output side and can test two keys at once, so it takes 2^141. That is under the nominal 2^143, and level with the published biclique search on AES-128 (2011/449). These counts are *estimated*.

### The AES permutation

A directory needs its labels to form a random *injection* rather than a random function. As a result, **a 128-bit block has no birthday bound here**, as long as the input fits without being hashed. We allow 96 bits, for example a 64-bit number with its version and flags.

Let β = H(seed), and let the label be AES_k(x + β), where x is padded with zeros. The public key is the seed with the labels of two reserved blocks, 48 B. Those blocks lie outside the 96-bit range, so no input equals them. As for Ascon, every root hashes the public key. Auditors also refuse the two reserved labels in the tree, which ref.py does not test. The direct proof commits to the key schedule and to 320 bits for each block, at degree 15, and takes 4,618 + 456n bytes. A rotation proves that both labels decrypt to the same x.

### Security

**Uniqueness** needs the public key to bind k, which is a collision problem on 320 or 256 bits, or 312 with the 136-bit keys. Labels collide only if inputs or their hashes do, so the server gains nothing by choosing its key after the names. **A rotation preserves presence and absence,** because it applies one bijection to all labels (*proved*, Lemma 1).

**Privacy returns** (*proved*, Theorem 2). Take an entry inserted after the last stolen generation, and not looked up from its own generation on. If AES is a pseudorandom permutation, or E is a weak PRF, its input cannot be told from any other that is never inserted and is not looked up from that generation on either. With R generations the reduction loses a factor of 8R on the cipher, and 2(R + 1) on the hiding of the proofs. With 12 generations, lookups of three labels, 2^40 proofs, at most 2^20 tries at each proof of work and the advantage that an ideal P allows, the bound for Ascon totals about q/2^118 + 2^-57. proofs.md, section 2, gives the terms and the reductions' costs. As in ELEKTRA, a stolen key exposes all earlier entries.

ELEKTRA's stronger definition needs a simulator that explains its labels after a theft. That is impossible here by programming the hash alone, if the public key binds the key even at a chosen point (*proved*, Lemma 2). It would need an ideal cipher, just as the classical proof needs a generic group.

### The trade-off for lookups

One key serves all the Ascon provers in the table below. The slim proof, the smaller variant of the plain proof, is analysed in d-symmetric. Without an extractor, it assumes that nobody can name a public key that has two secrets. The theorems here do not extend to it.

The table's ratios are to the lookup of the tuned rotatable ECVRF. Its first row is the price from [the calculator that the note's folders share](../../model/proofs.md), which commits to the proof's masks bit by bit in every seed tree, as FAEST v2 does. The plain proof has the cheaper [residue masks](../d-symmetric/README.md#residue-masks) of FAEST v3. The *fast* slim proof grows more and smaller seed trees, and the *slow* one fewer and larger trees. The programs and their outputs call the slim proof `lean`.

| Three labels | Whole lookup, B | Ratio | Prove / verify, ms |
|-|-|-|-|
| Ascon, FAEST v2's masks (the shared calculator) | 9,518 | 2.49 | 3.8 / 2.7 |
| Ascon, plain | 8,572† | 2.24 | 3.5 / 2.4 |
| Ascon, slim and fast | 8,760 | 2.29 | 1.2 / 0.4 |
| Ascon, slim | 7,972† | 2.08 | 3.6 / 2.1 |
| Ascon, slim and slow | 7,569 | 1.98 | 19 / 15 |
| AES, slim | 9,167† | 2.39 | 8 / 2 |

In the fast row, [the soundness proof for AES trees](../d-symmetric/proofs.md#10-the-aes-trees-are-sound-for-an-ideal-cipher) needs 18-byte commitments to the leaves, which add 13 B to the size shown.

**Lookups cost far more in total than rotation,** which voids cached proofs. A plain Ascon proof for each name adds up to 120 core-days; with ECVRF the figure is 8. When a SEEMless owner checks their history, the check needs 20 to 30 labels and 38 to 55 kB. Such a check for every name totals 310 to 425 core-days, against 37 to 53.

### Attacks tried

- **Planted labels.** An intruder adds labels that belong to no name, and the next key then encrypts them. If α is absent, the intruder picks D inputs that differ only in the keyed lanes, and each call to P tests D keys. On a 16-bit toy the attack used 95 queries, and 30,098 once α was in place (*measured*). If β is missing, one planted zero allows a call to test half of all generations. Theorem 2 covers such labels for AES everywhere but at the two reserved blocks. It covers them for Ascon under a wider assumption, which an ideal P satisfies for up to 2^56 of them, counted once in each generation (*proved*, proofs.md section 2).
- **A false parity bit.** Every name becomes absent under an audited root if auditors accept proofs for one form of the label while clients read the other from the seed. The attack succeeds against ref.py without the check on the bit (*measured*, [analysis/s-sys-transparency.md](../../analysis/s-sys-transparency.md)), and the check blocks it.

## 4. The anchored directory

**The idea.** Only a name's first entry, its anchor, needs a VRF. Each entry can record where the next one is placed. Every entry encrypts its name under its own key, and auditors check that an anchor's name matches its label. Thus **a lookup simply discloses those keys**. A rotation creates new anchors and proves that each one continues the right history.

### Algorithms

Use the Ascon VRF's even form in every generation, on the name alone. Auditors reject a key whose parity bit is odd.

**Entries.** For an entry at label y, let (h_0, …, h_4) = H(pk, y), and let r be the first 128 bits of E_k(h_0). The entry holds

    t = E_r(h_1),    c = u + E_r(h_2),    e = d + E_r(h_3),

with its kind and epoch. Its *pointer* p = E_r(h_4) is the label of the name's next entry. There are three kinds. A *registration* and a *carried anchor* sit at the name's VRF label, and an *update* at a pointer. Registrations and updates are *records*, and also hold a hiding commitment to the name and the user's key. A record's *digest* is its hash, including pk and y. The field d is the digest of the name's previous record, if there is one.

**Lookup.** Send the anchor's y and d, and r for each of the name's entries in this generation. The client rebuilds the entries and checks their kinds, epochs and paths. It checks that the last pointer is vacant, and opens the last record. If the name has no record in this generation, that record is the one that d names. An absent name takes a direct proof of its label.

**History.** The digests form a chain, so each older version takes 176 B and no path. Old trees can be deleted.

**The anchor check.** For all new anchors, auditors get a list proof that t = E_r(h_1) and y = E_k(αu + β), where u = c + E_r(h_2). It takes four calls to P. Auditors also check that each entry carries its true epoch, and that carried anchors appear only at a rotation.

**The carry check.** At a rotation, publish one carried anchor for each name, with the name's last old pointer as its *closing label*. A *link* is a triple of a label, a hashed name and a digest.

- Each old entry *gives* the link (p, u, its digest), or (p, u, d) if it is a carried anchor.
- Each old update *takes* the link (y, u, d). Each new anchor takes (its closing label, u, d).

The rotation is right if the links given are the links taken. That is checked without showing which matches which.

1. Hash all these entries, the closing labels and the two keys' proofs of knowledge to a challenge γ = (γ_0, …, γ_3), which is not the constant γ of section 3. Let G(ℓ, u, d) be the first 160 bits of P(γ_0·ℓ + γ_1·u + γ_2·d + γ_3).
2. Number the entries in a cycle, in the order of their labels. Let the mask m_i be 160 bits of E at H(γ, i), under the new key.
3. For entry i publish a *share*: the sum of G on its links, plus m_i + m_(i+1). A list proof of nine calls checks the share and t.
4. Auditors check that the shares sum to zero, and that old and new anchors are equally many. The closing labels must be distinct, and vacant in the old tree.

### Security and price

**Histories only grow, within and across generations** (*proved*, Theorem 3). This needs an honest auditor, collision-resistant hashes, that pk binds k and t binds r, and that G does not sum to zero on a set fixed before γ. A bound of about q/2^123 also needs that no public key has more than four secret keys. Without that we prove only about q/2^107. No user has to be online.

**Privacy returns at each rotation.** Theorem 4 *proves* this for names and a generation chosen in advance, against an attacker who plants no entries, steals no key of that generation or a later one, and from that generation on does not look those names up. Its reduction loses twice the number of hidden entries, which is 33.5 bits for a whole generation. Assuming the weak PRF under many keys at once removes that loss (*proved*), and an ideal P meets this at the level of one key. A deployment must show auditors the entries in the order of their labels, whereas ref.py keeps its batches in the order of the names. As in OPTIKS, a lookup shows the epochs of this generation's updates, and lets its client recognise the next one. The digest d also dates the last earlier update, for anyone with the audit data. Auditors also see which entries are registrations, unless dummies pad them.

A lookup for a name that has not been updated this month occupies 2,312 B. One update raises this to 3,356 B, and each further one adds 1,100 B. Rotations must be regular for that reason. Each rotation handles 6.2·10^9 old entries at 70 µs apiece. Auditors hold 1.2 TB, and fetch 10 MB every minute on top of today's 80 MB (*quoted*, 2026/1681).

**What is given up.** Clients who distrust the auditors have to request the direct proof, which brings a lookup to 7,244 B. The carry check cannot begin until the old generation has closed, and it runs for an hour on a hundred cores. It also fails on one malformed update, a case in which ELEKTRA would carry the entry along. Users are then left to check that rotation themselves. Dropping names, dummies included, is never possible.

Two changes are *proved* sound in section 3 of proofs.md. Neither has been run, nor is the privacy of either proved. The first limits a malformed update to its own name, provided γ also hashes which updates are left out. A public mark then stays in that name's history. The server can leave out well-formed updates in the same way, so clients must not fall back on the key before a mark. The second does away with the assumption on G.

**Attacks tried.** ref.py ran two audited rotations of 2^15 names, and its 256 lookups returned the right histories. It rejected seven false rotations, which had dropped an update, forged a share, closed a chain early, swapped histories, dropped or replaced a name, or misplaced an anchor (*measured*). If the links follow the hash, linear algebra breaks a sum of hashes, which is why γ must come last. Were the shares unmasked, the chains would show up as small sets summing to zero.

**Prior art.** The carry check is offline memory checking with a multiset hash (see 2025/1503), and an anchor's label plays the part of a nullifier.

## 5. If users check rotations

Put a fresh salt in each record, and take its hash as the pointer. Then auditors need no new proof, and any VRF labels the first record. A record holds a hiding commitment to the user's key, so that following a pointer discloses no old key. Every root must hash the VRF's public key. A user repeats one lookup for each month, at its last epoch, including months spent offline. Soundness within a generation and privacy are *proved*, the second for an ideal VRF. As in section 4, a lookup lets its client recognise the name's next update.

**With a VRF.** A lookup with the Ascon VRF of d-symmetric, with its slim proof and 136-bit secret, needs 6,764 B, with a 56 B public key. With [the lattice VRF](../d-lattice/README.md) it needs 4,186 B, with a public key of 323 kB. Clients fetch the key for each month, so the lattice VRF saves bytes only after about 125 lookups a month.

**Hashes alone.** In 2020 WhatsApp accepted about 118 billion mobile numbers (*quoted*, 2020/1119). The snapshot's Merkle tree holds a first record for each of these numbers, whether present or not. A path through it stands in for both the VRF proof and one tree proof. The server stores 34 GB. The root must cover the table from number prefixes to positions, which clients hold. Otherwise the server could keep two records for one number. Any other number still needs a VRF, because all numbering plans would take 163 core-days every month.

## 6. What is recovered

The table lists what the classical system gives and the property behind it. The last three columns stand for the designs of sections 3, 4 and 5.

| The classical system gives | Because | Permutations | Anchored | Users check |
|-|-|-|-|-|
| Hidden names and update patterns | values are pseudorandom | yes | yes | yes |
| Presence for little beyond the paths | proofs are short | 3.7 to 5.8 kB more | yes | 0 to 3.4 kB more |
| Absence of any name in 1.3 kB | inputs are arbitrary | 5.2 kB, or 6.3 with AES | 5.0 kB | 2.0 to 4.6 kB |
| Agreement under one root, unaudited | values are unique | yes | on request | yes |
| Privacy after a theft | keys can be replaced | yes | yes | yes |
| Rotation audited without names or users | keys commute | yes | yes | no |
| One short proof for a rotation | inputs add | under 0.5 B a label | 22 B an entry | none is made |
| A token that relabels but cannot evaluate | keys commute | no | no | no |
| Audits of 30 kB (Aegon, 2026/1681; also IronDict, 2025/1580) | commitments add | no | no | no |

Commuting keys were therefore only a shortcut. The server holds both keys, and over a long list the general tool is just as cheap.

**If updates may be linked, small audits come back.** Forget-me-not trees audit an epoch of 10,000 updates in 30 to 60 kB, using only hashes (*quoted*, 2026/1276, section 7). Auditors can link the updates of one name, and lookups reach hundreds of kilobytes. For hiding names the paper relies on one VRF label per name, so any VRF here would do.

**If keys may grow, tokens are possible again.** In a *cascade*, the new label is the output of a fresh VRF on the old label. The token is the key of that VRF, and a rotation is an ordinary batch proof. Any VRF that assigns a value to every input, and draws no coins to compute it, will do, and in the ROM a simulator like ELEKTRA's exists for the labels (*proved*, proofs.md section 5, with one proof per row). A token reveals none of the names inserted before it. Every root must hash the keys of all generations. A lookup, however, proves every generation. With the alternating Ascon VRF and the plain proof, each generation adds 2,144 B to a lookup of three labels, if one proof covers all generations. The theorems take a separate proof for each label.

## 7. Limits

**Labels must move** (*proved*). Suppose that a new 256-bit key leaves at most a 2^-40 share of all inputs at their old labels, where a thief would recognise them. Then at most 50 of 10^11 random entries stay in place, except with probability 2^-128. The ways out are a key as large as the directory, or lookups in every old generation.

**Absence costs about a signature.** Immediate zero-knowledge denial of arbitrary names implies public-key identification (2014/905, Theorem 1). So symmetric designs should expect kilobytes there, unless names are enumerable or the answer waits an epoch.

## 8. Open problems

1. Prove extraction from the list proof against quantum queries; establish the quantum bounds for ref.py's own hashes and with no loss for the number of generations; and prove Theorem 4 for adaptively chosen names.
2. Regain small audits that do not link updates. A succinct proof of the auditors' hashing would cover about 39 SHA-256 compressions an update, but it would also have to contain the list proofs.
3. Give the anchored directory a way to drop names.

## What is proved, and what is doubtful

Every result marked *proved* is [proved in Lean](../../lean/Vrf/Transparency/THEOREMS.md). The directory results hold for any cipher and any proof system, subject to the stated assumptions. Theorems 1 to 4 are also proved for Ascon or AES, with circuits, constraints and parameters that follow ref.py and with separate hashes for each kind and length of proof and for each round. For the Ascon VRF, Theorems 1 and 2 are also proved for proofs that make the hash calls of ref.py and the Rust, with the Rust's verifier and, in Theorem 2, separate oracles for the hashes of keys and inputs. proofs.md links each statement and points out where it differs from the text. No theorem here treats bias in the output of the plain VRF.

A bound is n bits *short* if it reaches 1/2 with 2^n times less work than key search on AES-128 does. Against classical queries, with 12 generations and an ideal permutation, the bound on privacy is 10 bits short for the Ascon VRF (Theorem 2) and 9 for the anchored directory (Theorem 4). The soundness of the anchored directory (Theorem 3) is 5 bits short if no public key has more than four secret keys, and 21 bits short otherwise.

For changed hashes, which no program here runs, the soundness of the audits and Theorems 2 to 4 are also proved [against quantum queries](../../lean/Vrf/Transparency/Cipher/Statement/Forms.lean), for the same circuits and trees, with hashed trees and with AES trees ([proofs.md, section 8](proofs.md#8-quantum-queries-and-aes-trees)). With AES trees, a proof becomes 12 B larger and about 1.6 ms slower (*estimated*). These proofs need stronger assumptions, namely that no one can name a point and a value that two keys give (for AES, a public key that two keys open), and that Ascon's mode is pseudorandom on hashed inputs, for Theorem 4 also under many keys at once. With 12 generations, lookups of three labels and ideal primitives, the quantum bounds on privacy are 13 to 17 bits short, and those on soundness 4 to 5 bits if each challenge hashes the entire transcript. For Ascon each label counts towards the attacker's depth, its number of rounds of quantum queries, so after 2^40 labels the Ascon VRF's bound on privacy covers only about 2^67 quantum queries, however shallow. With AES trees, the privacy bound after 2^40 proofs is no better than about 2^-27. On either kind of tree, the reductions for privacy run some 2^23 times slower than the attacker's hashing.

[analysis/s-sys-transparency.md](../../analysis/s-sys-transparency.md) describes two attacks: through an unaudited parity bit the server can equivocate, and the slim proof would leak a rotation's new key. The design excludes both, and this costs nothing. Besides the attacks, that page recomputes the leading sizes and runs both Ascon designs with 136-bit keys.

Ascon's mode is little studied; our short analysis of it ([analysis/a-cipher-modes.md](../../analysis/a-cipher-modes.md)) found the faster key search and nothing worse. The full-scale times are one shard's time multiplied up, and they include neither storage nor rebuilding the tree. Neither the cascade nor the two changes to the carry check have been run.
