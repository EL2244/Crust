# Key transparency: attacks and checks

[Our key-transparency designs](../designs/d-sys-transparency/README.md) use VRF values, called *labels*, to hide the names in a public directory of keys, and they prove to auditors that a change of VRF key preserves every entry. The directory is a Merkle prefix tree that grows in *epochs*, and auditors check each new root. A *lookup* shows a client, by paths to the root, that a name's labels are present in the tree or *vacant*, holding no entry. Below, *the design* is the folder designs/d-sys-transparency, the README and ref.py (its reference program) are those of that folder, and the numbered theorems and lemmas are in its [proofs.md](../designs/d-sys-transparency/proofs.md).

A change of key is called a *rotation*, and each rotation starts a new *generation*. In two of the designs, which we call *the permutations*, the label is a keyed permutation of the name, and a lookup carries a zero-knowledge *direct proof* of its labels. One uses AES, and the *alternating Ascon VRF* runs its cipher forwards and backwards in alternate generations. The direct proof is a VOLE-in-the-head proof on FAEST's tree of seeds, in the form that we call [*plain*](../designs/d-symmetric/proofs.md#1-the-proof-system-with-residue-masks). The [*slim proof*](../designs/d-symmetric/README.md#2-the-slim-proof) is a smaller variant of it from [d-symmetric](../designs/d-symmetric/README.md). Auditors check a rotation by a [*list proof*](../designs/d-sys-transparency/README.md#2-one-tool-the-list-proof): a sumcheck, wrapped in a zero-knowledge proof, that one Boolean circuit with committed keys accepts every row of a public list. For a rotation the rows are the pairs of old and new labels, and the circuit is the *rotation circuit*.

The *anchored directory* uses the Ascon VRF only for the first entry of a name, its *anchor*. Each entry has a key of its own, which hides the name and fixes a *pointer*, the label of the name's next entry, so a name's entries form a chain. An entry also hides the *digest*, or hash, of the name's previous *record*, which is a registration or an update, and these digests link the records into the name's *history*. The lookup of a present name discloses the keys of its entries in place of a zero-knowledge proof ([section 4 of the README](../designs/d-sys-transparency/README.md#4-the-anchored-directory)). Auditors verify the labels of the anchors by an *anchor check*, and at a rotation a *carry check* shows them that each new anchor continues the right history. Both checks use list proofs.

**We did not break the designs as specified.** A malicious server could equivocate if auditors left one bit of the key unchecked, and checking that bit costs nothing. Our classical baseline is a directory like ELEKTRA (2024/107), whose labels come from the rotatable VRF of Chen et al. (2022/1264), and the table calls it *rotatable ECVRF*. None of the designs matches it in both of its prices, the cost of a rotation and the cost of looking up a present name. The alternating and anchored rows below use 128-bit keys, which in our mode of Ascon are five bits short of NIST category 1, the level of AES-128, and finding 7 gives the cost of the longer key. The scripts and their outputs are in analysis/s-sys-transparency/. [The page on soundness](../SOUNDNESS.md#words) explains the marks *measured*, *computed*, *estimated*, *proved* and *sketched*, and a *quoted* figure is taken from a paper.

The table prices a lookup of a name with two versions, Merkle paths included, at [WhatsApp's scale](../designs/d-sys-transparency/README.md#1-what-must-be-rebuilt). Its last column gives the server's work for one rotation and the terabytes that an auditor downloads for it. In the last two rows auditors do not check rotations. There the [Ascon VRF](../designs/d-symmetric/README.md#3-the-ascon-vrf) or the [lattice VRF](../designs/d-lattice/README.md) labels the first record of a name, hashed pointers lead to the later ones, and each user checks by a monthly lookup that their own key was kept ([section 5 of the README](../designs/d-sys-transparency/README.md#5-if-users-check-rotations)).

| Design | Lookup, B | Recomputed, B | Rotation: server core-days / TB |
|-|-|-|-|
| Rotatable ECVRF (baseline) | 3,828 | 3,785 | 14.5 / 3.2 |
| Alternating Ascon VRF | 8,572 | 8,529 | 9.2 / 4.0 |
| The same, slim proof | 7,972 | 7,929 | the same |
| AES permutation | 9,670 | 9,627 | 17 / 1.6 |
| Anchored directory | 3,356 | 3,331 | 5.0 / 0.8 |
| Ascon VRF and pointers | 6,764 | 6,741 | users check |
| Lattice VRF and pointers, with a 323 kB key | 4,186 | 4,163 | users check |

The third column is *computed* by recompute.py from sampled tree paths with every field counted. It shows that the README's formula for a path, which allows 48 B for each leaf, is slightly generous.

## Findings

### 1. An unaudited parity bit lets the server equivocate

The public key of the Ascon VRF begins with a random seed, whose first bit is the generation's *parity*. It says which form of label is in use: the *even form* runs the cipher forwards and the *odd form* backwards. The anchored directory uses the even form in every generation. The server picks this bit, and clients read the form from it. Consider the case in which the rotation circuit and the anchor check assume a value of the bit but auditors do not check it.

In that case the server publishes a seed that says odd, but places the entries at labels of the even form and proves that form. **With 2^15 names and full parameters, the rotations of both Ascon designs were accepted, and every label that clients would accept was vacant.** This was *measured* by attacks.py, run with the check taken out of ref.py, and the output is in parity_unchecked.out.

- In the anchored directory, a name is then both present and absent under a single audited root. That contradicts Lemma 3, by which all lookups of a name start at the same label.
- Under the alternating VRF, every history vanishes and the server is free to write new ones.

A proof of absence also requires a root that fixes the public key. Otherwise the server could give a *denial under another key*: a proof that a present name is absent, made at the label that a different key gives it.

**The rule, 0 B.** Each root hashes the key, and auditors check its parity and that it changes only at a rotation. ref.py rejects both attacks (parity_checked.out), and passes its test of the directory, which includes a denial under another key (the design's ref.out). AES has no such bit.

### 2. No design here has both classical prices

A rotation matches its classical cost only for the permutations, and the lookup of a present name matches its classical cost only in the anchored directory.

- The 5.0 core-days and 0.8 TB of the anchored directory are for a tree one sixteenth the size of the classical one, because that design removes old versions from the tree. On a tree of equal size, the rotatable ECVRF needs **0.9 core-days and 0.2 TB** (*estimated*), but it does not audit the dropping of old versions. The README's table includes that row.
- A proof that a name is absent takes four times the classical bytes, but the server spends about 30 times as long on it, 2.8 ms against 0.1 (*estimated*, the design's calc.out).
- The classical rotations are timed on the curve GLS254 (2023/1688), whereas the lookups are timed on Curve25519. On the faster curve, lookups with the permutations cost the server **43 to 110 times** as much as those with ECVRF, compared with 14 to 37 times on Curve25519 (*estimated*).
- An anchored lookup of a present name carries no VRF proof, but it sends 112 B of evidence for its labels: the anchor's label, the digest that it holds, and the keys of the name's two entries. These are counted in the whole lookup.

### 3. A hazard for implementers: the slim proof would give a thief the new key

The list proof of a rotation takes its zero-knowledge wrapper from d-symmetric, and an implementer could choose the smaller slim proof. A VOLE-in-the-head prover commits to its secret bits, the *witness*, by growing trees of seeds. In the slim proof, the first 128 bits of the witness unlock the seed trees and, through them, the rest of the witness. The witness of a rotation holds the old and the new key, and can begin with the old one, which a thief may have stolen. We placed two keys in one slim proof and, using the old key, read the new key from it (*measured*, attacks.py and lean.out; the programs call the slim proof lean). Drawing fresh coins is no remedy.

The design itself uses the plain proof, which is safe. The hazard concerns any design that places two secrets in one slim proof.

### 4. The anchored directory's privacy at category 1 needs the weak PRF under many keys at once

The Ascon designs assume that our keyed mode of Ascon's permutation is a weak PRF, one that looks random on random inputs. The key of an entry is used at only four inputs, its *hashed points*, which are hashes of the public key and the entry's label. The anchored directory has [a privacy game of its own](../designs/d-sys-transparency/proofs.md#3-the-anchored-directory), about the entries of *hidden* names, which the attacker stops looking up from a generation of its choice.

Its privacy theorem, Theorem 4, loses a factor of twice the number of hidden entries. For a whole generation and an ideal permutation, the bound is about q/2^94 after q queries. The factor goes if the weak PRF holds under many keys at once (*proved*). An ideal permutation meets that at the level of one key, since each entry has its own hashed points, and we found no attack on many entries at once. With 12 generations and an ideal permutation the bound is then about q/2^119.

The theorem applies to names and a generation chosen in advance. It does not cover entries that an intruder with a stolen key *plants*, or inserts at will, before the rotation. Through the digest in the anchor, a lookup also reveals to anyone with the audit data when the name was last updated in an earlier generation. No name can ever be dropped.

### 5. Small audits from hashes are published

Audits in Aegon, a classical system for key transparency, take 30 kB (*quoted*, 2026/1681). Kaptchuk's forget-me-not trees, which are built only from hashes, reach 30 to 60 kB for an epoch of 10,000 updates (*quoted*, 2026/1276, section 7). Their auditors can link the updates of a name, and lookups run to hundreds of kilobytes. Small post-quantum audits that link nothing remain open.

The paper on forget-me-not trees leaves open which VRF to use.

### 6. Two conditions on binding

- [s-symmetric](s-symmetric.md) analyses the slim proof and its hiding theorem. The row of the first table that uses it for three labels assumes that no one can name a public key with two secrets, and the design's theorems do not extend to it.
- ELEKTRA's definition of privacy needs a simulator that explains its labels after a theft of the key. Lemma 2 says that, for the two permutations, no simulator meets it by programming the hash alone. Such a simulator can program the seed's hash, so the lemma needs the key to bind at a chosen point. Ideal primitives do.

### 7. Ascon keys of 136 bits

In our mode of Ascon, [searching for a 128-bit key](a-cipher-modes.md) costs 2^138 gates if memory is free, while the target for category 1 is 2^143. At category 1 the key therefore grows to 136 bits, and on the input side it enters three of the five 64-bit lanes of Ascon's state, as (k1, 0, k3, 0, k2), where k1 and k2 are the lanes of the shorter key and k3 is the new byte. long_keys.py runs both Ascon designs with the longer key by patching ref.py in memory. The README's prices for these two designs and ref.py use 128-bit keys, and its Rust implements the alternating VRF with keys of both sizes.

| Bytes | With 128-bit keys | At category 1, with 136-bit keys |
|-|-|-|
| Ascon lookup; absent name | 8,572; 5,156 | **8,583; 5,167** |
| Anchored lookup; absent name | 3,356; 5,028 | **3,358; 5,039** |
| Rotation, for each label | 40 | 40 |

The proofs are *measured*, and everything else is *computed*. The rotation circuit still has 7,680 AND gates. In the alternating VRF the cipher runs backwards under every second key, and an attacker can then test two keys at a time. This leaves about 2^141 gates (*estimated*), which is under the nominal 2^143 and level with the published biclique search on AES-128 (2011/449). The slim proof has not been run with the longer key here.

### 8. Multiplying by α does not scatter zero

Consider a variant of the alternating VRF that applies the cipher to αu, where u is the hashed name and α is a hash of the public key. While it holds a stolen key, an intruder plants one label that belongs to no name, that of u = 0. From then on, every generation of one parity publishes its key's value at the same input. A single call to Ascon's permutation tests all of those keys, and a recovered key exposes every earlier entry. With monthly rotation over ten years, the loss is six bits. On a 14-bit toy instance with 60 keys, the search needed 244 queries on average, compared with 8,189 under the rule below (*measured*, theft.py). Planted labels lie outside the game of Theorem 2, the privacy theorem of the permutations, and they are the attack that α is meant to stop. proofs.md extends the theorem to them, for Ascon under a wider assumption, and for AES everywhere but at the two reserved blocks whose labels are in its public key.

**The rule, 0 B.** The design uses αu + β, with β another hash of the public key. The map between a rotation's two calls to the cipher stays affine and bijective.

### 9. The snapshot needs its index, and pointers need commitments

Both rules are for the designs in which users check rotations. There a *snapshot*, a Merkle tree with a first record for each of 118 billion mobile numbers, can take the place of the VRF.

**The index.** Soundness needs two clients to open the same position for a number. Packing the numbers into 2^37 leaves takes a table of over 158,000 prefixes (*quoted*, 2020/1119), which changes over time. If the server supplies positions, or clients hold different tables, it can keep two records for one number, and no auditor sees the snapshot. So the root hashes the table and clients hold it, for 0 B a lookup.

**The commitments.** Suppose that a record were a salted hash of the name and the user's key. The client must open it to trust the next pointer, so a lookup would carry every key of the period. So the record holds a hiding commitment to the key, which the prices include.

## Two changes to the carry check

The carry check matches the *links* from each entry to the next, each a triple of a label, a hashed name and a digest. It sums an Ascon hash of them, keyed by a challenge γ and published as one masked *share* per entry, and auditors check that the shares sum to zero. The check assumes that the hashes of unmatched links do not sum to zero. In addition, each new anchor specifies a *closing label*: the vacant label at which the name's old chain ends. As designed, the check fails on a single malformed update. Both changes below are [proved](../designs/d-sys-transparency/proofs.md#two-changes-to-the-carry-check-proved) sound. Neither has been run, and Theorem 4 is not proved again for the changed check.

**A malformed update need not stop the audit.** Leave it out of the carry check, and publicly mark any new anchor whose closing label is occupied. Only that name is affected. This matters because rotations follow break-ins. The change is sound only if γ hashes the choice of updates left out. Otherwise a subset of planted updates cancels any false sum. The server can leave out well-formed updates in the same way, so clients must not fall back on the key before a mark.

**The assumption on sums of Ascon's values can go.** Sum inverses in F_2^176 instead, as in 2022/1530. Characteristic 2 tests only the parity of each link, which is all that Lemma 4, the carry check's soundness, uses. A share grows by 2 B.

## Tests and second computations

- **Theorem 1,** the soundness of the list proof, which is behind every audit. Its largest error, *computed* by recompute.py, is 2^-126.8 for each hash query, within the theorem's 3/2^128.
- **The carry check** is modelled in z3 (carry_model.py), and the model takes the assumption on sums as given. When the server chooses every pointer, name and digest, no cheat exists in any of four sizes of up to six old entries. Removing the name, the digest or the test of vacancy makes cheats appear.
- **The AES constraints** of the direct proof have degree 15 and fix the label, also when an S-box input is zero. They held on the labels that OpenSSL produced for 60 keys, and they failed under each of the 1,216 flips of a single bit in one witness and one label. Both results are *measured* by attacks.py (aes.out).
- **Sizes.** recompute.py agrees exactly on the sizes of four list proofs and six direct proofs.
- **Times.** On a heavily loaded machine, the sumchecks for the Ascon rotation, the AES rotation, the anchor check and the carry check took 10.2, 17.3, 22.0 and 51.9 µs per row. These are medians of five runs, *measured* by the timing mode of ref.py (times.out). They lie 21 to 37% above the figures in the README, and the fastest runs came within 10% of those figures. Ascon's rotation would need 12 core-days, which still ties with the classical 14.5.

## Limits

These results include no cryptanalysis of Ascon. The results on seed trees grown by AES and on quantum queries to the random oracle ([proofs.md, section 8](../designs/d-sys-transparency/proofs.md#8-quantum-queries-and-aes-trees)) are for *changed hashes*, a variant that hashes differently from the code and that no program runs. Proving as a whole is not constant-time. In [the design's Rust](../designs/d-sys-transparency/rust/README.md#constant-time), tests of key generation, labelling, the witness and the sumcheck find no branch or address that depends on the keys. The times of the direct proofs in the README's tables are estimates. Storage and rebuilding the tree are not priced, and they may well dominate every rotation here.
