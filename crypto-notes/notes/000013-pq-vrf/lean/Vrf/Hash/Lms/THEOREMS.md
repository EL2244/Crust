# Theorems of this folder

Design or topic: The indexed VRF inside a signature of LMS.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`main`](Main.lean#L6) | [`Correct`](Statement.lean#L60) | For single-tree LMS with 256-bit hashes and the output H(pk, slot, K, m), with chains that start from a seed as in RFC 8554 or from independent draws: every honest signature gives the output; the hashed strings are prefix-free, apart from digests of signed messages; two accepted signatures of one leaf with different values of K name a collision, which a named reduction finds; the bounds on bias of Theorem 1 hold with 3/2^256; and for n owners the real game lies within hδ + 2√(qdδ) of the ideal game, for δ = 2^-256, beside equal identifiers, where a signature opens its slot on all messages. | 858 |
| [`standard`](Main.lean#L7) | [`Signs`](Statement/Standard.lean#L33) | On SHA-256, for each row of Table 1 and of Table 2 of RFC 8554, with chains from a seed or from independent draws, and signed messages shorter than 2^61 − 54 bytes: the key, each value of K and each signature are those of LMS in note 000014; under any key both verifiers accept the same proofs and find the same K; all that the standard accepts encodes a key, a slot and a proof; and the stock shape is that of LMOTS_SHA256_N32_W8. | 550 |
| [`witnesses`](Witness/Main.lean#L4) | [`Claim`](Witness/Claims.lean#L96) | An entry is open just after a theft or a signature in its slot, one string of each kind has the tags of RFC 8554, five digits on two digests have the values that stock.py gives, byte strings are an instance, honest signatures are accepted and the bounds are small at 2^20 slots; a signature or a theft gives outputs away, outputs without K are predicted, and a verifier that skips the path forks, as does a two-level key under a named owner. | 770 |
| [`wired`](Witness/Wired.lean#L40) | [`Wired`](Witness/Wired.lean#L9) | The scheme in the games is the code, the attacker picks message and randomiser, a corruption returns the secret, the collision named lies on the verifier's paths, no string extends an output's, and the claims hold at 2^20 slots with 8,694 calls a verification. | 864 |
| [`checksum`](Witness/Pins2.lean#L18) | [`Checksum`](Witness/Pins2.lean#L6) | Pins: the digits of the stock shape are the bytes of the digest and a checksum of all of them. | 180 |
| [`conforms`](Witness/Standard.lean#L53) | [`Laid`](Witness/Standard.lean#L6) | Pins and controls: the hash of one point and the layout of a key and a signature; the standard accepts each signature of the scheme, and refuses it with one more byte or a node less; and it refuses some proof of the right length. | 409 |
| [`twice`](Witness/Met.lean#L13) |  | Under a hash with collisions each value is the K of an accepted signature, at each shape and leaf. | 55 |
