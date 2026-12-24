# Theorems of this folder

Design or topic: SHA-256 in the crate table-vrf.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`compresses`](Main.lean#L6) | [`Compresses`](Statement.lean#L18) | The portable compression function is that of FIPS 180-4, and on lanes it is the same function in each of the sixteen lanes. | 422 |
| [`digests`](Main.lean#L7) | [`Digests`](Statement.lean#L23) | The hasher returns SHA-256 of any byte string. Past the standard's 2^61 bytes the length is taken modulo 2^64 bits. | 635 |
| [`joins`](Main.lean#L9) | [`Joins`](Statement.lean#L51) | SHA-256 has 32 bytes, and each function of hash.rs returns SHA-256 of the bytes of its point in the model, with no premise. | 1327 |
| [`separates`](Main.lean#L10) | [`Separates`](Statement.lean#L53) | Distinct points of one scheme reach SHA-256 as distinct strings. | 41 |
| [`nist`](Witness.lean#L14) |  | The specification gives NIST's digests of the empty string and of the messages of 3, 56 and 112 bytes. | 137 |
| [`edges`](Witness.lean#L25) |  | The specification gives the digests of Python's hashlib at 55, 56, 63 and 64 bytes. | 138 |
| [`roots`](Witness.lean#L37) |  | K and H0 are the first 32 fractional bits of the cube roots of the first 64 primes and of the square roots of the first eight. | 18 |
| [`crate_calls`](Witness.lean#L45) |  | Pin: the outside calls in the claim joins are the translated functions of hash.rs. | 1105 |
| [`label_matters`](Witness.lean#L68) | [`Computes`](../TableVrf/Statement/Calls.lean#L31) | Control: the crate's calls with the salt's label in step do not compute SHA-256 at the model's points. | 1331 |
| [`lanes_matter`](Witness.lean#L84) | [`Computes`](../TableVrf/Statement/Calls.lean#L31) | Control: the crate's calls with the first chain's end in every lane do not compute SHA-256 at the model's points. | 1329 |
