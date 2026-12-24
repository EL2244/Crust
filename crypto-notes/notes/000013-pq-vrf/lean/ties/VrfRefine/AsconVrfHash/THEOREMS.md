# Theorems of this folder

Design or topic: The oracles of the crate ascon-vrf: SHAKE and AES.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`digests_refine`](Main.lean#L4) | [`Digests`](Statement.lean#L27) | On all inputs, the eleven hashes are SHAKE256 under their first bytes, and the digest of the commitments weaves eight streams of SHAKE128 over the whole stripes of 64 bytes. | 1476 |
| [`hashes_separate`](Main.lean#L5) | [`Separates`](Statement.lean#L44) | Distinct pairs of a use and a string reach SHAKE256 as distinct strings. | 13 |
| [`ciphers_refine`](Main.lean#L6) | [`Ciphers`](Statement.lean#L48) | Under the keys that the module expands, its calls are AES-128, AES-256 and counter mode. | 1365 |
| [`oracles_join`](Main.lean#L7) | [`Joins`](Statement.lean#L91) | At each parameter set, the module meets the laws of the outside calls at the tables of FIPS 202 and FIPS 197. | 2958 |
| [`known_answers`](Witness.lean#L14) |  | The module gives a known answer of SHAKE256 and the examples of FIPS 197. | 1484 |
| [`tag_matters`](Witness.lean#L33) |  | A module that hashes one use under the first byte of another does not compute the tables. | 2956 |
| [`fips_alike`](Witness.lean#L44) | [`Alike`](../AsconVrf/Statement/Sets.lean#L10) | The tables of the three parameter sets agree on keys, inputs, outputs and AES-256. | 393 |
| [`crate_reads`](Witness.lean#L46) |  | The module that joins the two translations is the translated one, call by call. | 2500 |
