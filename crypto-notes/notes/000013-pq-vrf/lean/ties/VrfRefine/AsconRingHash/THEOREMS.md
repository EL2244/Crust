# Theorems of this folder

Design or topic: The hashes of the crate ascon-ring-vrf.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`hashes_join`](Main.lean#L4) | [`Joins`](Statement.lean#L123) | In each suite the translated module oracle computes the tables that SHAKE128, and AES in the suite Aes, give on named strings, and a loaded ring holds the hash of its keys. | 4324 |
| [`tables_unfold`](Main.lean#L5) | [`Unfolds`](Statement.lean#L117) | In these tables the first digest covers the hash of the ring, the second covers the digests of eight lanes, and every other point that the code calls is read from its own strings. | 855 |
| [`hashes_separate`](Main.lean#L6) | [`Separates`](Statement.lean#L132) | Distinct uses and inputs reach SHAKE128 as distinct strings, and in the suite Shake each answer is, one to one, a list of output bits that no other answer reads. | 861 |
| [`calls_cut`](Main.lean#L7) | [`Cuts`](Statement.lean#L156) | Each hash call of the model's scheme on the code's calls has a string of its own, and the tables of the suite Shake are cut from the first 76,992 output bits on these strings. | 913 |
| [`domain_matters`](Witness.lean#L13) | [`Computes`](../AsconRing/Statement.lean#L37) | Control: calls that hash the key's point under the domain of inputs do not compute the tables. | 4321 |
