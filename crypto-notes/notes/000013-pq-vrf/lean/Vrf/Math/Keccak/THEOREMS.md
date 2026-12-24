# Theorems of this folder

Design or topic: Keccak's rounds as polynomials.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`standard`](Standard.lean#L58) | [`Standard`](Statement.lean#L34) | On bits each round is the round of FIPS 202, and the last n rounds are KECCAK-p[1600, n]. | 155 |
| [`no_iota`](Witness/Broken.lean#L5) |  | Control: a round without its constant is not the round of FIPS 202. | 123 |
