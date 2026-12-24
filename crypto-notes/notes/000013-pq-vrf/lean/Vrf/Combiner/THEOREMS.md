# Theorems of this folder

Design or topic: Hedging with ECVRF (d-hybrid).

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`unique`](Main.lean#L5) | [`HybridUnique`](Statement.lean#L210) | Under any key a fork of the hybrid is a fork of the other VRF or has chance at most W/C, for C challenges and work W on the challenge hash; a pair of VRFs forks or errs only if a half does, and ECVRF accepts a false point with chance at most W/C. | 274 |
| [`unbiased`](Main.lean#L6) | [`HybridUnbiased`](Statement.lean#L217) | On inputs that come after the keys and have chance at most ε, an owner of the hybrid gains over withholding at most a wrong value of the other VRF, W/C, a collision of id and √(W ε); for any pair a wrong value of the second half replaces W/C. | 303 |
| [`pseudorandom`](Main.lean#L7) | [`EitherUnpredictable`](Statement.lean#L151) | Beside equal ids, the advantage against a pair is at most the chance of naming an unopened value of either VRF; for q classical calls of the last hash and values of chance ε, that is at most δ + q ε, or q advantages against pseudorandomness and q ε. | 487 |
| [`correct`](Main.lean#L9) | [`EcvrfCorrect`](Statement.lean#L206) | Honest ECVRF proofs verify if no input hashes to the identity, ECVRF meets the premises on a half, and an honest run of a pair fails only if the run of a half does. | 127 |
| [`premises`](Witness/Basic.lean#L15) |  | There is a group with 128-bit challenges, on which two copies of ECVRF on separate inputs meet the premises on schemes, names and oracles together. | 113 |
| [`classical`](Witness/Basic.lean#L29) |  | After q classical calls of the challenge hash a false point passes with chance at most (q + 1)/2^128. | 133 |
| [`guessed`](Witness/Basic.lean#L35) |  | If all challenges are 0, each point other than the identity passes. | 64 |
| [`unhedged`](Witness/Basic.lean#L42) |  | With one lax half the pair forks surely, though the other half never does. | 39 |
| [`cuts`](Witness/Basic.lean#L46) |  | The cut run returns guess number i and passes other calls on. | 43 |
