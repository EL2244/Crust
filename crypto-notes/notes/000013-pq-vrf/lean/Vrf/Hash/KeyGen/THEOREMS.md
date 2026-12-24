# Theorems of this folder

Design or topic: Key generation bounds the number of outputs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`general`](Main.lean#L9) | [`General`](Statement.lean#L98) | For every scheme on a random oracle whose honest proofs always verify, whose conflicting verifications hold a collision and whose key generation leaves at most 2^σ candidates, the named attacker predicts the output of an unopened input among Q with chance at least 1 - σ ln 2/Q - (K + QE)/M - 3W²β, where W counts all queries and β bounds the chance of a digest. | 251 |
| [`claim`](Main.lean#L59) | [`Claim`](Statement.lean#L107) | With Q = 2σ and M = 10(K + QE) that chance is at least 0.55 - 3W²β. | 253 |
| [`cost`](Main.lean#L45) | [`Cost`](Statement.lean#L102) | The attacker makes at most Q(ME + v) queries and Q - 1 requests. | 158 |
| [`Main.figures`](Main.lean#L61) | [`Figures`](Statement.lean#L114) | With 256-bit digests, σ = 2^30 and at most 2^22 queries in each algorithm, fewer than 2^31 proofs and 2^110 queries predict with chance 0.55. | 252 |
| [`bits`](Main.lean#L68) | [`Bits`](Statement.lean#L121) | A key generation that draws s bits of coins first and then gets K answers of b bits leaves at most 2^(s + Kb) candidates. | 57 |
| [`Merkle.inClass`](Witness/Table.lean#L124) |  | The Merkle table meets all premises on distinct inputs of which none opens a later one, with K = E = 3·2^h and v = h + 2. | 142 |
| [`slots`](Witness/Table.lean#L129) |  | Its 2^h slots are admissible inputs, and fewer than 2σ. | 0 |
| [`Merkle.figures`](Witness/Table.lean#L137) |  | The premises of the claim with figures hold for a table of 2^20 slots, with 2^31 messages at one slot, when each message counts as a new input. | 142 |
| [`Busy.inClass`](Witness/Busy.lean#L61) | [`InClass`](Statement.lean#L87) | A member stays in the class if its prover tosses coins and keeps them, and its verifier tosses a coin. | 97 |
| [`moves`](Witness/Busy.lean#L75) | [`Stateless`](../../Core/Statement/Scheme.lean#L93) | The changed scheme has a state, and its prover and verifier draw. | 42 |
| [`Busy.figures`](Witness/Busy.lean#L83) |  | The table so changed meets the premises of the claim with figures, and keeps a state. | 161 |
| [`escapes`](Witness/Outside.lean#L161) |  | Against a hashed seed with a verifier that accepts all proofs or none, q queries and any number of requests predict with chance at most 1/&#124;outputs&#124; + q/&#124;seeds&#124;. | 151 |
| [`control`](Witness/Outside.lean#L177) |  | There the attacker of Theorem 8 succeeds with chance at most 2^-234. | 210 |
| [`not_bound`](Witness/Outside.lean#L45) | [`CollisionBound`](Statement.lean#L35) | The verifier that accepts all proofs is not collision-bound. | 62 |
| [`complete`](Witness/Outside.lean#L34) | [`Complete`](Statement.lean#L32) | The verifier that accepts all proofs is complete. | 54 |
| [`not_complete`](Witness/Outside.lean#L54) | [`Complete`](Statement.lean#L32) | The verifier that refuses all proofs is not complete. | 54 |
| [`bound`](Witness/Outside.lean#L52) | [`CollisionBound`](Statement.lean#L35) | The verifier that refuses all proofs is collision-bound. | 62 |
| [`Chain.inClass`](Witness/Chain.lean#L75) |  | The chain tree meets all premises on distinct inputs of which none opens a later one, with K = E = (L + 2)·2^h and v = L + h + 1. | 145 |
| [`inOrder`](Witness/Chain.lean#L81) |  | The positions of a chain, in order, are admissible inputs, although each opens all earlier ones. | 93 |
| [`pins`](Witness/Pins.lean#L45) | [`Class`](Witness/Pins.lean#L7) | The class, the game, the bound and the counts are written out, and the attacker wins with chance 0.55 against a table of 2^20 slots when each message counts as a new input. | 337 |
| [`few`](Witness/Chain.lean#L89) |  | A key has fewer than 2σ positions. | 5 |
| [`atClaim`](Witness/Met.lean#L10) |  | The table of 2^20 slots meets the premises of the claim at σ = 2^30, with Q = 2σ messages at one slot. | 145 |
| [`runs`](Witness/Met.lean#L28) |  | Each scheme has the runs that completeness speaks of, and under a hash with collisions the table of 2^20 slots accepts two outputs for an honest key. | 114 |
| [`busyRuns`](Witness/Met.lean#L46) |  | The table whose prover and verifier toss coins also accepts two outputs for an honest key under that hash. | 118 |
