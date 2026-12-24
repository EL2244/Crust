# Theorems of this folder

Design or topic: Keyed permutations against classical queries.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`listing`](Main.lean#L9) | [`SharpListing`](Statement.lean#L18) | Against classical queries a call of the ideal permutation costs one load in the listing game, and new answers that meet earlier entries add a term over the number of blocks. | 223 |
| [`telling`](Main.lean#L13) | [`SharpTelling`](Statement.lean#L22) | The same holds in the telling game, where a call or test costs the larger of the load and the chance of a guess. | 275 |
| [`asconListing`](Main.lean#L52) | [`SharpListing`](Statement.lean#L36) | With the 136-bit key, a classical attacker with Q calls, guesses and values in all wins the listing game with chance at most 1.01 Q/2^128. | 305 |
| [`asconTelling`](Main.lean#L64) | [`SharpTelling`](Statement.lean#L40) | It wins the telling game with advantage at most 1.01 Q/2^128. | 357 |
| [`short`](Main.lean#L112) | [`SharpShort`](Statement.lean#L50) | For the 128-bit form the chance in the listing game is at most 2.01 Q/2^128 + Q^3/2^384. | 213 |
| [`listingAny`](Main.lean#L17) | [`SharpListingAny`](Statement.lean#L27) | For m owners a classical call costs one load in the listing game, and so does each value and each key. | 248 |
| [`tellingAny`](Main.lean#L22) | [`SharpTellingAny`](Statement.lean#L31) | The same holds in the telling game for m owners. | 301 |
| [`asconListingAny`](Main.lean#L84) | [`ListingAny128`](../ManyIdeal/Statement.lean#L83) | With 136-bit keys and at most 2^64 values and keys, the chance in the listing game is at most 1.03 Q/2^128. | 326 |
| [`asconTellingAny`](Main.lean#L97) | [`SharpTellingAny`](Statement.lean#L45) | The advantage in the telling game is at most 1.03 Q/2^128. | 376 |
| [`needed`](Main.lean#L124) |  | With no key added at the end, a player within the budget wins the listing game for certain. | 199 |
| [`modes`](Witness/Met.lean#L45) | [`Modes`](Witness/Met.lean#L32) | The mode of the 136-bit key meets the premises for one and for two owners, with players that call P, hash, request, and guess or test. | 351 |
| [`figures`](Witness/Met.lean#L66) | [`Figures`](Witness/Met.lean#L50) | Such players meet the counts of the figures for the 136-bit key and the 128-bit form, with inputs of 256 bits. | 336 |
| [`unmasked`](Witness/Met.lean#L75) |  | A mode on 320-bit blocks with no key added at the end meets the other premises. | 94 |
| [`classicalAt`](Witness/FiguresSecond.lean#L33) | [`ClassicalAt`](Witness/FiguresSecond.lean#L9) | With 2^60 calls, requests, guesses and owners each classical chance is at most 2^-64, and 2^-63 for the 128-bit form. | 535 |
| [`quantumAt`](Witness/FiguresSecond.lean#L42) | [`QuantumAt`](Witness/FiguresSecond.lean#L22) | With 2^32 quantum queries in sequence, 2^64 classical calls and fewer than 2^32 requests, each of the three quantum figures is at most 2^-28. | 557 |
