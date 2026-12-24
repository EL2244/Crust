# Theorems of this folder

Design or topic: The Ascon mode on an ideal permutation.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`listing`](Main.lean#L8) | [`Listing`](Statement.lean#L80) | For a keyed ideal permutation with a public key made by one call, the chance to list the offset or an unopened value is at most the cost of the keyed calls, three rare events, and one term for each guess. | 295 |
| [`telling`](Main.lean#L9) | [`Telling`](Statement.lean#L85) | For the same modes, a quantum attacker with tests of the offset tells the real key and values from uniform ones with at most the cost of the keyed calls and three rare events. | 349 |
| [`asconListing`](Main.lean#L10) | [`Listing`](../Statement/AsconIdeal.lean#L66) | The listing bound for the Ascon mode with the 136-bit key and the self-binding public key, with free counts, for any expansion of the matrices and any side world of tables. | 379 |
| [`asconTelling`](Main.lean#L11) | [`Telling`](../Statement/AsconIdeal.lean#L71) | The telling bound for the same mode against quantum queries, with free counts. | 433 |
| [`asconTelling128`](Main.lean#L12) | [`Telling128`](../Statement/AsconIdeal.lean#L79) | A quantum attacker with work W wins the telling game with advantage at most sqrt(8.07 W/2^128) + (W/2^138)^4 + 2^-62. | 425 |
| [`thin`](Main.lean#L13) | [`Thin`](../Statement/AsconIdeal.lean#L75) | Three keys have one image under the stacked matrices with chance at most 2^-234, for matrices from hashes and from an ideal AES-256 in counter mode. | 244 |
| [`atAscon`](Main.lean#L14) | [`AtAscon`](../Statement/AsconIdeal.lean#L32) | With Ascon's own permutation as the oracle, both games are the games of the frame. | 458 |
| [`short`](Main.lean#L15) | [`Short`](../Statement/AsconIdeal.lean#L96) | The 128-bit form meets the premises of the general bounds with a load of 2/2^128. | 124 |
| [`unmasked`](Main.lean#L16) | [`Unmasked`](Witness/Games.lean#L16) | With no key added at the end, one value and one inverse call win the listing game with chance 1. | 270 |
| [`probed`](Main.lean#L17) | [`Probed`](Witness/Games.lean#L19) | One test wins the telling game with the chance that its guess is the offset. | 254 |
| [`timed`](Main.lean#L18) | [`Timed`](Witness/Games.lean#L22) | A guess at a value counts before the request for it and not after. | 96 |
| [`meets`](Main.lean#L19) | [`Meets`](Witness/Games.lean#L25) | The Ascon mode meets the premises of the general bounds. | 215 |
| [`sums_holds`](Witness/Sums.lean#L35) | [`Sums`](Witness/Sums.lean#L16) | Deutsch's algorithm on two calls is one query in one layer, and is not played with one classical call if there is no layer or no counted call in a routine. | 106 |
| [`modeQuantum`](Witness/Budgets.lean#L20) | [`ModeQuantum`](Witness/Budgets.lean#L17) | The budget of a mode admits one quantum query on the permutation or on the hashes, and counts it. | 214 |
| [`budgetQuantum`](Witness/Budgets.lean#L51) | [`BudgetQuantum`](Witness/Budgets.lean#L48) | The same holds for the budget of the Ascon mode. | 311 |
| [`tries_holds`](Witness/World.lean#L30) | [`Tries`](Witness/World.lean#L26) | In the ideal world one call under a guessed key wins with chance 2^-136, and the games are those of the mode that meets the premises. | 498 |
| [`modeMeets`](Witness/Met.lean#L52) | [`ModeMeets`](Witness/Met.lean#L47) | The Ascon mode beside the crate's oracles, on inputs of 32 bytes, meets the premises of the general bounds, with players that make a quantum query, a request and a guess or a test. | 762 |
| [`asconMeets`](Witness/Met.lean#L81) | [`AsconMeets`](Witness/Met.lean#L74) | The same players meet the premises of the bounds for the Ascon mode, at the work 2^64. | 759 |
| [`cases`](Witness/Met.lean#L100) | [`Cases`](Witness/Met.lean#L97) | The 128-bit form with no key added at the end meets the premises on modes, and the target of a commitment is reached in the 128-bit form and in both Ascon modes. | 598 |
| [`costsAt`](Witness/CostsSecond.lean#L16) | [`CostsAt`](Witness/CostsSecond.lean#L10) | With no quantum query the cost of the keyed calls is linear, and with 2^32 quantum queries on the permutation the bound is 2^-28 for listing after 2^32 - 1 requests, and 2^-14 for telling, in one layer, after 2^64 - 1. | 522 |
