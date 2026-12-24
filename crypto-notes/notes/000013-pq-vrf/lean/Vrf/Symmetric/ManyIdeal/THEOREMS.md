# Theorems of this folder

Design or topic: Many owners on an ideal permutation.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`listing`](Main.lean#L6) | [`ListingAny`](Statement.lean#L41) | For m owners of a keyed ideal permutation, the chance to list an owner's offset or an unopened value is at most the cost of n + m keyed calls, rare events, and one term for each guess, with no factor m on the queries. | 315 |
| [`telling`](Main.lean#L7) | [`TellingAny`](Statement.lean#L45) | For the same modes, a quantum attacker with tests of offsets tells m real keys and their values from uniform ones with at most the cost of the keyed calls and the rare events. | 371 |
| [`asconListing`](Main.lean#L8) | [`ListingAny`](Statement.lean#L67) | The listing bound for m Ascon keys of 136 bits with self-binding public keys, with free counts. | 396 |
| [`asconTelling`](Main.lean#L9) | [`TellingAny`](Statement.lean#L72) | The telling bound for the same keys against quantum queries, with free counts. | 451 |
| [`asconListing128`](Main.lean#L10) | [`ListingAny128`](Statement.lean#L83) | A classical attacker with Q calls and guesses in all, after at most 2^64 values and keys, wins the listing game with chance at most 1.03 Q/2^128. | 326 |
| [`asconTelling128`](Main.lean#L11) | [`TellingAny128`](Statement.lean#L88) | A quantum attacker with work W, where each request to any owner ends a round, wins the telling game with advantage at most sqrt(8.19 W/2^128) + (W/2^138)^4 + 2^-61. | 441 |
| [`quantumListing128`](Main.lean#L12) | [`QuantumListing128`](Witness/Figures.lean#L13) | A quantum attacker with work W, g early guesses and g' listed offsets wins the listing game with chance at most sqrt(8.19 W/2^128) + (W/2^138)^4 + 2^-61 + g/2^320 + g'/2^128. | 387 |
| [`costs`](Main.lean#L13) | [`Costs`](Witness/Figures.lean#L9) | With no quantum query the cost of the keyed calls is linear, and the classical bound in which the bridges end is at most 1.03 Q/2^128. | 14 |
| [`atAscon`](Main.lean#L14) | [`AtAsconAny`](Statement.lean#L53) | With Ascon's own permutation as the oracle, both games are the games of the frame. | 476 |
| [`short`](Main.lean#L15) | [`ShortAny`](Statement.lean#L93) | The 128-bit form meets the further premises with a load of 4/2^128. | 59 |
| [`flawed`](Main.lean#L16) | [`Flawed`](Statement.lean#L100) | At Ascon's permutation, two of m public keys are equal with chance at most m/2^131 + C(m, 2)/2^264, and an offset is zero with chance at most m/2^128. | 452 |
| [`unmasked`](Main.lean#L17) | [`Unmasked`](Witness/Games.lean#L16) | With no key added at the end, one value and one inverse call win the listing game for any owner. | 283 |
| [`probed`](Main.lean#L18) | [`Probed`](Witness/Games.lean#L19) | One test wins the telling game with the chance that its guess is the named owner's offset. | 244 |
| [`meets`](Main.lean#L19) | [`Meets`](Witness/Games.lean#L23) | The Ascon mode meets the premises of the general bounds. | 220 |
| [`turned`](Main.lean#L20) | [`Turned`](Witness/Games.lean#L26) | A keyed call turns the output of the permutation before it adds the mask, and the load on outputs undoes both. | 46 |
| [`budgets`](Witness/Met.lean#L25) | [`Budgets`](Witness/Met.lean#L14) | A player against two owners with one quantum query on P and a request meets the budgets of the four games. | 391 |
| [`budgetsAny`](Witness/BudgetsSecond.lean#L21) | [`BudgetsAny`](Witness/BudgetsSecond.lean#L11) | The budgets for many owners agree with those for one on a player that does not read the public keys, and admit and count one quantum query. | 355 |
