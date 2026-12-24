# Theorems of this folder

Design or topic: Prediction with tests and checks on an ideal permutation.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`search`](../../Qrom/Proof/KeyedSearch/Glue.lean#L125) | [`Search`](../../Qrom/Statement/KeyedSearch.lean#L33) | The theorem on keyed calls in root form: the real chance of an event is at most the square of the root of its ideal chance plus 2 sqrt(μ q d) and sqrt(8 ε q b), where tests may read one entry of the family. | 178 |
| [`predicting`](Proof/Top.lean#L108) | [`Predicting`](Statement.lean#L29) | For a keyed ideal permutation, a quantum attacker with tests and with checks of values predicts an unrequested value with a chance that has no square root in its work. | 295 |
| [`predicting128`](Proof/Ascon.lean#L72) | [`Predicting128`](Statement.lean#L47) | For the Ascon mode that chance is at most (sqrt(8.08 W/2^128) + sqrt((W/2^138)^4 + 2^-62))^2 and a share 2^-320 for each input. | 372 |
| [`paddedShare`](Proof/Ascon.lean#L86) | [`PaddedShare`](Statement.lean#L60) | Tests of the offset and padded checks pass for a share 2^-128 at most. | 26 |
| [`predictsAtAscon`](Proof/Ascon.lean#L96) | [`PredictsAtAscon`](Statement.lean#L63) | At Ascon's permutation the game of prediction is that of the frame. | 371 |
| [`pins`](Witness/Games.lean#L23) | [`Pins`](Witness/Games.lean#L19) | A test that gives the key away wins the game of prediction with two calls, and a requested value does not count. | 247 |
| [`probed_eq`](Proof/Crate.lean#L7) |  | The crate's game of prediction is this game, with tests of the offset and padded checks. | 493 |
| [`predictMeets`](Witness/Met.lean#L41) | [`PredictMeets`](Witness/Met.lean#L35) | The Ascon mode beside the crate's oracles, with tests and padded checks on inputs of 32 bytes, meets the premises of both bounds with a player that makes one query in superposition, at the work 2^64. | 844 |
| [`probesMeet`](Witness/Met.lean#L62) | [`ProbesMeet`](Witness/Met.lean#L59) | A player with a test and a request exists in the crate's game, and one query with one keyed call on a 128-bit permutation meets the premises of the root form. | 774 |
