# Theorems of this folder

Design or topic: Several parameter sets in one game.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`setsHide`](Main.lean#L7) | [`SetsHide`](Statement/Hide.lean#L106) | Theorem C holds for several parameter sets that share their ciphers and hashes, where a request makes a proof under each set and a query still lists 2ν guesses. | 716 |
| [`allSecret`](Main.lean#L8) | [`AllSecret`](Statement/Crate.lean#L135) | The crate on bytes is pseudorandom for m users who prove under any of the three sets, up to the error of Theorem C for three proofs a request, the listing game on Ascon's permutation and the term for equal keys. | 1752 |
| [`allFigure`](Main.lean#L9) | [`AllFigure`](Statement/Crate.lean#L140) | After at most 2^64 proofs and keys that error is at most N/2^131 + (νN/2^128)² + m/2^130 at ν = 4, and 2^-36 more at ν = 2. | 371 |
| [`allBridge`](Main.lean#L10) | [`AllBridge`](Statement/Crate.lean#L145) | For a tester on bytes that calls the permutation as an oracle, one player bounds its advantage at Ascon's permutation and meets the listing bound at an ideal one. | 1808 |
| [`sameKeys`](Main.lean#L11) | [`SameKeys`](Statement/Crate.lean#L157) | Keys and outputs are the same under each set. | 1192 |
| [`premises`](Main.lean#L12) | [`Premises`](Witness/Crate.lean#L10) | The crate's three sets meet the premises, and a tester may ask for one input under two sets. | 1321 |
| [`proves`](Main.lean#L13) | [`Proves`](Witness/Prove.lean#L11) | A request that names a set is answered by that set's prover, the proof under a new key fails with chance at most 2^-1044, and a verifier makes between 10^5 and 2^23 calls. | 1244 |
| [`shown`](Main.lean#L14) | [`Shown`](Witness/Shown.lean#L21) | A joint prover that adds the offset to its proofs has slack 1 against one request, at the crate's sets too. | 1035 |
| [`pins`](Main.lean#L15) | [`Pins`](Witness/Pins.lean#L9) | At the numbers of one set the error is that of Theorem C, and the sets share the points for coins and counters but not for salts. | 582 |
| [`allApplied`](Witness/Applied.lean#L47) | [`AllApplied`](Witness/Applied.lean#L35) | For two users, 2^64 calls and 2^62 requests under any set, the error is 2^-42 and the chance at an ideal permutation at most 2^-37, also for a tester with one call of each kind. | 1806 |
| [`kept_met`](Witness/MetRest.lean#L10) |  | Under each of the crate's three sets the simulator has a record for any last digest, which answers the counters under it. | 704 |
| [`players`](Witness/PlayersSecond.lean#L34) | [`Players`](Witness/PlayersSecond.lean#L15) | The named listers are the reductions for the frame, and the players of the bridges for many owners have their chances at Ascon's permutation. | 2129 |
| [`guesses_pin`](Witness/PlayersSecond.lean#L45) | [`Guesses`](Witness/PlayersSecond.lean#L39) | A guess of the joint system is a guess of Theorem C at the same query, and the relay passes keys, calls and challenges on. | 1273 |
| [`two`](Witness/PlayersSecond.lean#L69) | [`Two`](Witness/PlayersSecond.lean#L57) | At ν = 2, after 2^40 calls and requests, the error of the three figures is at most 2^-35. | 1513 |
