# Theorems of this folder

Design or topic: Pseudorandomness for many users.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`outer`](Main.lean#L6) | [`Outer`](Statement/Secrecy.lean#L119) | For m owners, an unopened output is uniform unless the outer hash is asked at its value first, or two public keys are equal. | 340 |
| [`simulated`](Main.lean#L7) | [`Simulated`](Statement/Secrecy.lean#L122) | What an attacker guesses beside the proofs of m owners, a named player lists from values alone, up to the slack of the proof and the chance of a bad or equal key. | 356 |
| [`renamed`](Main.lean#L8) | [`Renamed`](Statement/Secrecy.lean#L127) | Hashes that see only the key, the input and the value cost nothing for m owners. | 249 |
| [`hidden`](Main.lean#L9) | [`Hidden`](Statement/Secrecy.lean#L130) | For each frame and m owners, the advantage against pseudorandomness is at most the error of hiding, the chance in the listing game for m owners and the chance of a bad or equal key. | 529 |
| [`reductionCounts`](Main.lean#L10) | [`ReductionCounts`](Statement/Secrecy.lean#L140) | The calls of the reduction are those for one owner, with the reading of each key. | 367 |
| [`crateSecret`](Main.lean#L11) | [`CrateSecret`](Statement/Ascon.lean#L16) | The VRF of the crate is pseudorandom for m users, up to the error of Theorem C, the listing game on Ascon's permutation and m/2^131 + C(m, 2)/2^264. | 1401 |
| [`crateFigure`](Main.lean#L12) | [`CrateFigure`](Statement/Ascon.lean#L32) | After at most 2^64 proofs and keys the error beside the listing game is at most N/2^131 + (νN/2^128)² + m/2^130 at ν = 4, and 2^-36 more at ν = 2. | 1405 |
| [`hashedSecret`](Main.lean#L13) | [`HashedSecret`](Statement/Ascon.lean#L25) | With hashed trees the error is that of hiding, m/2^128 for a zero offset, the listing game and the same term for equal keys. | 1275 |
| [`hashedFigure`](Main.lean#L14) | [`HashedFigure`](Statement/Ascon.lean#L41) | At the sizes of lean.py the error beside the listing game is n/2^1044 + 4N²/2^256 + 1.25 m/2^128. | 1231 |
| [`crateBridge`](Main.lean#L15) | [`CrateBridge`](Statement/Ascon.lean#L74) | For a tester that calls the permutation as an oracle, one player bounds its advantage at Ascon's permutation and meets the listing bound for m owners at an ideal one. | 1459 |
| [`hashedBridge`](Main.lean#L16) | [`HashedBridge`](Statement/Ascon.lean#L83) | The same holds with hashed trees. | 1336 |
| [`simulable`](Main.lean#L17) | [`Simulable`](Statement/Delta.lean#L80) | For each frame and m owners, δ against classical queries is at most the error of hiding, the two games for m owners and the chance of a bad or equal key. | 622 |
| [`deltaCounts`](Main.lean#L18) | [`DeltaCounts`](Statement/Delta.lean#L91) | The requests, guesses, list and hashes of the two players are bounded by the attacker's counts, and the teller makes no test. | 391 |
| [`deltaHashes`](Main.lean#L19) | [`DeltaHashes`](Statement/Delta.lean#L101) | So are their calls of the proof's oracles. | 375 |
| [`crateDelta`](Main.lean#L20) | [`CrateDelta`](Statement/Delta.lean#L126) | The VRF of the crate is simulated for m users up to the error of Theorem C, the two games and the term for equal keys, and both players meet the bounds for an ideal permutation. | 1551 |
| [`hashedDelta`](Main.lean#L22) | [`HashedDelta`](Statement/Delta.lean#L139) | The same holds with hashed trees, with m/2^128 for a zero offset. | 1426 |
| [`hashedBridgesAt`](Main.lean#L24) | [`HashedBridgesAt`](Witness/Bridges.lean#L10) | At the sizes of lean.py both bridges for hashed trees hold with the error n/2^1044 + 4N²/2^256 + 1.25 m/2^128 and no premise on hiding. | 1431 |
| [`twins`](Main.lean#L25) | [`Twins`](Witness/Games.lean#L15) | If two owners have one key, a request and a challenge win the game, so the term for equal keys is needed. | 250 |
| [`pins`](Main.lean#L26) | [`Pins`](Witness/Games.lean#L47) | A guess counts only for the owner that it names, and a public key with no owner gets no guess. | 142 |
| [`meets`](Main.lean#L27) | [`Meets`](Witness/Games.lean#L60) | A tester that asks two owners for a proof meets the premises at a set of the crate. | 1096 |
| [`spent`](Main.lean#L28) | [`Spent`](Witness/Bridges.lean#L43) | A tester and a player with one call of each kind meet the counts of the bridges, and no count can be 0. | 379 |
| [`reals`](Main.lean#L29) | [`Reals`](Witness/Bridges.lean#L66) | The players at Ascon's permutation answer each call of P by it and pass the other calls on. | 393 |
| [`figureApplied`](Witness/Applied.lean#L23) | [`FigureApplied`](Witness/Applied.lean#L12) | For two users and at most 2^64 queries and proofs the crate's error is 2^-42, also for a tester with one call of each kind. | 1431 |
| [`frames`](Witness/Met.lean#L74) | [`Frames`](Witness/Met.lean#L22) | At nine trees with hashed trees and the sizes of lean.py, the premises on the frame, its two proofs and its oracles hold together, and players against two users with one call of each kind meet the counts. | 1335 |
| [`crated`](Witness/Met.lean#L106) | [`Crated`](Witness/Met.lean#L91) | Such players meet the counts at a set of the crate, with inputs of 256 bits. | 1132 |
| [`counts`](Witness/Met.lean#L88) | [`Counts`](Witness/Met.lean#L78) | At nine trees the frame and its hashed proof have counts of calls, with one guess for a query, and a player on outputs with one call of each kind meets the counts for δ. | 1132 |
| [`hashedAt`](Witness/HashedSecond.lean#L39) | [`HashedAt`](Witness/HashedSecond.lean#L11) | With hashed trees at 9 trees and 112 bits, for one user and two and 2^62 calls of each kind, the error is 2^-86 and the ideal chances are at most 2^-59. | 1783 |
| [`usersHashedWritten`](Witness/ClaimsThird.lean#L17) | [`UsersHashedWritten`](Witness/ClaimsThird.lean#L9) | Pin: pseudorandomness with hashed trees for m users, with its budgets, error terms and reduction written out. | 1270 |
| [`usersBridgeWritten`](Witness/ClaimsThird.lean#L36) | [`UsersBridgeWritten`](Witness/ClaimsThird.lean#L20) | Pin: the bridge of the crate for m users, with its six budgets and the terms of both bounds written out. | 1450 |
