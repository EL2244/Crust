# Theorems of this folder

Design or topic: Pseudorandomness from the listing game.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`outer`](../Proof/Outer.lean#L36) | [`Outer`](../Statement/Secrecy.lean#L145) | An unopened output is uniform unless the attacker asks the outer hash at its value before the value is shown. | 316 |
| [`simulated`](../Proof/Simulated.lean#L72) | [`Simulated`](../Statement/Secrecy.lean#L148) | What an attacker guesses beside proofs, a named player lists from values alone, up to the slack of the proof and the share of bad keys. | 323 |
| [`renamed`](../Proof/Loose.lean#L180) | [`Renamed`](../Statement/Named.lean#L92) | A proof whose hashes see only the key, the input and the value hides as well as one that hashes the whole statement. | 239 |
| [`looseWorlds`](../Proof/Loose.lean#L36) | [`LooseWorlds`](../Statement/Named.lean#L52) | Random oracles beside tables, and hashes beside ideal ciphers, may be read at swapped statements. | 248 |
| [`hidden`](../Proof/Loose.lean#L210) | [`Hidden`](../Statement/Named.lean#L103) | For each frame, the advantage against pseudorandomness is at most the error of hiding, the chance in the listing game and the share of bad keys. | 499 |
| [`reductionCounts`](../Proof/Loose.lean#L223) | [`ReductionCounts`](../Statement/Named.lean#L114) | The requests, guesses, list and oracle calls of the whole reduction are bounded by the tester's counts. | 342 |
| [`renamings`](Proof/Ascon.lean#L18) | [`Renaming`](../Statement/AsconSecret.lean#L17) | The slim proof and the proof with AES trees hash names through the points that hold a statement. | 705 |
| [`crateSecret`](Proof/Ascon.lean#L64) | [`CrateSecret`](../Statement/AsconSecret.lean#L35) | The VRF of the crate is pseudorandom up to the error of Theorem C and the listing game on Ascon's permutation. | 1372 |
| [`crateFigure`](Proof/Ascon.lean#L177) | [`CrateFigure`](../Statement/AsconSecret.lean#L42) | After at most 2^64 proofs that error is at most N/2^131 + (νN/2^128)² for N calls in all, with 2ν listed offsets for each call, at ν = 4, and at ν = 2 with 2^-36 more. | 1379 |
| [`hashedSecret`](Proof/Ascon.lean#L114) | [`HashedSecret`](../Statement/AsconSecret.lean#L55) | With hashed trees it is pseudorandom up to the error of Theorem 3, 2^-128 for the offset zero and the listing game. | 1209 |
| [`hashedFigure`](Proof/Ascon.lean#L118) | [`HashedFigure`](../Statement/AsconSecret.lean#L63) | At the sizes of lean.py that error is n/2^1044 + 4N²/2^256 + 2^-128, with one listed offset for each call. | 1204 |
| [`crateBridge`](Proof/Bridge.lean#L66) | [`CrateBridge`](../Statement/AsconBridge.lean#L54) | For a tester that calls the permutation as an oracle, one player bounds its advantage at Ascon's permutation and meets the listing bound at an ideal one. | 1428 |
| [`hashedBridge`](Proof/Bridge.lean#L74) | [`HashedBridge`](../Statement/AsconBridge.lean#L63) | The same holds with hashed trees. | 1305 |
| [`simulable`](Proof/Delta.lean#L130) | [`Simulable`](../Statement/Delta.lean#L81) | For each frame, δ against classical queries is at most the error of hiding, the chance in the listing game, the advantage in the telling game with no test and the share of bad keys. | 589 |
| [`deltaCounts`](Proof/Delta.lean#L78) | [`DeltaCounts`](../Statement/Delta.lean#L92) | The calls of the two players are bounded by the attacker's counts, and the teller makes no test. | 364 |
| [`deltaHashes`](Proof/Delta.lean#L98) | [`DeltaHashes`](../Statement/Delta.lean#L102) | Their calls of the proof's oracles are those of the player, of reading the key, of simulations and of checks. | 348 |
| [`crateDelta`](Proof/Delta.lean#L174) | [`CrateDelta`](../Statement/Delta.lean#L110) | The VRF of the crate is simulated up to the error of Theorem C and the two games on Ascon's permutation. | 1455 |
| [`hashedDelta`](Proof/Delta.lean#L200) | [`HashedDelta`](../Statement/Delta.lean#L118) | With hashed trees it is simulated up to the error of hiding, 2^-128 and the two games. | 1328 |
| [`crateDeltaBridge`](Proof/DeltaBridge.lean#L75) | [`CrateDeltaBridge`](../Statement/DeltaBridge.lean#L33) | For an attacker that calls the permutation as an oracle, both players meet the bounds for an ideal permutation. | 1516 |
| [`hashedDeltaBridge`](Proof/DeltaBridge.lean#L84) | [`HashedDeltaBridge`](../Statement/DeltaBridge.lean#L44) | The same holds with hashed trees. | 1391 |
| [`spyCounts`](../Proof/Counts.lean#L37) | [`SpyCounts`](../Statement/SecrecyCounts.lean#L43) | The spy makes one guess for a call of the outer hash, one request for a request, and names each challenge once for a call. | 251 |
| [`askerCounts`](../Proof/Counts.lean#L100) | [`AskerCounts`](../Statement/SecrecyCounts.lean#L48) | The asker adds the calls of key generation and of the statements, and asks for one proof for a request. | 193 |
| [`watchCounts`](../Proof/Counts.lean#L135) | [`WatchCounts`](../Statement/SecrecyCounts.lean#L56) | The checks add their queries for each proof, change nothing if empty, and are those of Theorem C for AES trees. | 373 |
| [`listerCounts`](../Proof/Counts.lean#L222) | [`ListerCounts`](../Statement/SecrecyCounts.lean#L63) | The lister's requests, guesses, oracle calls and list are bounded by the player's counts. | 191 |
| [`cut`](../Proof/Counts.lean#L11) | [`Cut`](../Statement/SecrecyCounts.lean#L74) | A list that is short on the paths that can occur may be cut to that length with no change in the game. | 124 |
| [`liarCounts`](../Proof/Counts.lean#L113) | [`LiarCounts`](../Statement/SecrecyCounts.lean#L39) | The liar reads each listed statement, checks its proof and reads one statement again. | 111 |
| [`exposed`](Witness/Games.lean#L18) | [`Exposed`](Witness/Games.lean#L15) | If all keys give one value, one call of the outer hash wins the game of pseudorandomness, and the spy wins with it. | 320 |
| [`earlyPins`](Witness/Games.lean#L36) | [`EarlyPins`](Witness/Games.lean#L33) | A guess counts before the proof and not after it, and only if the value is shown. | 117 |
| [`secretPremises`](Witness/Games.lean#L50) | [`SecretPremises`](Witness/Games.lean#L46) | The premises hold at the crate's three sets, and at the recommended set with hashed trees. | 226 |
| [`shownKey`](Witness/Shown.lean#L106) | [`ShownKey`](Witness/Shown.lean#L32) | If the proof shows the key, a tester with one request wins at another input while the reduction lists with small chance, so the error of hiding is needed. | 482 |
| [`computes`](Witness/Bridges.lean#L22) | [`Computes`](Witness/Bridges.lean#L17) | In the real testers and players of the bridges a call of the permutation gets Ascon's answer, and all else is passed on. | 395 |
| [`reductions`](Witness/Reductions.lean#L13) | [`Reductions`](Witness/Reductions.lean#L8) | At Ascon's permutation the players of the bridges have the chances of the frame's reductions. | 731 |
| [`oneCall`](Witness/Bridges.lean#L39) | [`OneCall`](Witness/Bridges.lean#L27) | One call meets a budget of the bridges exactly if the budget allows its kind. | 385 |
| [`trial`](Witness/Bridges.lean#L56) | [`Trial`](Witness/Bridges.lean#L52) | A tester that calls the permutation, asks for a proof and a challenge and hashes a guess meets the budgets. | 402 |
| [`idealFigure`](Witness/Bridges.lean#L95) | [`IdealFigure`](Witness/Bridges.lean#L64) | With at most 2^64 calls and requests of each kind the ideal bounds are below 2^-36 for the crate and 2^-61 with hashed trees. | 332 |
| [`searched`](Witness/Search.lean#L46) | [`Searched`](Witness/Search.lean#L26) | In each frame a search over all keys wins the listing and telling games unless the public key has two openings. | 285 |
| [`searchWins`](Witness/Search.lean#L160) | [`SearchWins`](Witness/Search.lean#L94) | With no call of the permutation the search wins both games at Ascon's permutation and neither at an ideal one, so the bridges have content at the named reductions alone. | 809 |
| [`crateApplied`](Witness/Applied.lean#L34) | [`CrateApplied`](Witness/Applied.lean#L12) | After at most 2^64 calls and requests of each kind, the crate's bridges give an error of 2^-42 and chances below 2^-36 at an ideal permutation, also for a named tester. | 1562 |
| [`players`](Witness/Met.lean#L34) | [`Players`](Witness/Met.lean#L27) | In each frame a tester, a judge and a guesser that call the proof's oracle, ask for a proof and guess a value meet counts of one or two calls. | 221 |
| [`crateMeets`](Witness/Met.lean#L80) | [`CrateMeets`](Witness/Met.lean#L76) | The premises of the theorems on frames hold together at the three sets of the crate on bytes, on inputs of 32 bytes, with the error of Theorem C at ν = 2. | 1255 |
| [`hashedMeets`](Witness/Met.lean#L124) | [`HashedMeets`](Witness/Met.lean#L118) | They hold together with hashed trees at 9 trees and 112 bits, with the premises on sizes and a bound on hiding. | 1215 |
| [`countsMeet`](Witness/Met.lean#L170) | [`CountsMeet`](Witness/Met.lean#L161) | At the crate's three sets and with hashed trees, players that hash a statement into a salt, ask for a proof and call the permutation meet the budgets, the counts of the proofs hold, and each key has a valid statement. | 1380 |
| [`hashedSecretWritten`](Witness/ClaimsThird.lean#L19) | [`HashedSecretWritten`](Witness/ClaimsThird.lean#L9) | Pin: pseudorandomness with hashed trees, with its premises, budgets, error terms and reduction written out. | 1203 |
| [`crateBridgeWritten`](Witness/ClaimsThird.lean#L37) | [`CrateBridgeWritten`](Witness/ClaimsThird.lean#L23) | Pin: the bridge of the crate, with its six budgets and the terms of both bounds written out. | 1420 |
