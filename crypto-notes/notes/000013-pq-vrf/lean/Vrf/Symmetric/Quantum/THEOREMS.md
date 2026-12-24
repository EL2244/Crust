# Theorems of this folder

Design or topic: Secrecy of a frame against quantum queries.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`values`](Main.lean#L7) | [`Values`](../Statement/QuantumSecrecy.lean#L133) | A simulator with tests turns the game on values with proofs into the telling game, at the error of hiding and the chance of a bad key. | 755 |
| [`outputs`](Main.lean#L8) | [`Outputs`](../Statement/QuantumSecrecy.lean#L137) | With the outer hash, δ is at most those terms, the advantage in the telling game and sqrt(W ρ), where ρ bounds the chance of a value. | 846 |
| [`tested`](Main.lean#L9) | [`Tested`](../Statement/QuantumSecrecy.lean#L156) | Pseudorandomness is at most δ at two players, which keep the tester's counts. | 554 |
| [`tellerLifts`](Main.lean#L10) | [`TellerLifts`](../Statement/QuantumSecrecy.lean#L144) | The teller makes one test for a call of the proof's hashes and one request for a request, and keeps slots and layers. | 597 |
| [`holderLifts`](Main.lean#L11) | [`HolderLifts`](../Statement/QuantumSecrecy.lean#L151) | The player that holds the outer hash keeps all counts. | 477 |
| [`hashed`](Main.lean#L12) | [`Hashed`](../Statement/AsconQuantum.lean#L37) | The proofs with hashed trees are cases, with a key for the coins in the secret key or with none. | 764 |
| [`reduction`](Main.lean#L13) | [`Reduction`](../Statement/AsconQuantum.lean#L98) | For the Ascon VRF with hashed trees, δ is at most the error of hiding, 2^-128, the advantage in the telling game on Ascon's permutation and sqrt(W/2^320). | 1449 |
| [`runs`](Main.lean#L14) | [`Runs`](../Statement/AsconQuantum.lean#L112) | The same with the error of hiding for hashes that take the statement with what its relation reads, and a running transcript. | 1434 |
| [`digests`](Main.lean#L15) | [`Digests`](../Statement/AsconQuantum.lean#L117) | The same with the error of hiding for any salt and digests. | 1439 |
| [`idealGame`](Main.lean#L16) | [`IdealGame`](../Statement/AsconQuantum.lean#L104) | For a player that calls the permutation in superposition, the reduction passes these calls on, plays the telling game at Ascon's permutation, and meets the bounds for an ideal one with these calls counted. | 1424 |
| [`namedValues`](Main.lean#L18) | [`NamedValues`](../Statement/NamedQuantum.lean#L60) | If the hashes see only the name (pk, x, y) of a statement, δ is that of a proof which hashes whole statements, at a player with the same counts. | 735 |
| [`namedOutputs`](Main.lean#L19) | [`NamedOutputs`](../Statement/NamedQuantum.lean#L68) | The bound on δ for outputs holds with named hashes. | 903 |
| [`named`](Main.lean#L20) | [`Named`](../Statement/NamedQuantum.lean#L94) | Both theorems hold for the Ascon VRF with hashed trees whose hashes see (pk, x, y), with a proved error of hiding for fresh coins. | 1644 |
| [`namedKeyed`](Witness/Keyed.lean#L8) | [`NamedKeyed`](../Statement/NamedKeyed.lean#L30) | Both theorems hold where the hashes see (pk, x, y) and the coins have a key of their own, with digests and no sent salt. | 1603 |
| [`meets`](Main.lean#L22) | [`Meets`](Witness/Controls.lean#L29) | The premises hold for the Ascon VRF at nine trees, with inputs of 256 bits, and for a player that asks for a proof. | 1273 |
| [`needed`](Main.lean#L24) | [`Needed`](Witness/Controls.lean#L86) | With a constant function, no error of hiding and no bad key, δ is 1/2, so the telling term is needed. | 843 |
| [`counts`](Witness/Figures.lean#L52) | [`Counts`](Witness/Figures.lean#L26) | The counts for the figures admit 2^32 quantum queries in sequence, 2^64 classical ones and 2^64 requests. | 6 |
| [`digestsAt`](Witness/Figures.lean#L136) | [`DigestsAt`](Witness/Figures.lean#L38) | With hashed trees at Ascon's two sets priced for them (12 trees and 118 bits, 9 and 114) and at 9 and 112, a set priced for AES trees, with digests and keyed coins, up to the work 2^100, δ is at most 2^-13 and the advantage at Ascon's permutation, which is at most 2^-12 at an ideal one. | 1631 |
| [`runsAt`](Witness/Figures.lean#L160) | [`RunsAt`](Witness/Figures.lean#L42) | The same figures hold where the salt is the statement and the transcript runs. | 1638 |
| [`runsFreshAt`](Witness/RunsFresh.lean#L45) | [`RunsFreshAt`](Witness/RunsFresh.lean#L15) | They hold with fresh coins too, if each proof sends 256 bits of its salt. | 1639 |
| [`freshVoid`](Witness/RunsFresh.lean#L51) | [`FreshVoid`](Witness/RunsFresh.lean#L21) | The term for fresh coins is at least 1 from the first request on if no salt is sent, and after 2^64 requests if 128 bits are sent. | 13 |
| [`namedAt`](Witness/Figures.lean#L147) | [`NamedAt`](Witness/Figures.lean#L47) | The same figures hold for hashes of (pk, x, y) with fresh coins and 256 sent bits. | 1710 |
| [`namedKeyedAt`](Witness/Keyed.lean#L16) | [`NamedKeyedAt`](Witness/Keyed.lean#L12) | The same figures hold for hashes of (pk, x, y) with a key of 256 bits for the coins and no sent salt. | 1714 |
| [`keyedMet`](Witness/Keyed.lean#L36) | [`KeyedMet`](Witness/Keyed.lean#L29) | A player that asks for a proof meets the counts there, the verifier is that of the VRF with hashed trees, and the coins take the owner's key. | 1299 |
| [`budgets`](Witness/Budgets.lean#L23) | [`Budgets`](Witness/Budgets.lean#L16) | The budgets admit one quantum query on the hashes or on the permutation, and count it and requests. | 470 |
| [`computes`](Witness/Budgets.lean#L38) | [`Computes`](Witness/Budgets.lean#L36) | For the real player a call of the permutation gets Ascon's answer, and all else is passed on. | 159 |
| [`fresh`](Witness/Fresh.lean#L19) | [`Fresh`](Witness/Fresh.lean#L14) | The premises for named hashes hold with fresh coins, for a player that calls the permutation and asks for a proof. | 1300 |
| [`suited`](Witness/Met.lean#L40) | [`Suited`](Witness/Met.lean#L36) | At nine trees the frame of the Ascon VRF suits the hashed proof, which hides with an error below 2^-13 up to the work 2^100, and a statement has a valid witness. | 1289 |
| [`told`](Witness/Met.lean#L57) | [`Told`](Witness/Met.lean#L52) | At nine trees with digests and keyed coins, the premises on the frame, the oracles, hiding and values hold together, for players with one quantum query on the proof's hashes and a request. | 1448 |
| [`calling`](Witness/Met.lean#L76) | [`Meets`](../Statement/AsconQuantum.lean#L73) | A player with one quantum query on the permutation and a request for a proof meets the counts of the figures. | 1264 |
| [`names_met`](Witness/Met.lean#L94) | [`Names`](Witness/Met.lean#L88) | The same premises hold together for hashes of (pk, x, y) with fresh coins. | 1513 |
| [`testing`](Witness/Met.lean#L70) | [`Testing`](Witness/Met.lean#L64) | At nine trees a tester with one quantum query and a challenge meets the counts, and a key or a claim takes one hash to a point. | 1274 |
| [`classes`](Witness/PinsSecond.lean#L10) |  | Pin: the classes of frames and forms, written out. | 453 |
| [`marks`](Witness/PinsSecond.lean#L18) |  | Pin: each mark counts its own calls alone. | 16 |
| [`teller`](Witness/PinsSecond.lean#L30) |  | Pin: each branch of the teller. | 448 |
| [`reductions`](Witness/PinsSecond.lean#L48) |  | Pin: the reductions are compositions, and each branch of the renamer. | 565 |
| [`conjuncts`](Witness/PinsSecond.lean#L60) |  | The claims keep the simulator still, and state the reduction's budget and the first ideal bound. | 1031 |
| [`unkeyed`](Witness/PinsSecond.lean#L69) |  | The reduction and the ideal game hold with no key for the coins, and named hashes give the scheme with hashed trees. | 1627 |
| [`tester`](Witness/PinsSecond.lean#L81) |  | For each form with a key for its coins, a tester's advantage is at most δ at two players with its counts. | 1185 |
