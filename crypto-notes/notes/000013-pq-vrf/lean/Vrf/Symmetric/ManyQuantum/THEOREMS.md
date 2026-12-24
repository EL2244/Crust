# Theorems of this folder

Design or topic: Secrecy against quantum queries, for many owners.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`values`](Main.lean#L9) | [`Values`](Statement/Claims.lean#L14) | For m owners, a simulator with tests turns the game on values with proofs into the telling game, at the error of hiding and the chance of a bad key or of equal public keys. | 688 |
| [`outputs`](Main.lean#L10) | [`Outputs`](Statement/Claims.lean#L19) | With the outer hash, δ is at most those terms, the advantage in the telling game, sqrt(W ρ) and the chance that two ideal public keys are equal. | 777 |
| [`tested`](Main.lean#L11) | [`Tested`](Statement/Claims.lean#L36) | Pseudorandomness is at most δ at two players, which keep the tester's counts. | 552 |
| [`tellerLifts`](Main.lean#L12) | [`TellerLifts`](Statement/Claims.lean#L25) | The teller is one circuit for all public keys, with one test for a call of the proof's hashes and one request for a request. | 518 |
| [`holderLifts`](Main.lean#L13) | [`HolderLifts`](Statement/Claims.lean#L32) | The player that holds the outer hash keeps all counts. | 474 |
| [`namedValues`](Main.lean#L14) | [`NamedValues`](Statement/Claims.lean#L42) | If the hashes see only the name (pk, x, y) of a statement, δ is that of a proof which hashes whole statements. | 647 |
| [`namedOutputs`](Main.lean#L15) | [`NamedOutputs`](Statement/Claims.lean#L51) | The bound on δ for outputs holds with named hashes. | 836 |
| [`namedTested`](Main.lean#L16) | [`NamedTested`](Statement/Tested.lean#L8) | With named hashes too, pseudorandomness is at most δ at two players, which keep the tester's counts. | 560 |
| [`hashed`](Main.lean#L17) | [`Hashed`](Statement/Claims.lean#L58) | The proofs with hashed trees are cases, with a key for the coins of each owner or with none. | 712 |
| [`reduction`](Main.lean#L20) | [`Reduction`](Statement/Ascon.lean#L48) | For m owners of the Ascon VRF with hashed trees, δ is at most the error of hiding, the errors of keys, the telling game on Ascon's permutation and sqrt(W/2^320), and the reduction meets the bounds for an ideal permutation. | 1564 |
| [`runs`](Main.lean#L21) | [`Runs`](Statement/Ascon.lean#L51) | The same with the error of hiding for hashes that take the statement and a running transcript. | 1560 |
| [`digests`](Main.lean#L22) | [`Digests`](Statement/Ascon.lean#L55) | The same with the error of hiding for any salt and digests. | 1566 |
| [`named`](Main.lean#L23) | [`Named`](Statement/Ascon.lean#L66) | The same for hashes of (pk, x, y), with a proved error of hiding for fresh coins. | 1670 |
| [`derived`](Main.lean#L24) | [`Derived`](Statement/Derived.lean#L97) | With the derived coins of lean.py, δ is at most sqrt(4 d + 1) (sqrt(p + e) + x) and the errors of keys, where p is the chance of a named predictor on Ascon's permutation. | 1618 |
| [`derivedLifts`](Main.lean#L25) | [`DerivedLifts`](Statement/Derived.lean#L107) | The predictor is one circuit with 3 q slots in 3 d layers, and it asks for n values. | 1400 |
| [`derivedIdeal`](Main.lean#L26) | [`DerivedIdeal`](Statement/Derived.lean#L113) | With an ideal permutation, p is at most (sqrt(99 W/2^128) + sqrt((W/2^134)^4 + 2^-61))^2 and a share 2^-320 for each input of each owner, so the main term stays below 1/2 up to W = 2^119/(4 d + 1) where owners times inputs number at most 2^284. | 1450 |
| [`derivedTested`](Main.lean#L27) | [`DerivedTested`](Statement/Tested.lean#L19) | With derived coins, a tester's advantage at Ascon's permutation is at most δ at two attackers with its counts. | 1296 |
| [`meets`](Main.lean#L28) | [`Meets`](Witness/Controls.lean#L15) | The premises hold for two owners at nine trees, with keyed, fresh and derived coins. | 1327 |
| [`needed`](Main.lean#L29) | [`Needed`](Witness/Controls.lean#L42) | With a constant function and no error of hiding δ is 1/2, so the telling term is needed, and two owners with one public key count as flawed. | 879 |
| [`pins`](Main.lean#L30) | [`Pins`](Witness/Controls.lean#L61) | A call for a salt or for the outer hash is a guess for the owner of its public key until that entry is opened, and a test passes for its own owner's offset alone. | 1048 |
| [`keyErrs`](Witness/Figures.lean#L74) | [`KeyErr`](Witness/Figures.lean#L14) | For up to 2^64 owners the errors of keys lie between m/2^128 and 1.25 m/2^128 + 2^-320. | 6 |
| [`spent`](Witness/Figures.lean#L88) | [`Spent`](Witness/Figures.lean#L17) | The counts are those of one quantum attacker and its requests, and players with a classical call, a request or a slot need them. | 1295 |
| [`computes`](Witness/Figures.lean#L102) | [`Computes`](Witness/Figures.lean#L24) | The attacker that computes Ascon's permutation answers its call by that permutation and passes a request on. | 1272 |
| [`counts`](Witness/Figures.lean#L103) | [`Counts`](Witness/Figures.lean#L43) | The counts for the figures admit 2^63 requests and 2^63 owners, or 2^28 owners with derived coins. | 9 |
| [`digestsAt`](Witness/Figures.lean#L134) | [`DigestsAt`](Witness/Figures.lean#L46) | With hashed trees at Ascon's two sets priced for them (12 trees and 118 bits, 9 and 114) and at 9 and 112, a set priced for AES trees, with digests and keyed coins, up to the work 2^100, δ is at most 2^-13 and the advantage at Ascon's permutation, which is at most 2^-12 at an ideal one. | 1657 |
| [`runsAt`](Witness/Figures.lean#L144) | [`RunsAt`](Witness/Figures.lean#L50) | The same figures hold where the salt is the statement and the transcript runs. | 1665 |
| [`runsFreshAt`](Witness/RunsFresh.lean#L15) | [`RunsFreshAt`](Witness/RunsFresh.lean#L11) | They hold with fresh coins too, if each proof sends 256 bits of its salt. | 1666 |
| [`namedAt`](Witness/Figures.lean#L149) | [`NamedAt`](Witness/Figures.lean#L55) | The same figures hold for hashes of (pk, x, y) with fresh coins and 256 sent bits. | 1734 |
| [`namedKeyedAt`](Witness/Keyed.lean#L17) | [`NamedKeyedAt`](Witness/Keyed.lean#L12) | The same figures hold for hashes of (pk, x, y) with keys of 256 bits for the coins and no sent salt. | 1738 |
| [`derivedAt`](Witness/Figures.lean#L160) | [`DerivedAt`](Witness/Figures.lean#L61) | At the same sets, with derived coins, 32-byte inputs and 2^28 owners, δ is at most 2^-99 and a main term that stays below 1/2 up to W = 2^119/(4 d + 1) at the predictor's chance on an ideal permutation. | 1778 |
| [`classes`](Witness/PinsSecond.lean#L11) |  | Pin: the classes of simulators and attackers, written out. | 1157 |
| [`teller`](Witness/PinsSecond.lean#L22) |  | Pin: each branch of the teller. | 433 |
| [`back`](Witness/PinsSecond.lean#L39) |  | Pin: each branch of the predictor's inner host. | 368 |
| [`conjuncts`](Witness/PinsSecond.lean#L50) | [`Still`](../../Core/Statement/System.lean#L148) | The landing keeps the simulator still, and states the reduction's budget and the first ideal bound. | 593 |
| [`reads`](Witness/PinsSecond.lean#L57) |  | The claim holds for each error of hiding, with keys for the coins, with none and with named hashes. | 1657 |
| [`derivedReads`](Witness/PinsSecond.lean#L69) |  | With derived coins at nine trees, the simulator is still and the predictor has its counts and its ideal chance. | 1743 |
| [`testers`](Witness/PinsSecond.lean#L83) |  | A tester's advantage is at most δ at two players with its counts, for each form with keys for the coins and for named hashes. | 1245 |
| [`derivedTester`](Witness/PinsSecond.lean#L100) |  | The same holds with derived coins, for a tester that calls the permutation. | 1287 |
| [`lifts`](Witness/PinsSecond.lean#L109) |  | The teller, the holder of H′ and the renamer keep the counts, and names leave δ as it is. | 1450 |
| [`namedKeyed`](Witness/Keyed.lean#L9) | [`NamedKeyed`](Statement/NamedKeyed.lean#L9) | The same where each owner has a key for its coins, with digests and no sent salt. | 1635 |
