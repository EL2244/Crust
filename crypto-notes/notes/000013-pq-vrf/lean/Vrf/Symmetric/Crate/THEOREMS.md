# Theorems of this folder

Design or topic: The VRF of the crate against quantum queries.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`crateQuantum`](Main.lean#L5) | [`CrateQuantum`](../Statement/CrateQuantum.lean#L125) | For the VRF of the crate, δ is at most the root of 4d + 1 times the sum of the named predictor's chance on Ascon's permutation and the error of hiding, plus 2^-127. | 1721 |
| [`crateTester`](Main.lean#L6) | [`CrateTester`](../Statement/CrateTester.lean#L14) | The advantage of a quantum tester against pseudorandomness is at most the sum of two such roots, for two named players with its counts, plus 2^-126. | 1635 |
| [`predictorLifts`](Main.lean#L7) | [`PredictorLifts`](../Statement/CrateQuantum.lean#L131) | The predictor is a circuit with 3q slots in 3d layers, at most 2^(ν + 1) - 2 peeks and one hash of a key or an input or check of a value in a slot, and n requests for values. | 1529 |
| [`premises`](Main.lean#L8) | [`CratePremises`](Witness/Pins.lean#L11) | The premises hold at the crate's three sets, for an attacker with one query in superposition and one request. | 1137 |
| [`probedPins`](Main.lean#L9) | [`ProbedPins`](Witness/Pins.lean#L24) | Tests and checks pass just where they should, a padded check for a share 2^-128 of the pads, and a value that was asked for does not win. | 460 |
| [`crateLands`](Proof/IdealLands.lean#L149) | [`CrateLands`](../Statement/CrateIdeal.lean#L59) | An attacker that calls the permutation is a case when it computes Ascon's, and the predictor with these calls passed on has the same chance and the counts of the ideal bound. | 1667 |
| [`crateIdeal`](Proof/IdealFigure.lean#L122) | [`CrateIdeal`](../Statement/CrateIdeal.lean#L73) | With an ideal permutation in the game, the root is √((4d + 1)(492W/2^128 + z)), where W counts requests as rounds and z is 2^-34 for 2^64 requests and 2^-55 for 2^32. | 1640 |
| [`crateRange`](Proof/IdealFigure.lean#L171) | [`CrateRange`](../Statement/CrateIdeal.lean#L82) | The premises of that figure fail from (4d + 1)q = 2^51 and 2^49 on after 2^64 requests, and from 2^83 and 2^81 on after 2^32, and they hold at half of these values for d up to 2^21, 2^19, 2^32 and 2^32 and few classical calls. | 332 |
| [`crateJoined`](Proof/Joined.lean#L80) | [`CrateJoined`](../Statement/CrateJoined.lean#L24) | For an attacker that calls Ascon's permutation, δ is at most that root, with what the permutation adds to the predictor's chance, plus 2^-127. | 1774 |
| [`testerJoined`](Proof/Joined.lean#L89) | [`TesterJoined`](../Statement/CrateJoined.lean#L30) | The advantage of a tester that calls the permutation is at most two such roots, for two named players with its counts, plus 2^-126. | 1697 |
| [`joinedPoints`](Witness/Joined.lean#L29) | [`JoinedPoints`](Witness/Joined.lean#L10) | The joined bounds give 1/2 at four points near the end of the range, and √(5·2^-53) for 2^30 queries after 2^32 requests, beside the term for the permutation. | 1821 |
| [`deep_range`](Witness/Deep.lean#L5) |  | The premise on the work for two roots needs (4d + 1)qd ≤ 2^113, so it fails for queries in sequence from d = 2^37 on. | 153 |
| [`deep_holds`](Witness/Deep.lean#L18) |  | Control: after 2^32 requests that premise holds for 2^36 queries in sequence and 2^70 classical ones. | 325 |
| [`joinedPremises`](Witness/Joined.lean#L72) | [`JoinedPremises`](Witness/Joined.lean#L64) | At the three sets an attacker and a tester with layers, a request and a challenge meet the premises, and fail smaller counts. | 1168 |
| [`quantumMeets`](Witness/Met.lean#L38) | [`QuantumMeets`](Witness/Met.lean#L31) | At the three sets on bytes, on inputs of 32 bytes, an attacker, a tester and a caller of the permutation with one query in superposition, one request or challenge and a fixed verdict meet the premises, those of the figure included. | 1210 |
| [`tables_met`](Witness/Met.lean#L48) |  | The oracles of the crate have a table of answers at each of the three sets. | 461 |
| [`crate_classes`](Witness/PinsSecond.lean#L9) |  | Pin: the classes of attackers, written out. | 1148 |
| [`watching_pins`](Witness/PinsSecond.lean#L16) |  | Pin: at a classical call the watched run lists a guess that passes, and else goes on under the host. | 65 |
| [`guess_pins`](Witness/PinsSecond.lean#L25) |  | Pin: a call of H′ at the public key is a guess until its input is opened. | 908 |
| [`back_pins`](Witness/PinsSecond.lean#L32) |  | Pin: the predictor and each branch of its inner host. | 1280 |
| [`crate_counts`](Witness/PinsSecond.lean#L42) |  | At ν = 2 the simulator is still and the predictor has its counts. | 1628 |
| [`tester_counts`](Witness/PinsSecond.lean#L52) |  | The players inside a tester keep its counts, and after 2^64 requests the premise on the work fails from (4d + 1)q = 2^51 on. | 1208 |
