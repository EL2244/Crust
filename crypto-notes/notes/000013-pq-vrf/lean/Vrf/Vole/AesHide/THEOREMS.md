# Theorems of this folder

Design or topic: The AES trees hide for an ideal cipher.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`Cipher.hides`](Main.lean#L98) | [`Hides`](../Statement/CipherHide.lean#L45) | With ideal ciphers and random oracles, proofs with AES trees can be simulated up to 2ν guesses at the offset for each query by the adversary or the verifier, a salt that was hashed before its proof, and the listed error. | 681 |
| [`hides₂`](Main.lean#L102) | [`Hides₂`](../Statement/CipherHide.lean#L65) | The same with the guesses at uniform strings among the 2ν, so that no term linear in the queries over 2^128 is left. | 689 |
| [`waryFits`](Proof/Figures.lean#L98) | [`WaryFits`](../Statement/CipherHide.lean#L70) | The wrapper that verifies each proof and watches the salts adds the verifier's calls, and does not lower the real chance. | 606 |
| [`stuck`](Proof/Stuck.lean#L168) | [`Stuck`](../Statement/CipherHide.lean#L74) | The chance that no counter serves falls exponentially with the number of counters. | 322 |
| [`crowdFigure`](Proof/Figures.lean#L106) | [`CrowdFigure`](../Statement/CipherHide.lean#L77) | Among 2^64 proofs with at most 2^10 keys each, three keys are equal with chance at most 2^-36. | 34 |
| [`keyedTrees`](Proof/Keyed.lean#L63) | [`KeyedTrees`](Statement/Keyed.lean#L27) | Against quantum queries, hidden nodes, leaves and labels as keyed calls on a secret offset differ from uniform answers by √(8νW/2^128) and small terms, where W counts each batch of calls as a round. | 177 |
| [`keyedAnswers`](Proof/Keyed.lean#L81) | [`KeyedAnswers`](Statement/Keyed.lean#L33) | The real answers of these keyed calls are the values that the prover computes. | 112 |
| [`tests`](Proof/Tests.lean#L161) | [`Tests`](Statement/Quantum.lean#L139) | The simulator for quantum queries lifts, with at most 2^(ν + 1) - 2 tests or checks and 2^ν oracle calls for each query, and only the player's own calls of the side world. | 670 |
| [`premises`](Witness/Premises.lean#L56) | [`Premises`](Statement/Meaning.lean#L16) | The premises hold at the sizes of the crate's three sets, for a small relation with a witness for each offset. | 283 |
| [`level`](Witness/Premises.lean#L82) | [`Level`](Statement/Meaning.lean#L21) | With 2^64 proofs and ν = 2 the error is 2q/2^128 and a term below 2^-35. | 333 |
| [`offsetHidden`](Witness/Pins.lean#L135) | [`OffsetHidden`](Statement/Meaning.lean#L32) | If the statement has a witness for each offset, which no VRF's statement has, a real proof leaves a uniform offset hidden up to 2ν guesses for each query. | 631 |
| [`unguessed`](Witness/Pins.lean#L198) | [`Unguessed`](Statement/Meaning.lean#L47) | With no guesses listed, three queries tell real proofs from simulated ones. | 655 |
| [`waryPins`](Witness/Pins.lean#L264) | [`WaryPins`](Statement/Meaning.lean#L51) | On one statement, the wrapper does not accept on its own if the salt is hashed after the proof, and accepts if it is hashed before. | 604 |
| [`waryExact`](Witness/Wary.lean#L65) | [`WaryExact`](Statement/Wrappers.lean#L22) | With and without the third hash, the wrapper is the attacker with each proof verified, and accepts on its own exactly when a statement got its first proof after its salt was hashed. | 374 |
| [`systemPins`](Witness/Wary.lean#L75) | [`SystemPins`](Statement/Wrappers.lean#L28) | The four systems give one proof for each statement, take the offset as the secret, and list the guesses and programmed points of the proofs made so far. | 554 |
| [`twoPins`](Witness/Wary.lean#L74) | [`TwoPins`](Statement/Wrappers.lean#L71) | The form at degree 2 differs from the plain one in the third hash and its weights alone. | 245 |
| [`guessExact`](Witness/Guesses.lean#L65) | [`GuessExact`](Statement/Wrappers.lean#L46) | A guess is right exactly when the query meets a hidden entry, or its answer is the offset plus the simulator's uniform string. | 386 |
| [`fakerPins`](Witness/Guesses.lean#L67) | [`FakerPins`](Statement/Wrappers.lean#L54) | The simulators note the verifier's labels and the keys of the salt, draw uniform plans and openings, and program the last digest alone. | 378 |
| [`lawful`](Proof/Lawful.lean#L66) | [`Lawful`](Statement/Wrappers.lean#L78) | The prover, the verifier and the simulators of the four systems keep their counts of calls and guesses. | 568 |
| [`level₂`](Witness/Premises.lean#L97) | [`Level₂`](Statement/Meaning.lean#L25) | With the uniform strings among the guesses, the error is (2q/2^128)² and a term below 2^-35. | 331 |
| [`offsetHidden₂`](Witness/Pins.lean#L146) | [`OffsetHidden₂`](Statement/Meaning.lean#L37) | If the statement has a witness for each offset, a real proof leaves a uniform offset hidden up to 2ν guesses for each query, with no further term linear in the queries. | 629 |
| [`quantumHides`](Proof/Quantum/Top.lean#L47) | [`QuantumHides`](Statement/Quantum.lean#L156) | Against quantum queries, where salts are new, real proofs with AES trees and a third hash (lean.c above degree 2) and the simulator with tests differ by a multiple of √(Wn/2^256) and small terms, and requests are not rounds. | 821 |
| [`quantumLevel`](Witness/Quantum.lean#L8) | [`QuantumLevel`](Statement/Quantum.lean#L164) | With 2^64 proofs and ν = 2 that error is √(W/2^169) and a term below 2^-35. | 334 |
| [`veilRemoved`](Proof/Quantum/Top.lean#L65) | [`Unveils`](Statement/Unveil.lean#L96) | For the same proofs, where salts may be hashed early, the gap grows by the root of 4d + 1 times the sum of the error for new salts and the chance that a named finder, run against the simulator, names an unrequested true statement; the damped finder loses 2 + ln d beside real proofs. | 1009 |
| [`finderCounts`](Proof/Quantum/UnveilCounts.lean#L156) | [`FinderCounts`](Statement/Unveil.lean#L107) | The finders keep the attacker's queries and requests, and the spy makes 2q checks in 2d layers. | 921 |
| [`finderPins`](Proof/Quantum/UnveilTop.lean#L151) | [`FinderPins`](Statement/Unveil.lean#L113) | The verdict holds just for an early salt of a statement with a witness. | 363 |
| [`quantumPremises`](Witness/QuantumPins.lean#L19) | [`QuantumPremises`](Statement/QuantumPins.lean#L30) | The premises of the quantum bound hold together at the crate's three sets, for a player with two queries and a request. | 567 |
| [`unveiled`](Witness/QuantumPins.lean#L126) | [`Unveiled`](Statement/QuantumPins.lean#L35) | Without the veil, two calls for a salt around a request tell the real world from the simulated one up to 2^-256. | 690 |
| [`untried`](Witness/QuantumPins.lean#L172) | [`Untried`](Statement/QuantumPins.lean#L39) | If all tests and checks fail, a player that knows the witness tells the worlds apart with three queries. | 712 |
| [`veilPins`](Witness/QuantumPins.lean#L33) | [`VeilPins`](Statement/QuantumPins.lean#L43) | The veil answers a call for a salt by a uniform string before the request and by the oracle after it. | 284 |
| [`quantumInhabited`](Witness/QuantumPins.lean#L15) | [`QuantumInhabited`](Statement/QuantumPins.lean#L47) | The types in the quantum statements have members. | 354 |
| [`blind`](Proof/Quantum/Offset.lean#L69) | [`Blind`](Statement/QuantumMeaning.lean#L36) | For secret uniform offsets and statements with a witness for each offset, the simulator whose tests and checks all fail differs from the real one by at most √(2νW/(2^128 - 2)). | 737 |
| [`quantumOffset`](Proof/Quantum/Offset.lean#L110) | [`QuantumOffset`](Statement/QuantumMeaning.lean#L40) | For such statements, which no VRF has, a quantum player that sees real proofs with a third hash under veiled salts names an offset with chance at most 2νW/(2^128 - 2) plus the error of the simulation. | 605 |
| [`offsetFigure`](Proof/Quantum/Offset.lean#L150) | [`OffsetFigure`](Statement/QuantumMeaning.lean#L46) | At the sizes of the crate's sets, with 2^64 proofs and ν = 2, that chance is at most 4W/(2^128 - 2) + √(W/2^169) + 2^-35. | 538 |
| [`alike`](Proof/Quantum/Padded.lean#L172) | [`Alike`](Statement/Padded.lean#L87) | For all pads and under every host, the simulator with padded checks has the law of the first one. | 686 |
| [`Padded.hides`](Proof/Quantum/Padded.lean#L177) | [`Hides`](Statement/Padded.lean#L92) | The quantum bound, for proofs with a third hash, holds for the simulator whose checks are padded by the owner's uniform pads. | 821 |
| [`counts`](Proof/Quantum/PaddedCounts.lean#L120) | [`Counts`](Statement/Padded.lean#L106) | That simulator lifts with the same counts of trials, oracle calls, calls of the side world and questions on statements. | 668 |
| [`share`](Proof/Quantum/Padded.lean#L181) | [`Share`](Statement/Padded.lean#L114) | A padded check passes for a share 2^-128 of the pads, whatever the function, the guess and the witness. | 55 |
| [`offsetsMet`](Witness/OffsetPins.lean#L29) | [`OffsetsMet`](Statement/OffsetPins.lean#L15) | At the sizes of the crate's three sets there are users with a true statement of a small relation that leaves the offset free, and for 2^50 queries in 2^50 layers and 2^64 requests the two bounds on offsets give 2^-20 and 2^-11. | 963 |
| [`offsetsWon`](Witness/OffsetPins.lean#L17) | [`OffsetsWon`](Statement/OffsetPins.lean#L23) | A player that is given the offsets names one, and a test of the owner's offset passes beside the owner and fails among the replies without offsets. | 459 |
| [`markPins`](Witness/OffsetPins.lean#L9) | [`MarkPins`](Statement/OffsetPins.lean#L31) | The marks of both simulators count what they name, on one call of each kind. | 509 |
| [`hostsSpelled`](Witness/UnveilSecond.lean#L11) |  | Pin: the mark and the guard on each kind of call, the probe on side calls, salts and requests, and the two hosts of the damped finder on salts and requests. | 278 |
| [`set_met`](Witness/Met.lean#L33) |  | A set with nine trees, 112 bits and commitments of 136 bits is in order and meets the sizes of the figures. | 303 |
| [`users_met`](Witness/Met.lean#L45) | [`Ok`](Statement/QuantumMeaning.lean#L16) | At that set one user has a true statement with a witness for each offset, beside a side world with a random bit. | 344 |
| [`players_met`](Witness/Met.lean#L54) | [`Fits`](../../Nizk/Statement.lean#L141) | Players with one query and one request or batch keep their counts, and so does an attacker with a layer of one slot. | 573 |
| [`types_met`](Witness/Met.lean#L73) |  | Each set has proofs in both forms, and at that set a simulated proof notes the verifier's labels and the pins of the finders have a case. | 624 |
| [`offsets_met`](Witness/Met.lean#L67) |  | The premises on users, sets and players of the bounds on offsets hold at once, at that set and with 2^64 requests allowed. | 368 |
| [`side_met`](Witness/Met.lean#L86) |  | At nine trees and 112 bits a player that also calls the side world keeps both counts, and tables of replies exist for each set. | 520 |
| [`wild_met`](Witness/Met.lean#L95) |  | The user's witness is handed out, one keyed call of either form is not wild for Q = ν = 1, the same call twice is wild, and a player with one such call is wild with chance zero. | 365 |
| [`checksSpelled`](Witness/UnveilSecond.lean#L24) |  | Pin: a check tells whether the statement has a witness, beside real proofs and beside the simulator. | 594 |
| [`findersSpelled`](Witness/UnveilSecond.lean#L32) |  | Pin: the spy, the seeker and the damped finder, written out. | 473 |
| [`unveilSpelled`](Witness/UnveilSecond.lean#L53) |  | Pin: the three bounds without the veil and the counts of checks, for each attacker. | 999 |
| [`repliesSpelled`](Witness/CountsSecond.lean#L14) |  | Pin: a check gives the witness just for a right value, with and without pads. | 144 |
| [`countsSpelled`](Witness/CountsSecond.lean#L23) |  | Pin: the counts of trials, oracle calls and questions of both simulators. | 726 |
| [`paddedSpelled`](Witness/CountsSecond.lean#L32) |  | Pin: the bound with padded checks, for each player. | 812 |
| [`keyedSpelled`](Witness/CountsSecond.lean#L42) |  | Pin: a test passes just for the offset, one keyed call for a node is not wild, and two equal calls are. | 25 |
| [`keyedBound`](Witness/CountsSecond.lean#L52) |  | Pin: the bound for keyed calls, for players with batches. | 170 |
| [`usersSpelled`](Witness/CountsSecond.lean#L61) |  | Pin: the bound on naming an offset for any number of users, padded checks for finders, and the wrapper's queries. | 933 |
