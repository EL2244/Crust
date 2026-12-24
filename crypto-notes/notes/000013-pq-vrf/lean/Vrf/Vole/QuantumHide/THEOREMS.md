# Theorems of this folder

Design or topic: Zero knowledge against quantum queries.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`wholeRuns`](Main.lean#L6) | [`WholeRuns`](../Statement/QuantumHide.lean#L168) | Hash trees whose salt names the statement, on a running transcript, are simulated against quantum queries within sqrt(W/N) for N seeds and smaller terms, and Q²/M more for fresh coins with a sent nonce of M values. | 707 |
| [`leanRuns`](Main.lean#L7) | [`LeanRuns`](../Statement/QuantumHide.lean#L172) | The same for correlated trees with one test a query, whether or not labels cover the commitments. | 716 |
| [`leanSalted`](Main.lean#L8) | [`LeanSalted`](../Statement/QuantumHide.lean#L179) | Correlated trees with a hashed salt or a fresh sent one, on a running transcript or with digests, for keyed or fresh coins. | 737 |
| [`wholeSalted`](Main.lean#L9) | [`WholeSalted`](../Statement/QuantumHide.lean#L184) | One hash tree with such a salt, on a running transcript or with digests. | 728 |
| [`leanDerived`](Main.lean#L10) | [`LeanDerived`](../Statement/QuantumDerived.lean#L69) | With lean.py's hashed salt and derived coins, the gap is bounded by the chance of finding a true statement that was not requested. | 762 |
| [`wholeEndRuns`](Endings.lean#L33) | [`WholeEndRuns`](../Statement/EndingsQuantumHide.lean#L51) | The bound for one hash tree on a running transcript holds for each ending: no third hash, one hash for the ground bits and the challenge, or both. | 800 |
| [`leanEndRuns`](Endings.lean#L40) | [`LeanEndRuns`](../Statement/EndingsQuantumHide.lean#L55) | The same for correlated trees. | 805 |
| [`leanEndSalted`](Endings.lean#L46) | [`LeanEndSalted`](../Statement/EndingsQuantumHide.lean#L59) | Correlated trees with any salt, on a running transcript or with digests, for each ending. | 819 |
| [`wholeEndSalted`](Endings.lean#L55) | [`WholeEndSalted`](../Statement/EndingsQuantumHide.lean#L65) | One hash tree with any salt, on a running transcript or with digests, for each ending. | 813 |
| [`leanEndDerived`](Endings.lean#L66) | [`LeanEndDerived`](../Statement/EndingsQuantumHide.lean#L76) | The bound on derived coins holds for each ending, so also for lean.py at degree 2. | 832 |
| [`endPlainHides`](Endings.lean#L17) | [`EndPlainHides`](../Statement/EndingsQuantumHide.lean#L37) | The plain ending gives the earlier game and simulators, and all endings that refuse the challenge zero have the earlier prover. | 855 |
| [`endRunStuck`](Endings.lean#L19) | [`EndRunStuck`](../Statement/EndingsQuantumHide.lean#L44) | The simulators give up with the same chance on both chains. | 452 |
| [`onceStuck`](Endings.lean#L20) | [`OnceStuck`](../Statement/EndingsQuantumHide.lean#L47) | For correlated trees with the test on one hash of 64 + b bits, 2^32 counters, 109 to 128 bits and degree at most 9, that chance is 2^-1300 at most, for each ending that refuses the challenge zero. | 350 |
| [`endKeepCalls`](Endings.lean#L88) | [`EndKeepCalls`](../Statement/EndingsQuantumHide.lean#L70) | The simulator of each ending makes at most nv hash calls for a request, on both chains. | 533 |
| [`lifts`](Main.lean#L11) | [`Lifts`](../Statement/QuantumHide.lean#L83) | The simulator keeps superposition, and makes one test a query at most and none for a request. | 361 |
| [`anewLifts`](Main.lean#L12) | [`AnewLifts`](../Statement/QuantumDerived.lean#L39) | The simulator that draws salts is counted in the same way. | 412 |
| [`leanSizes`](Main.lean#L13) | [`LeanSizes`](../Statement/QuantumHide.lean#L189) | At 128-bit offsets, nine trees or more, at most 128 turns and 256-bit salts, a list of commitments has the chance 2^-252, but for tables of chance 2^-290. | 47 |
| [`wholeSizes`](Main.lean#L28) | [`WholeSizes`](../Statement/QuantumHide.lean#L192) | For one tree with 256-bit salts and commitments a class of five seeds has the chance 2^-103. | 56 |
| [`testsPublic`](Main.lean#L18) | [`TestsPublic`](../Statement/QuantumHide.lean#L93) | If the cut determines the witness of a statement and all its witnesses have one cut, a test computes the wires and evaluates the relation; a circuit with free hints does not meet these premises. | 95 |
| [`testsOwn`](Hints.lean#L7) | [`TestsOwn`](../Statement/Tests.lean#L11) | If the cut determines the prover's witness and one cut at most gives wires that meet the relation, a test computes the wires and evaluates the relation, whatever other witnesses the statement has. | 96 |
| [`keepCalls`](Main.lean#L40) | [`KeepCalls`](../Statement/QuantumHide.lean#L195) | With digests the simulator makes at most nv hash calls for a request. | 464 |
| [`finderPlays`](Main.lean#L14) | [`FinderPlays`](../Statement/QuantumDerived.lean#L63) | The finder keeps the attacker's counts. | 232 |
| [`fine`](Witness.lean#L21) | [`Fine`](../Statement/QuantumHide.lean#L149) | The premises hold together at nine trees and 112 bits with keyed coins. | 310 |
| [`valid`](Witness.lean#L23) | [`Valid`](../Statement/QuantumHide.lean#L21) | A request is served in the instance. | 279 |
| [`lean_runs`](Witness.lean#L35) | [`QHides`](../Statement/QuantumHide.lean#L145) | The bound on a running transcript at these sizes. | 892 |
| [`lean_digests`](Witness.lean#L42) | [`QHides`](../Statement/QuantumHide.lean#L145) | The bound with a hashed salt and digests at these sizes. | 889 |
| [`stuck_le`](Witness.lean#L56) |  | No counter serves with chance 2^-1044 at most. | 508 |
| [`derived_fine`](Witness.lean#L72) | [`Exact`](../Statement/Protocol.lean#L63) | lean.py's choices meet the premises on derived coins. | 347 |
| [`keep_fake`](Witness.lean#L81) |  | The simulator sends what the classical simulator sends. | 259 |
| [`rekeyed_self`](Witness.lean#L101) |  | Under the form's own key the real prover is the protocol's prover. | 256 |
| [`offset_zero`](Witness.lean#L112) |  | With offset zero one request and no query tell the games apart, for each ending, if the forms of some products add up to zero. | 660 |
| [`offset_zero_met`](Witness.lean#L152) |  | The premises of that attack hold at the tables for nine trees and 112 bits. | 612 |
| [`hashed_first`](Witness.lean#L165) |  | An attacker that hashed a true statement before its request sees that this simulator draws the salt anew. | 622 |
| [`anewCalls`](Pins.lean#L137) | [`AnewCalls`](../Statement/QuantumPins.lean#L62) | The simulator that draws salts makes at most nv hash calls for a request, with each ending. | 430 |
| [`worldPins`](Pins.lean#L8) | [`WorldPins`](../Statement/QuantumPins.lean#L8) | Both worlds pass side calls and hash calls on, and a request runs the prover or the simulator. | 297 |
| [`gapPin`](Pins.lean#L15) | [`GapPin`](../Statement/QuantumPins.lean#L26) | The claims bound the gap of each player with one hash call a slot, or with any number where they say so. | 558 |
| [`endGapPin`](Pins.lean#L20) | [`EndGapPin`](../Statement/QuantumPins.lean#L31) | The same for the prover of each ending. | 603 |
| [`finderPins`](Pins.lean#L119) | [`FinderPins`](../Statement/QuantumPins.lean#L45) | The finder wins just when a true statement is hashed before its request, at a classical call or in a layer. | 208 |
| [`anewPins`](Pins.lean#L133) | [`AnewPins`](../Statement/QuantumPins.lean#L54) | The drawn salt answers the salt of a requested statement alone, and the other steps are those of the first simulator. | 335 |
| [`QHide.figure`](Figures.lean#L80) |  | At nine trees and 112 bits with keyed coins, on a running transcript and with digests, the gap is below 2^-13 at the work 2^100 and 2^64 requests, for each relation of degree 9 with finitely many statements and no further round. | 882 |
| [`fresh_figure`](Figures.lean#L96) |  | With fresh coins, a sent nonce of 256 bits, a hashed salt and digests, the gap is below 2^-13 at nine trees, 112 bits, the work 2^100 and 2^64 requests, for each relation of degree 9 with no further round. | 863 |
| [`fresh_cost`](Figures.lean#L109) |  | A nonce with M values costs Q²/M on a running transcript and 2Q²/M in the forms with any salt. | 11 |
| [`tree_fine`](Figures.lean#L117) | [`Fine`](../Statement/QuantumHide.lean#L159) | The premises hold together on the heap of ref.py. | 332 |
| [`whole_figure`](Figures.lean#L127) |  | There the gap is below 2^-13 too for each such relation on 840 bits, with openings of 106 seeds, on a running transcript and with digests. | 906 |
| [`many_met`](Figures.lean#L150) |  | A relation with 2^256 statements meets the premises of these figures in both forms, and any set of its statements is served. | 340 |
| [`found_pins`](Figures.lean#L178) |  | Against the simulator the finder has chance 0 after a request and for a false statement, and chance 1 if a true statement is hashed first. | 643 |
| [`derived_figure`](Figures.lean#L217) |  | With lean.py's choices at nine trees and 112 bits on each such relation, 2^50 queries in 2^20 rounds and 2^40 requests, the gap is at most 2049 sqrt(P) + 2^-57, and 2^-17 at P = 2^-58. | 923 |
| [`derived_served`](Figures.lean#L238) |  | An attacker with a request and a query meets the premises on derived coins, and the finder's term is zero. | 882 |
| [`tests_met`](Tests.lean#L23) |  | A key with a computed wire meets the premises on tests, beside a statement with two witnesses. | 280 |
| [`hints_met`](Hints.lean#L62) | [`HintsMet`](Hints.lean#L56) | A key with a hinted inverse meets the premises on the prover's own witness, in the slim proof and on one tree, where a free hint at zero gives a second witness. | 306 |
| [`untold`](Untold.lean#L120) |  | A simulator that does not answer hidden leaves loses to one request and one query. | 871 |
| [`zero_gap`](Untold.lean#L135) | [`Plays`](../Statement/QuantumHide.lean#L80) | The player against offset zero meets the counts, and under the condition of offset_zero its advantage is the gap of the claims. | 692 |
| [`least_runs`](EndingsWitness.lean#L40) | [`QHides`](../Statement/EndingsQuantumHide.lean#L18) | The bound at nine trees, 112 bits and degree 2, with one last hash of 176 bits and no third hash. | 973 |
| [`gates_valid`](EndingsWitness.lean#L31) | [`Valid`](../Statement/QuantumHide.lean#L21) | A request is served in that instance. | 294 |
| [`two_digests`](EndingsWitness.lean#L48) | [`QHides`](../Statement/EndingsQuantumHide.lean#L18) | The bound with digests and no third hash at these sizes. | 951 |
| [`two_derived`](EndingsWitness.lean#L54) |  | lean.py's choices at degree 2 meet the premises on derived coins. | 315 |
| [`one_runs`](EndingsWitness.lean#L64) |  | The bound for one tree with one hash of 137 bits. | 972 |
| [`one_stuck`](EndingsWitness.lean#L84) |  | There no counter serves with chance 2^-1300 at most. | 576 |
| [`rekeyed_at`](EndingsWitness.lean#L96) |  | Under the form's own key the real prover is the prover of the ending. | 302 |
| [`pin_running`](EndingsWitness.lean#L101) |  | The calls and messages of the two endings with one last hash on a running transcript. | 165 |
| [`pin_plan`](EndingsWitness.lean#L131) |  | On tables that hold a simulator's plan, its counter gives its challenge, and the verifier takes that challenge. | 458 |
| [`plain_misses`](EndingsWitness.lean#L135) |  | The simulator of the plain ending lacks this property where one hash gives the challenge. | 267 |
| [`cipherHides`](Cipher.lean#L9) | [`CipherHides`](../Statement/QuantumCipher.lean#L100) | One tree from an ideal cipher keyed by seed and salt is simulated within sqrt((2μ + 1) W/N) for N seeds and smaller terms. | 786 |
| [`sentHides`](Cipher.lean#L10) | [`SentHides`](../Statement/QuantumCipher.lean#L104) | The same for a short salt that is drawn and sent, as with a 128-bit cipher key. | 787 |
| [`cipherSizes`](Cipher.lean#L11) | [`CipherSizes`](../Statement/QuantumCipher.lean#L108) | At 128-bit blocks, at most 2^10 hidden blocks, μ ≤ 100, 256-bit commitments and a salt of 128 + 96 or 108 bits the load is (2μ + 1)/2^128, a clash costs 2^-107, and classes of five cost 2^-118. | 114 |
| [`wide_hides`](Cipher.lean#L110) | [`Hides`](../Statement/QuantumCipher.lean#L88) | The premises hold together on a heap of 22,528 leaves at a salt of 128 + 96 bits and μ = 2, where no counter serves with chance 2^-173 at most. | 1004 |
| [`narrow_hides`](Cipher.lean#L121) | [`Hides`](../Statement/QuantumCipher.lean#L88) | The same at a 128-bit key, a salt of 108 bits and μ = 3. | 1004 |
| [`CipherWitness.figure`](Cipher.lean#L159) |  | In these two instances the bound is below 1/7 and 1/6 at the work 2^120 and 2^64 proofs. | 600 |
| [`node_pin`](Cipher.lean#L177) |  | A node makes two encryptions under the key seed and salt. | 194 |
| [`order_needed`](Cipher.lean#L182) |  | If a triple's output is its own seed, the planted cipher is not uniform. | 16 |
| [`cipherLifts`](CipherLifts.lean#L70) | [`CipherLifts`](../Statement/CipherLifts.lean#L10) | The simulator on the cipher keeps superposition, with one call for each call of the player and 2 max(2, nb) nv calls at most for a request. | 616 |
| [`split_pin`](CipherPins.lean#L12) |  | The player reaches the side world, the hash for short salts, the cipher in both directions, the prover and each hash outside the tree. | 182 |
| [`route_pin`](CipherPins.lean#L18) |  | Nodes and leaves are encryptions under the key seed and salt, and each other call passes. | 194 |
| [`short_pin`](CipherPins.lean#L30) |  | The short salt is a hash of the statement with the sent part, or the sent part itself. | 175 |
| [`world_pin`](CipherPins.lean#L36) |  | The world draws uniform short salts, a uniform permutation for each key and uniform hashes. | 227 |
| [`remember_pin`](CipherPins.lean#L41) |  | A statement that comes again gets the first reply, and another statement gets a proof of its own. | 29 |
| [`games_le`](CipherWins.lean#L200) |  | The claim bounds the gap of the two games, written out for one user and one statement. | 780 |
| [`all_seeds`](CipherWins.lean#L210) |  | A player that tries each seed on a hidden leaf wins the game. | 783 |
| [`seedless`](CipherWins.lean#L221) |  | Without the seed in the key, one request and the calls of one leaf win. | 757 |
| [`served`](CipherWins.lean#L245) |  | In both instances a request is refused with chance 2^-104 at most, and without the seed 20 calls win but for 2^-172. | 976 |
| [`cipherEndHides`](CipherDigests.lean#L27) | [`CipherEndHides`](../Statement/CipherEndings.lean#L37) | The bound of cipherHides holds for each ending, on a running transcript with the same bound and with digests at the price that hash trees pay. | 889 |
| [`sentEndHides`](CipherDigests.lean#L29) | [`SentEndHides`](../Statement/CipherEndings.lean#L41) | The same for a short salt that is drawn and sent. | 888 |
| [`cipherPlain`](CipherDigests.lean#L26) | [`CipherPlain`](../Statement/CipherEndings.lean#L34) | With the plain ending on a running transcript the game is that of cipherHides. | 882 |
| [`one_hides`](CipherDigests.lean#L41) | [`HidesBoth`](../Statement/CipherEndings.lean#L29) | The premises hold together with one hash of 137 bits for the ground bits and the challenge, and no counter serves with chance 2^-173 at most. | 1100 |
| [`one_chains`](CipherDigests.lean#L59) |  | That tree has a running transcript, and digests of 256 bits. | 346 |
| [`digest_hides`](CipherDigests.lean#L62) |  | The premises hold together with 256-bit digests, for a hashed salt and for a sent one. | 1063 |
| [`digest_figure`](CipherDigests.lean#L81) |  | Three digests of 256 bits add less than 2^-32 at the work 2^120 and 2^64 proofs. | 2 |
| [`bound_pin`](CipherDigests.lean#L87) |  | The bound is that of cipherHides at the chance that all counters fail, and digests of four values void it. | 423 |
| [`foe_plays`](Witness/Met.lean#L25) |  | On any hashes, an attacker with one query in superposition over two points, one classical call and one request meets the counts. | 113 |
| [`side_steady`](Witness/Met.lean#L37) | [`Steady`](../../Math/Steady.lean#L12) | A random oracle from 256 bits to 256 bits is a steady side world. | 36 |
| [`tree_valid`](Witness/Met.lean#L44) | [`Valid`](../Statement/QuantumHide.lean#L21) | A request is served on the heap of 22,528 leaves. | 299 |
| [`lean_met`](Witness/Met.lean#L50) | [`Fine`](../Statement/QuantumHide.lean#L149) | The premises for correlated trees hold side by side at nine trees and 112 bits, on a running transcript, with digests and at the sizes of leanSizes. | 328 |
| [`whole_met`](Witness/Met.lean#L56) | [`Fine`](../Statement/QuantumHide.lean#L159) | The same for one tree, on the heap of 22,528 leaves. | 344 |
| [`endings_met`](Witness/Met.lean#L62) | [`Fine`](../Statement/QuantumHide.lean#L149) | The premises on endings hold at degree 2 with no third hash, with one last hash of 176 bits, and on one tree with one hash of 137 bits. | 368 |
| [`cipher_met`](Witness/Met.lean#L74) | [`Fine`](../Statement/QuantumHide.lean#L159) | The premises on cipher trees hold on the heap, for a hashed salt of 128 + 96 bits and for a sent salt of 108 bits. | 399 |
| [`lifts_met`](Witness/Met.lean#L88) |  | The premises on lifts hold at nine trees and 112 bits with digests and on the cipher heap: a simulator with its guesses and its count of calls, and a request that is served. | 725 |
| [`games_met`](Witness/Met.lean#L105) | [`Steady`](../../Math/Steady.lean#L12) | A steady side world, a request that is served and a player with a query in superposition stand side by side for correlated trees, at degree 2, for one hash of 137 bits and on the cipher. | 744 |
| [`classesSpelled`](Witness/CountsSecond.lean#L11) | [`Valid`](../Statement/QuantumHide.lean#L21) | Pin: the classes of witnesses and of players. | 149 |
| [`liftsSpelled`](Witness/CountsSecond.lean#L16) |  | Pin: the simulator's counts of tests, questions and hashes. | 343 |
| [`anewSpelled`](Witness/CountsSecond.lean#L25) |  | Pin: the same for the simulator that draws salts. | 405 |
| [`finderSpelled`](Witness/CountsSecond.lean#L36) | [`Plays`](../Statement/QuantumHide.lean#L80) | Pin: the finder has the attacker's counts. | 226 |
| [`derivedSpelled`](Witness/CountsSecond.lean#L43) |  | Pin: the bound on derived coins, for each ending. | 817 |
| [`cipherSpelled`](Witness/CountsSecond.lean#L59) |  | Pin: what a claim on the cipher gives for an ending: the two games and the bound on their gap. | 757 |
| [`routeSpelled`](Witness/CountsSecond.lean#L73) | [`Counted`](../../Qrom/Statement/Counted.lean#L22) | Pin: the calls of the simulator on the cipher. | 544 |
| [`saltedSpelled`](Witness/CountsSecond.lean#L81) |  | Pin: the bounds with any salt, for each ending, on both chains. | 987 |
| [`onceStuckHigh`](EndingsDegree.lean#L7) | [`OnceStuckHigh`](../Statement/EndingsDegree.lean#L7) | For correlated trees with the test on one hash of 64 + b bits, 2^32 counters, 110 to 128 bits and degree at most 15, the simulator gives up with chance 2^-1300 at most, for each ending that refuses the challenge zero. | 350 |
| [`figure_any`](FiguresAny.lean#L23) |  | With keyed coins and the stated sizes of offset, key, salt and digests, the gap is at most 2^-13 at the work 2^100 and 2^64 requests, on a running transcript and with digests, from nine trees on, at 109 to 128 bits with the test of lean.py at degree at most 9, for each relation with no further round. | 720 |
| [`any_met`](FiguresAny.lean#L88) | [`Sized`](FiguresAny.lean#L10) | The premises of figure_any and derived_any hold at nine trees and 112 bits with statements of 1,024 bits. | 364 |
| [`derived_any`](FiguresAny.lean#L42) |  | With derived coins and a hashed salt at the sizes of figure_any, the gap is at most 2049 sqrt(P) + 2^-57 at the counts of derived_figure, and 2^-17 at P = 2^-58. | 759 |
