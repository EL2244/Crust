# Theorems of this folder

Design or topic: Ascon ring VRF.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`collLeCom`](Proof/ComColl.lean#L40) | [`CollLeCom`](Statement/Function.lean#L72) | A collision in the key beats every labeller, through a named program. | 79 |
| [`few`](Proof/AnyKeyUnique.lean#L111) | [`Few`](Statement/AnyKey.lean#L171) | Theorem 1, part 1, by count: more accepted values on one input than listed keys has chance at most the extraction error, the chance of a stray path and the collision advantage of named programs. | 316 |
| [`unique`](Proof/AnyKeyUnique.lean#L104) | [`Unique`](Statement/AnyKey.lean#L167) | Theorem 1, part 1: an accepted value other than that of a listed key's label has chance at most the extraction error, the chance of a stray path and the committing advantage of named programs. | 318 |
| [`unbiased`](Proof/AnyKeyCounts.lean#L83) | [`Unbiased`](Statement/AnyKey.lean#L176) | Theorem 1, part 2: for every goal on tries, shown keys, coins and outputs, an owner does no better than the named player of the trial game, who makes one try for each call of the outer hash, up to the errors of part 1. | 372 |
| [`trialHits`](Proof/TrialHits.lean#L54) | [`TrialHits`](Statement/AnyKey.lean#L53) | In the trial game some tried key hits j target sets of density p with chance at most q p^j. | 76 |
| [`trialFresh`](Proof/TrialHits.lean#L104) | [`TrialFresh`](Statement/AnyKey.lean#L57) | In the trial game the values of distinct keys on an untried input are uniform and independent. | 60 |
| [`trialSteers`](Proof/TrialSteers.lean#L152) | [`TrialSteers`](Statement/AnyKey.lean#L62) | In the trial game c keys shown before a coin names an untried input reach a set of density p with chance at most c p. | 76 |
| [`ownerHits`](Proof/AnyKeyCounts.lean#L109) | [`OwnerHits`](Statement/Counts.lean#L38) | An owner's key, in rings that list it alone, hits j target sets with chance at most (q + n) p^j plus the errors. | 345 |
| [`ownerSteers`](Proof/AnyKeyCounts.lean#L117) | [`OwnerSteers`](Statement/Counts.lean#L44) | An owner's d keys, shown before the input is named and counting all keys of its rings, reach a set of density p with chance at most d p plus the errors. | 349 |
| [`anyKeyCounts`](Proof/AnyKeyCounts.lean#L86) | [`AnyKeyCounts`](Statement/Counts.lean#L29) | The calls of the four reductions of parts 1 and 2. | 268 |
| [`secret`](Proof/HonestSecret.lean#L92) | [`Secret`](Statement/Honest.lean#L145) | Theorem 1, part 3: the real world and the world of uniform values and simulated proofs differ by the hiding error, the weak-PRF advantage of a named program and U &#124;K&#124; / &#124;V&#124;, in each direction. | 314 |
| [`unforgeable`](Proof/HonestForge.lean#L147) | [`Unforgeable`](Statement/Honest.lean#L150) | Theorem 1, part 4: forging for an honest ring or framing a member is bounded by the errors of hiding, extraction, stray paths, collisions and the weak PRF, with (q + 2)^2 / (2 &#124;Y&#124;) and U &#124;K&#124; / &#124;V&#124;. | 402 |
| [`secretCounts`](Proof/HonestCounts.lean#L128) | [`SecretCounts`](Statement/CountsHonest.lean#L41) | The calls of the reductions of part 3. | 267 |
| [`forgeCounts`](Proof/HonestCounts.lean#L134) | [`ForgeCounts`](Statement/CountsHonest.lean#L47) | The calls of the reductions of part 4. | 334 |
| [`secretBound`](Proof/HonestCounts.lean#L144) | [`SecretBound`](Statement/CountsHonest.lean#L71) | Part 3 for a proof system that hides at a given error. | 318 |
| [`forgeBound`](Proof/HonestCounts.lean#L151) | [`ForgeBound`](Statement/CountsHonest.lean#L76) | Part 4 for a proof system that hides and extracts at given errors. | 409 |
| [`blinds`](Proof/SharedBlinds.lean#L69) | [`Blinds`](Statement/Shared.lean#L160) | Part 3 in the shared game: members are random functions and proofs are made without knowing who proves, at three further terms. | 489 |
| [`selectorExact`](Proof/Selector.lean#L68) | [`SelectorExact`](Statement/Circuit.lean#L29) | On bits the selector's constraints hold exactly for the selectors of places, and the table polynomial gives the entry there. | 17 |
| [`circuitExact`](Proof/Circuit.lean#L127) | [`CircuitExact`](Statement/Circuit.lean#L99) | A point meets the constraints of the circuit exactly if it is the honest witness of a listed key with the stated value. | 197 |
| [`circuitDegree`](Proof/Degree.lean#L140) | [`CircuitDegree`](Statement/Circuit.lean#L104) | The constraints of the circuit have degree 9. | 123 |
| [`mapsFit`](Proof/Maps.lean#L22) | [`MapsFit`](Statement/Maps.lean#L14) | The map in is injective on 160 bits, the map out has a kernel of 2^32 keys, and F is the mode on Ascon's permutation. | 119 |
| [`idealCom`](Proof/Com.lean#L117) | [`IdealCom`](Statement/Ascon.lean#L43) | For an ideal permutation of any group of blocks, the table labeller fails with chance at most 2 q^2 &#124;ker out&#124; / &#124;B&#124;. | 112 |
| [`idealComAscon`](Proof/Com.lean#L138) | [`IdealComAscon`](Statement/Ascon.lean#L50) | At the page's sizes this is q^2 / 2^287. | 111 |
| [`idealComAny`](Proof/ComAny.lean#L106) | [`IdealComAny`](Statement/Ascon.lean#L58) | The labeller that names any fitting key adds 2 n &#124;K&#124; / &#124;B&#124; for n listed keys. | 109 |
| [`idealComAnyAscon`](Proof/ComAny.lean#L133) | [`IdealComAnyAscon`](Statement/Ascon.lean#L66) | At the page's sizes this is q^2 / 2^287 + n / 2^159. | 107 |
| [`idealPrf`](Proof/Prf.lean#L58) | [`IdealPrf`](Statement/Ascon.lean#L73) | For an ideal permutation the mode is a weak PRF under U keys, at the five terms of the page. | 92 |
| [`idealPrfAscon`](Proof/Prf.lean#L93) | [`IdealPrfAscon`](Statement/Ascon.lean#L81) | At the page's sizes this is 3q / 2^128 for 2^29 keys and 4q / 2^128 for 2^30. | 91 |
| [`tableExact`](Proof/Tree/Table.lean#L14) | [`TableExact`](Statement/Tree.lean#L18) | No unlisted key has a place in a table. | 48 |
| [`paths`](Proof/Tree/Paths.lean#L8) | [`Paths`](Statement/Paths.lean#L15) | Each listed key has a place in a table. | 43 |
| [`asconExtracts`](Proof/Instance.lean#L74) | [`AsconExtracts`](Statement/Instance.lean#L107) | Lemma 2: extraction beside simulated proofs fails with chance at most 3N / 2^128 + 7N^2 / 2^256. | 876 |
| [`asconAnyKey`](Proof/Headline.lean#L26) | [`AsconAnyKey`](Statement/Headline.lean#L15) | Parts 1 and 2 for the Ascon ring VRF, with the extraction error put in. | 1167 |
| [`outnumbered`](Proof/HonestBeside.lean#L171) | [`Outnumbered`](Statement/Beside.lean#L69) | Beside honest members, accepted proofs of new statements on one input have no more values than their rings list dishonest keys, up to the errors of part 4. | 388 |
| [`correct`](Proof/HonestBeside.lean#L197) | [`Correct`](Statement/Beside.lean#L66) | A served request gives a proof that verifies, but for the proof system's error of completeness. | 205 |
| [`crowdCounts`](Proof/BesideCounts.lean#L39) | [`CrowdCounts`](Statement/CountsHonest.lean#L56) | The calls of the reductions for dishonest keys beside honest members. | 330 |
| [`gapCounts`](Proof/BesideCounts.lean#L56) | [`GapCounts`](Statement/CountsHonest.lean#L65) | The calls of the reduction for correctness. | 248 |
| [`sharedUnique`](Proof/SharedUnique.lean#L133) | [`SharedUnique`](Statement/Shared.lean#L192) | Part 1 in the shared games wrong and exceeds. | 395 |
| [`sharedForge`](Proof/SharedForge.lean#L236) | [`SharedForge`](Statement/Shared.lean#L200) | Part 4 in the shared games forges and frames. | 562 |
| [`sharedCorrect`](Proof/SharedForge.lean#L243) | [`SharedCorrect`](Statement/Shared.lean#L210) | Correctness in the shared game gaps, for lists that are rings. | 336 |
| [`sharedCounts`](Proof/SharedCounts.lean#L110) | [`SharedCounts`](Statement/Shared.lean#L168) | The calls of the reductions from the shared games to parts 3 and 4. | 286 |
| [`playedCounts`](Proof/SharedCounts.lean#L74) | [`PlayedCounts`](Statement/Shared.lean#L179) | The calls of the reduction from the shared games to part 1. | 342 |
| [`named`](Proof/Paths/Listed.lean#L22) | [`Named`](Statement/Listed.lean#L24) | Tables name their rings by lists of keys. | 52 |
| [`reductionsProper`](Proof/HashedProper.lean#L143) | [`ReductionsProper`](Statement/Hashed.lean#L31) | The reductions of Theorem 1 use only statements with the true hashed points. | 289 |
| [`codedExtracts`](Proof/Hashed.lean#L111) | [`CodedExtracts`](Statement/Hashed.lean#L80) | Lemma 2 for the code's hashes, which cover a digest of the ring and digests of the commitments: one more N^2 / 2^256. | 1087 |
| [`codedAnyKey`](Proof/Hashed.lean#L123) | [`CodedAnyKey`](Statement/Hashed.lean#L92) | Parts 1 and 2 for the Ascon ring VRF with the code's hashes. | 1260 |
| [`asconHides`](Proof/Final.lean#L8) | [`AsconHides`](Statement/Instance.lean#L111) | Lemma 1: for up to 2^94 proofs the error is at most 5(q + n) / 2^128 + 4N^2 / 2^256, beside four guesses a query and the chance that no counter serves. | 920 |
| [`asconHonest`](Proof/Final.lean#L9) | [`AsconHonest`](Statement/Headline.lean#L22) | Parts 3 and 4 for the Ascon ring VRF, with the proof system's errors put in. | 1144 |
| [`codedHides`](Proof/Final.lean#L10) | [`CodedHides`](Statement/Hashed.lean#L85) | Lemma 1 for the code's hashes: 2N^2 / 2^256 more. | 1128 |
| [`codedHonest`](Proof/Final.lean#L11) | [`CodedHonest`](Statement/Hashed.lean#L98) | Parts 3 and 4 for the Ascon ring VRF with the code's hashes. | 1239 |
| [`shortShare`](Proof/Stuck.lean#L23) | [`ShortShare`](Statement/Stuck.lean#L8) | In the code's seed tree a stated share of challenges opens with at most 106 seeds. | 203 |
| [`twins`](Proof/SharedTwins.lean#L39) | [`Twins`](Statement/SharedAscon.lean#L20) | Two lists never have one root in a table, and the reductions name one list a request. | 269 |
| [`asconComplete`](Proof/SharedComplete.lean#L122) | [`AsconComplete`](Statement/SharedAscon.lean#L30) | In both layouts of the hashes an honest proof fails only if no counter is valid. | 925 |
| [`blindStill`](Proof/SharedTwins.lean#L47) | [`BlindStill`](Statement/SharedAscon.lean#L33) | The simulator of the shared game answers each oracle call from at most one value, with no draw and no trace. | 245 |
| [`codedShared`](Proof/SharedAscon.lean#L68) | [`CodedShared`](Statement/SharedAscon.lean#L57) | The Ascon ring VRF with the code's hashes in the six shared games, with all errors put in but the assumptions on Ascon's mode. | 1602 |
| [`codedCalls`](Proof/SharedAscon.lean#L69) | [`CodedCalls`](Statement/SharedAscon.lean#L77) | The calls of the programs at which these assumptions are used. | 1362 |
| [`sound_toy`](Witness/AnyKey.lean#L40) | [`Costs`](Statement/Counts.lean#L9) | Witness: in a toy scheme all error terms vanish, an honest proof is accepted, false ones are refused, and an honest owner meets the bound on hits. | 359 |
| [`lax_toy`](Witness/AnyKey.lean#L60) |  | Control: a verifier that accepts all loses the games of parts 1 and 2. | 280 |
| [`loose_toy`](Witness/AnyKey.lean#L71) |  | Control: a ring in which unlisted keys have paths loses them. | 345 |
| [`shared_toy`](Witness/AnyKey.lean#L84) |  | Control: a public key that does not commit loses them under every labeller. | 327 |
| [`deaf_toy`](Witness/AnyKey.lean#L101) |  | Control: one value that serves two public keys ties their outputs, which the named player cannot do fairly. | 343 |
| [`reductions_win`](Witness/AnyKey.lean#L123) |  | Control: the named reductions win on the broken schemes. | 339 |
| [`owner_pins`](Witness/AnyKey.lean#L144) |  | Pins for the owner's games and budget. | 264 |
| [`hits_pins`](Witness/AnyKeyTrial.lean#L57) |  | Pins for the trial game on fixed inputs. | 84 |
| [`steers_pins`](Witness/AnyKeyTrial.lean#L66) |  | Pins for the trial game on a late input. | 83 |
| [`guess_wins`](Witness/Com.lean#L26) |  | A guess wins the committing game with chance one over the number of blocks. | 97 |
| [`in_zero_loses`](Witness/Com.lean#L49) |  | Control: with no key at the input the mode does not commit. | 98 |
| [`out_zero_loses`](Witness/Com.lean#L63) |  | Control: with no key at the output the table labeller fails for sure. | 98 |
| [`ignored_bit_loses`](Witness/Com.lean#L71) |  | Control: a value that ignores some key bits beats every labeller. | 95 |
| [`invert_wins`](Witness/Prf.lean#L27) |  | Control: with no key at the output one inverse call breaks the weak PRF. | 81 |
| [`key_guess_wins`](Witness/Prf.lean#L51) |  | One guess at the key has a positive advantage against the true mode. | 79 |
| [`short_loses`](Witness/Short.lean#L20) |  | Control: with fewer values than keys three calls beat every labeller. | 87 |
| [`presets`](Witness/Presets.lean#L6) | [`Exact`](../Vole/Statement/Protocol.lean#L63) | The tables of the residue masks are exact at the fast preset and at the larger seed tree. | 204 |
| [`sound_pair`](Witness/Honest.lean#L115) |  | Witness: the premises of parts 3 and 4 hold together, honest requests verify, and replays do not win. | 408 |
| [`naming_loses`](Witness/Honest.lean#L62) |  | Control: proofs that name the member lose part 3 against every simulator. | 268 |
| [`replay_loses`](Witness/Honest.lean#L134) |  | Control: a verifier that ignores the message, or accepts all, loses part 4. | 233 |
| [`opening_needed`](Witness/Honest.lean#L139) |  | Control: the term U &#124;K&#124; / &#124;V&#124; is needed. | 434 |
| [`blame_wins`](Witness/Honest.lean#L79) |  | Pin for framing. | 226 |
| [`crowd_wins`](Witness/Honest.lean#L89) |  | Pin for dishonest keys beside honest members. | 219 |
| [`naming_delta`](Witness/Shared.lean#L34) |  | Control: proofs that name the member are told from the simulator's in the shared game. | 362 |
| [`replays_eq`](Witness/Shared.lean#L55) |  | Control: a verifier that ignores the message loses forges. | 310 |
| [`gaps_eq`](Witness/Shared.lean#L66) |  | An honest proof verifies with the member's output in the shared game. | 299 |
| [`empty_ring`](Witness/Shared.lean#L72) |  | Control: a verifier that accepts all loses wrong and exceeds. | 262 |
| [`coded_listed`](Witness/SharedAscon.lean#L9) |  | The lists, the true output and the default forgery of the headline exist. | 992 |
| [`not_still_zero`](Witness/SharedAscon.lean#L28) | [`Still`](../Core/Statement/Ring.lean#L92) | Pin: the simulator does call the outer hash. | 242 |
| [`echo_fits`](Witness/Pins.lean#L19) | [`Fits`](Statement/CountsHonest.lean#L30) | Pin for the budget of dishonest keys beside honest members. | 160 |
| [`echo_wins`](Witness/Pins.lean#L24) |  | Pin: a replay under another message counts against a verifier that ignores the message, and a replay of the statement does not. | 223 |
| [`surplus_part`](Witness/Pins.lean#L43) |  | Pin: a surplus among some of the accepted proofs counts. | 227 |
| [`names_pin`](Witness/Pins.lean#L51) |  | Pin: one key under two names is unfair in the trial game. | 70 |
| [`vectorF`](Witness/Vector.lean#L7) |  | The function gives the public key of member 0 in the crate's test vectors. | 88 |
| [`presets_pin`](Witness/PinsA.lean#L8) |  | Pin: a frame has its set's numbers. | 235 |
| [`calls_pin`](Witness/PinsA.lean#L13) |  | Pin: the code makes eight calls for R and for chi. | 329 |
| [`recut_pin`](Witness/PinsB.lean#L9) |  | Pin: the verifier on the code's calls accepts what the model's accepts, with the true tag and no other. | 116 |
| [`plays_pin`](Witness/PinsB.lean#L16) |  | Pin for the budget of players in the shared games. | 201 |
| [`owns_pin`](Witness/PinsB.lean#L27) |  | Pin for the budget of owners in the shared games. | 166 |
| [`tag_pin`](Witness/PinsC.lean#L8) |  | Pin: the tag of a proof is the answer at the grinding hash. | 980 |
| [`recutAnyKey`](Proof/BlocksOwner.lean#L165) | [`RecutAnyKey`](Statement/Blocks.lean#L96) | An owner on hashes that are cut and joined in another way, with a tag in each proof, does no better than on the model, where its hash calls count twice. | 288 |
| [`recutHonest`](Proof/BlocksHonest.lean#L202) | [`RecutHonest`](Statement/Blocks.lean#L105) | The same for attackers and forgers beside honest members. | 295 |
| [`goalsGrow`](Proof/Called.lean#L67) | [`GoalsGrow`](Statement/Called.lean#L61) | The two goals of part 2 are not spoilt by more outputs. | 22 |
| [`calledAnyKey`](Proof/Called.lean#L70) | [`CalledAnyKey`](Statement/Called.lean#L64) | Parts 1 and 2 for the Ascon ring VRF on the code's hash calls. | 1346 |
| [`calledHonest`](Proof/Called.lean#L87) | [`CalledHonest`](Statement/Called.lean#L71) | Parts 3 and 4 for the Ascon ring VRF on the code's hash calls. | 1338 |
| [`lanes_exist`](Witness/Hashed.lean#L8) |  | Commitments can be dealt to eight lanes. | 44 |
| [`outputs_exist`](Witness/Hashed.lean#L10) |  | Outputs of the code's calls can be cut into the model's answers. | 337 |
| [`ground_code`](Witness/Hashed.lean#L17) |  | The repeated bits of a proof are those of the byte verifier. | 695 |
| [`improper_check`](Witness/Hashed.lean#L22) | [`ProperTrier`](Statement/Hashed.lean#L24) | A check with other points than the true ones is not proper. | 104 |
| [`table_outsider`](Witness/Paths.lean#L22) |  | Control: without the one-hot checks the table admits the sum of three listed keys. | 182 |
| [`two_names`](Witness/SharedAscon.lean#L19) | [`OneName`](Statement/SharedAscon.lean#L18) | Control: a rule that gives a ring two names gives two lists one root. | 50 |
| [`small`](Witness/Code.lean#L23) | [`Small`](Statement/Instance.lean#L96) | The parameters of the C and Rust code meet the premise of Lemmas 1 and 2. | 252 |
| [`orderPins`](Proof/PresetsCode.lean#L22) | [`OrderPins`](Statement/Presets.lean#L48) | Pin: the tree for groups of any depths is the code's at eleven groups. | 239 |
| [`codeStall`](Proof/PresetsCode.lean#L35) | [`CodeStall`](Statement/Presets.lean#L50) | For the code's parameters a verification counts as 90,752 calls, and the prover gives up with chance at most 2^-744 after any number of calls. | 689 |
| [`proofBytes`](Proof/PresetsCode.lean#L48) | [`ProofBytes`](Statement/Presets.lean#L53) | The layout of ref.py gives 4,428 bytes. | 471 |
| [`figuresSmall`](Proof/FiguresCode.lean#L14) | [`FiguresSmall`](Statement/Figures.lean#L14) | The terms of the proof system are below 2^-11 for 2^100 calls and 2^94 proofs, and below 2^-41 for 2^80 and 2^64. | 5 |
| [`codeFigures`](Proof/FiguresCode.lean#L93) | [`CodeFigures`](Statement/Figures.lean#L65) | Theorem 1 for the 4,428 B proof in numbers: in the model, on the code's calls, and in the six shared games. | 2041 |
| [`figure_pins`](Witness/Figures.lean#L6) |  | Pins for the figures. | 2 |
| [`recutComplete`](Proof/BlocksComplete.lean#L28) | [`RecutComplete`](Statement/Blocks.lean#L114) | On hashes that are cut and joined in another way an honest proof fails no more often than on the model after twice the hash calls. | 189 |
| [`calledComplete`](Proof/CalledComplete.lean#L6) | [`CalledComplete`](Statement/Called.lean#L83) | On the code's hash calls an honest proof fails only if no counter is valid. | 1100 |
| [`recutCrowd`](Proof/Crowd.lean#L21) | [`RecutCrowd`](Statement/Crowd.lean#L14) | On hashes that are cut and joined in another way dishonest keys beside honest members do no better than on the model, where hash calls count twice. | 282 |
| [`codedCrowd`](Proof/Crowd.lean#L55) | [`CodedCrowd`](Statement/Crowd.lean#L21) | Dishonest keys beside honest members, for the Ascon ring VRF with the code's hashes. | 1215 |
| [`calledCrowd`](Proof/Crowd.lean#L73) | [`CalledCrowd`](Statement/Crowd.lean#L28) | The same for the 4,428 B proof on the code's calls, in numbers. | 1490 |
| [`called_level`](Witness/CodeLevel.lean#L13) |  | At 2^80 calls and 2^64 proofs the proof system's terms are below 2^-41 in each part of Theorem 1 on the code's calls. | 1743 |
| [`shared_level`](Witness/CodeLevel.lean#L36) |  | The same in the six shared games with the code's two long hashes. | 1745 |
| [`mode_level`](Witness/CodeLevel.lean#L61) |  | The bounds for an ideal permutation hold at the scheme's own maps. | 159 |
| [`setup_pin`](Witness/CodePins.lean#L9) |  | Pin: the code has the parameters whose bytes are counted, and spare places repeat the last key. | 446 |
| [`layout_pin`](Witness/CodePins.lean#L15) |  | Pin: what the inner hash reads, and one call gives the work and the challenge. | 333 |
| [`ground_pin`](Witness/CodePins.lean#L20) |  | Pin: on all tables and for a well-formed opening the repeated bits are the answer at the grinding hash. | 500 |
| [`forms_pin`](Witness/CodePins.lean#L26) |  | Pin: the scheme in the model, with the code's hashes and on the code's calls has random oracles, the first two run the named proof systems, and the function is Ascon at the hashed point. | 1038 |
| [`recuts_pin`](Witness/CodePins.lean#L42) |  | Pin: the reductions from the code's calls to the model run the attacker once, pass its calls on, and only drop tags from its result. | 211 |
| [`errors_pin`](Witness/CodePins.lean#L32) |  | Pins for the terms of the errors. | 67 |
| [`counted_pin`](Witness/CodePins.lean#L36) |  | Pin: which calls count against an ideal permutation. | 27 |
| [`vrf_pins`](Witness/Wrappers.lean#L12) |  | Pins for key generation, evaluation and verification of the ring VRF in the shared games. | 142 |
| [`hashes_pin`](Witness/Wrappers.lean#L26) |  | Pin: the outer hash is a random oracle with uniform answers, beside the proof system's. | 108 |
| [`toy_run`](Witness/Wrappers.lean#L30) |  | In the toy scheme a member's proof verifies with the member's output. | 187 |
| [`tables_read`](Witness/Wrappers.lean#L47) |  | Pin: the table's circuit reads key and place off the wires, on true and on false statements. | 325 |
| [`attacker_pin`](Witness/Wrappers.lean#L62) |  | Pin for the budget of attackers beside honest members. | 96 |
| [`forger_pin`](Witness/Wrappers.lean#L73) |  | Pin for the budget of forgers. | 107 |
| [`crowd_pin`](Witness/Wrappers.lean#L87) |  | Pin for all counts in the budget of dishonest keys beside honest members. | 107 |
| [`owner_pin`](Witness/Wrappers.lean#L103) |  | Pin for the owner's calls of the public oracles and of the proof system's hashes. | 100 |
| [`coll_pin`](Witness/WrappersGames.lean#L11) |  | Pin: a collision in the key needs two keys with one value. | 33 |
| [`com_pin`](Witness/WrappersGames.lean#L21) |  | Pin: the labeller sees all earlier calls, a pair keeps its first label, and only presented pairs count. | 61 |
| [`member_pin`](Witness/GamePins.lean#L12) |  | Pin: for routines without calls, every member answers with its value, and serves a request exactly if the path shows its key, in both worlds. | 137 |
| [`gap_pin`](Witness/GamePins.lean#L22) |  | Pin: for a fixed verdict, a served request is a gap if the proof is missing or refused. | 113 |
| [`ring_pin`](Witness/GamePins.lean#L34) |  | Pin: after one request, a forgery for a ring is new exactly if its statement was not served and all its keys are honest. | 148 |
| [`frame_pin`](Witness/GamePins.lean#L43) | [`Leaves`](../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L29) | Pin: where all outputs are equal, a frame may name any member and input, and counts beside served proofs of other statements. | 153 |
| [`fresher_pin`](Witness/GamePins.lean#L50) |  | Pin: beside honest members, a proof is dropped only if its very statement was served. | 140 |
| [`goal_pins`](Witness/GamePins.lean#L61) |  | Pins for the goals on two inputs, after a later coin, and on rings of two entries. | 246 |
| [`firstOr_pin`](Witness/GamePins.lean#L70) |  | Pin for the budget that counts the hash of labels and the requests. | 2 |
| [`ascon_premises`](Witness/Prf.lean#L80) |  | Witness: the sizes in the bounds for an ideal permutation hold together. | 2 |
| [`invert_wins_ascon`](Witness/Prf.lean#L72) |  | Control: at these sizes a mode with no key at the output loses with advantage 1 - 2^-160. | 81 |
| [`invert_calls`](Witness/Prf.lean#L20) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Prog.lean#L38) | That attacker makes at most three calls. | 45 |
| [`guess_calls`](Witness/Prf.lean#L23) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Prog.lean#L38) | So does the guess at the key. | 44 |
| [`guess_budget`](Witness/Com.lean#L22) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Prog.lean#L38) | The guess in the committing game presents one pair and lists one key. | 48 |
| [`forwards_budget`](Witness/Com.lean#L45) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Prog.lean#L38) | The attacker on a mode with no key at the input makes at most three calls. | 51 |
| [`backwards_budget`](Witness/Com.lean#L59) | [`Calls`](../../../../000001-threshold-ml-dsa/lean/Common/Prog.lean#L38) | So does the one on a mode with no key at the output. | 50 |
| [`ignored_bit_exists`](Witness/Com.lean#L78) |  | Maps that ignore a key bit exist. | 0 |
| [`owner_reductions`](Witness/ReductionPins.lean#L9) |  | Pin: the reductions of parts 1 and 2 name only what the extractor gave. | 215 |
| [`prf_reductions`](Witness/ReductionPins.lean#L17) |  | Pin: the distinguishers accept only if the attacker does, or if an extracted key or a listed guess opens a public key. | 256 |
| [`forge_reductions`](Witness/ReductionPins.lean#L26) |  | Pin: the finders of part 4 name the extracted path or key, and nothing in the other cases. | 263 |
| [`check_pins`](Witness/RunPins.lean#L9) |  | Pin: a check learns the verdict and the extractor's witness, and the simulated world passes calls on. | 167 |
| [`extracted_pin`](Witness/RunPins.lean#L18) |  | Pin: the owner's run answers the outer hash from a table of its own, presents each pair and key, and checks each proof. | 155 |
| [`shadow_pin`](Witness/RunPins.lean#L29) |  | Pin: in the simulated world the members pass calls on, ask for values, and simulate a proof only for a path that opens. | 126 |
| [`zkR_pin`](Witness/RunPins.lean#L37) |  | Pin: the reduction to hiding plays the members with keys of its own, and gives the attacker's verdict. | 123 |
| [`opening_pin`](Witness/RunPins.lean#L50) |  | Pin: the runs of part 4 check the attacker's own proofs, and the judge gives the verifier's verdict on a new claim. | 218 |
| [`relay_pin`](Witness/RunPins.lean#L65) |  | Pin: the members of Theorem 1 answer each request of the shared game. | 207 |
| [`shared_reductions`](Witness/RunPins.lean#L75) |  | Pin: the reductions from the shared games hand on the attacker's verdict or claims, and nothing else. | 258 |
| [`played_reductions`](Witness/RunPins.lean#L85) |  | Pin: the finders that play the real game name lists that the attacker used, and keys of members. | 234 |
| [`judge_terms`](Witness/RunPins.lean#L94) |  | Pin: the log of served statements, the count of values beside honest members, and the sums of errors. | 393 |
| [`prf_stray`](Witness/RunPins.lean#L110) |  | Pin: the games of the weak PRF and of stray paths, on all programs. | 65 |
| [`lookup_pin`](Witness/HostPins.lean#L8) |  | Pin: a table answers an old call as before, and a new one with a uniform value. | 19 |
| [`back_pin`](Witness/HostPins.lean#L12) |  | Pin: a call of the code is answered from the model's block and a spare part, and a member's proof only gains its tag. | 153 |
| [`code_met`](Witness/Met.lean#L95) | [`Small`](Statement/Instance.lean#L96) | Witness: for the 4,428 B proof on bytes, in the model, with the code's hashes and on the code's calls, all premises hold together with players that use each kind of call, on rings that repeat one member's key. | 1749 |
| [`events_met`](Witness/Met.lean#L133) |  | A statement of the 4,428 B proof can have other points than the true ones, and both goals of part 2 can be reached on bits. | 1198 |
| [`members_met`](Witness/Met.lean#L141) |  | Witness: points and answers exist at the code's parameters. | 590 |
| [`functions_met`](Witness/Met.lean#L147) |  | Witness: at the page's sizes the premises on Ascon's mode hold together with attackers that call the oracles. | 79 |
| [`request_met`](Witness/Met.lean#L162) |  | Witness: the premises on correctness hold for the 4,428 B proof, with an attacker that asks for proofs on the ring of all 1,024 members. | 1168 |
| [`read_met`](Witness/MetRest.lean#L8) |  | Witness: each block of the code's hashes has an answer, and the block of a counter has two with different bits of work. | 539 |
| [`lands_met`](Witness/MetRest.lean#L14) |  | Witness: in both suites, at the table for 1,024 keys, a player with one quantum query and one request lands in the game of the mode at Ascon's permutation. | 1683 |

## Cipher

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`aesSound`](Cipher/MainSound.lean#L5) | [`AesSound`](Cipher/Statement/Sound.lean#L22) | With ideal AES-128 and AES-256 the proof is sound against quantum queries to hashes and ciphers at W/2^127 plus two chains of 13 digests, at 1/2^130 and 3/2^128. | 1231 |
| [`aesSoundClassical`](Cipher/MainSound.lean#L6) | [`AesSoundClassical`](Cipher/Statement/Sound.lean#L26) | For N classical calls the bound is 6N/2^128 + 3N^2/2^256, beside any side world. | 1156 |
| [`aesSimSound`](Cipher/MainSound.lean#L7) | [`AesSimSound`](Cipher/Statement/Sound.lean#L30) | Beside n simulated proofs a false new statement is accepted with at most that error plus W^2/2^256. | 1370 |
| [`codeBinds`](Cipher/MainSound.lean#L8) | [`CodeBinds`](Cipher/Statement/Sound.lean#L34) | The code's parameters and suite meet the premises for each length of the fresh salt, with fewer than 2^21 honest calls. | 502 |
| [`aesFigures`](Cipher/MainSound.lean#L9) | [`AesFigures`](Cipher/Statement/Sound.lean#L37) | These bounds are below 6/2^28 at the work 2^100 and below 2^-20 at 2^105, and pass 1/2 between 2^122 and 2^123. | 8 |
| [`Sound.Witness.code_meets`](Cipher/Witness/Sound.lean#L12) |  | The premises hold together at the code's parameters, with 181,536 and 1,299,984 honest calls for soundness and 1,209,232 for each simulated proof. | 1598 |
| [`work_at`](Cipher/Witness/Sound.lean#L28) |  | At 2^40 queries in 2^40 layers, 2^64 calls and 2^40 simulated proofs the work is below 2^100. | 2 |
| [`binds_needs`](Cipher/Witness/Sound.lean#L34) |  | The premise on the suite fails if a commitment drops its blocks, if its two inputs are one, or if R or χ repeat a block. | 465 |
| [`toy_games`](Cipher/Witness/Sound.lean#L51) | [`CSound`](Quantum/Statement/Sound.lean#L12) | A sound toy scheme meets classical and simulation soundness with no error, and a verifier that accepts all loses both. | 298 |
| [`simulated_free`](Cipher/Witness/Sound.lean#L65) |  | A statement that was simulated does not count as a lie, and another one does. | 202 |
| [`told_pins`](Cipher/Witness/Sound.lean#L76) |  | Pins for the simulator's host: tests fail, and requests are listed. | 116 |
| [`suite_pins`](Cipher/Witness/Sound.lean#L82) |  | Pins for the oracle that answers each hash in the suite. | 455 |
| [`error_pins`](Cipher/Witness/Sound.lean#L92) |  | The errors hold the terms for leaves and for one lucky call. | 7 |
| [`suiteFacts`](Cipher/MainHeadline.lean#L6) | [`SuiteFacts`](Cipher/Statement/Headline.lean#L13) | Both suites draw nothing in public code and verifier, stand on tables, read their rings, and verify with at most twice the named calls. | 1159 |
| [`aesOwned`](Cipher/MainHeadline.lean#L7) | [`AesOwned`](Cipher/Statement/Headline.lean#L19) | Parts 1 and 2 and correctness in the suite Aes, up to twins for Ascon's mode. | 1455 |
| [`aesKept`](Cipher/MainHeadline.lean#L8) | [`AesKept`](Cipher/Statement/Headline.lean#L24) | Parts 3 and 4 in the suite Aes, up to telling for Ascon's mode. | 1691 |
| [`aesQuantumAt`](Cipher/MainHeadline.lean#L9) | [`AesQuantumAt`](Cipher/Statement/Headline.lean#L30) | At the code's parameters hiding costs 6 sqrt(W/2^128) + 2^-41 for 2^64 requests with 24 bytes of salt and a factor sqrt(n) with 16 bytes, where W counts 2^22 honest calls, soundness and the terms of part 2 are charged at a work with 2^87 of them, or 2^22 (n + 3) with 16 bytes, and a gap has chance at most 2^-744; aesOwned gives part 2 at the owner's own work. | 1986 |
| [`joinedIdeal`](Cipher/MainHeadline.lean#L10) | [`JoinedIdeal`](Cipher/Statement/Headline.lean#L38) | In both suites the named tellers and listers of attackers that call Ascon's permutation land in the games of the mode, with the bounds for an ideal permutation, those on telling in both forms. | 1535 |
| [`routed_pins`](Cipher/Witness/Headline.lean#L14) |  | Pins for the prover and verifier of a routed scheme, and the scheme on the code's calls is one. | 1050 |
| [`QHonest.Witness.code_meets`](Cipher/Witness/Headline.lean#L23) | [`Sized`](Cipher/Statement/Suite.lean#L69) | The lists, outputs and sizes of the headlines exist at the code's parameters in both suites. | 1340 |
| [`brief_figures`](Cipher/Witness/Headline.lean#L35) |  | The terms of hiding are below 2^-11 at the work 2^100, and below 2^-14 with 16 bytes of salt, 2^32 requests and the work 2^64. | 0 |
| [`parts_pins`](Cipher/Witness/Headline.lean#L45) |  | Each clause of the headline's predicates, read back. | 691 |
| [`mode_pins`](Cipher/Witness/Headline.lean#L89) |  | Pins for the world with Ascon's permutation and the order of the mode's world. | 176 |
| [`aesHides`](Cipher/MainHide.lean#L6) | [`AesHides`](Cipher/Statement/Hide.lean#L26) | With ideal ciphers and messages of any type, the prover and the simulator with tests differ by at most sqrt(W load) + n (clash + stuck) + C(h n, μ+1)/&#124;Seed&#124;^μ + C(n, μ+1)/&#124;B&#124;^μ plus the prices of the fresh salt, the salt and three digests, where the blocks are a part B of the salt with a counter. | 1376 |
| [`codeCounts`](Cipher/MainHide.lean#L7) | [`CodeCounts`](Cipher/Statement/Hide.lean#L30) | The code's blocks have this form with a part of 108 bits, where 20 more bits of the salt rename the counters, and its tapes are uniform. | 471 |
| [`codeHideFigure`](Cipher/MainHide.lean#L8) | [`CodeHideFigure`](Cipher/Statement/Hide.lean#L32) | At μ = 3 the load is at most 7/2^128, and the bound is 5 sqrt(W/2^128) + 2^-42 for 24 bytes of fresh salt and 2^64 proofs, and (3 + 2 sqrt n) sqrt(W/2^128) + 2^-63 for 16 bytes and n up to 2^32. | 733 |
| [`codeAesHides`](Cipher/MainHide.lean#L9) | [`CodeAesHides`](Cipher/Statement/Hide.lean#L37) | Zero knowledge holds at the code's parameters with these figures. | 1577 |
| [`HideAes.Witness.code_meets`](Cipher/Witness/Hide.lean#L11) | [`Exact`](../Vole/Statement/Protocol.lean#L63) | The premises hold together at the code, with 377 hidden blocks among 337,920, and the bound for 24 bytes is below 2^-21 at W = 2^80. | 604 |
| [`counts_needs`](Cipher/Witness/Hide.lean#L20) |  | The premise on blocks fails if they ignore the salt, repeat in a leaf or miss a tape, and a part with one value gives a bound above 1. | 515 |
| [`planting_needs`](Cipher/Witness/Hide.lean#L60) |  | The premises of the planting hold for one hidden key, and at a fixed cipher its two kernels differ. | 51 |
| [`superposed`](Cipher/Witness/Hide.lean#L81) |  | One query of AES-128 in superposition and then a request meet the premise on counts. | 1157 |
| [`sim_serves`](Cipher/Witness/Hide.lean#L104) |  | The simulator serves an honest request with chance 1 - stuck. | 1264 |
| [`mute_loses`](Cipher/Witness/Hide.lean#L117) |  | A simulator that gives no proof loses to one request. | 1198 |
| [`code_control`](Cipher/Witness/Hide.lean#L138) |  | At the code that control loses with chance above 1/2. | 728 |
| [`pins`](Cipher/Witness/Hide.lean#L133) |  | Pins for the simulator's answers in the suite and for two of the code's blocks. | 1176 |
| [`bound_pins`](Cipher/Witness/Hide.lean#L146) |  | Pins for the terms of the bound. | 507 |
| [`input_pins`](Cipher/Witness/Code.lean#L27) | [`Inputs`](Cipher/Witness/Code.lean#L19) | The inputs of AES at nodes, leaves, the matrix R and the weights χ have the values that the Rust code forms. | 472 |
| [`cut_pins`](Cipher/Witness/Code.lean#L31) |  | The commitment, the wires and the masks of a leaf are read at the places where the Rust code reads them. | 462 |
| [`sound_reads`](Cipher/Witness/Code.lean#L44) | [`QSound`](Quantum/Statement/Games.lean#L62) | Soundness in the model's hashes and against classical calls in both suites, read back with 181,504, 181,536 and 1,299,984 honest calls. | 1453 |
| [`hides_reads`](Cipher/Witness/Code.lean#L60) |  | Zero knowledge in the suite Aes is below 2^-21 for 2^64 proofs at the work 2^80, and below 2^-14 for 2^32 proofs at 2^64 with 16 bytes of salt. | 1566 |
| [`called_at`](Cipher/Witness/Headline.lean#L97) |  | The headline on hashed trees, read at the code's objects with its numbers. | 1943 |
| [`aes_at`](Cipher/Witness/Headline.lean#L117) |  | The headline in the suite Aes, read at the code's objects with its numbers. | 2036 |
| [`lands_at`](Cipher/Witness/Headline.lean#L139) |  | A teller and a lister that query Ascon's permutation in superposition land at 2^29 members and 2^65 values, and so do those of the headlines. | 1760 |
| [`joined_at`](Cipher/Witness/Joined.lean#L8) |  | At the code's objects, in both suites, the named tellers and all listers have the bounds of an ideal permutation. | 1756 |
| [`joined_figures`](Cipher/Witness/Joined.lean#L31) |  | At the code's objects, in both suites, the named tellers stay below 1/2 for an ideal permutation at 2^58 queries after 2^64 requests and at 2^61 after 2^32, beside 2^120 classical calls. | 1739 |
| [`joined_work`](Cipher/Witness/Joined.lean#L79) |  | At the code's objects, in both suites, the named tellers have the bound sqrt(8 W/2^128) + 2^-59 for an ideal permutation, where W counts requests as rounds and leaves out the two calls that a teller makes for each. | 1741 |
| [`lands_work`](Cipher/Witness/Joined.lean#L96) |  | The same bound holds for every teller that makes two further calls for each request. | 319 |

## Quantum

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`qUnique`](Quantum/MainAnyKey.lean#L4) | [`QUnique`](Quantum/Statement/AnyKey.lean#L133) | Part 1 against quantum queries: a wrong output, or more outputs than keys, needs an accepted statement with no witness at a named liar or a listed public key with two keys at a named lister. | 287 |
| [`qUnbiased`](Quantum/MainAnyKey.lean#L5) | [`QUnbiased`](Quantum/Statement/AnyKey.lean#L138) | Part 2: for any goal on messages, coins and accepted outputs an owner does no better than a named player of the quantum trial game, up to the same lie and a twin among the keys and values. | 328 |
| [`qLifts`](Quantum/MainAnyKey.lean#L6) | [`QLifts`](Quantum/Statement/AnyKey.lean#L144) | The liar, the listers and the player keep slots and layers; the liar adds n verifications, the player n calls, and the listers name n c or n (c + 1) pairs. | 337 |
| [`qTrial`](Quantum/MainAnyKey.lean#L7) | [`QTrialHits`](Quantum/Statement/AnyKey.lean#L53) | In the quantum trial game one key, in rings that list it alone, hits j fixed inputs' sets of density p with chance at most W p^j, and c keys shown before a coin names an input of largest chance ε, among them all keys of the output's ring, reach such a set with chance at most c p + sqrt(W ε). | 180 |
| [`qAnyKey`](Quantum/MainAnyKey.lean#L8) | [`QAnyKey`](Quantum/Statement/AnyKey.lean#L168) | Parts 1 and 2 on a proof system that is sound at b, with the error b at h + n nv calls plus the twin term. | 453 |
| [`qHits`](Quantum/MainAnyKey.lean#L9) | [`QHits`](Quantum/Statement/AnyKey.lean#L171) | Under any proof system an accepted output lies in a fixed set of density p with chance at most W p. | 267 |
| [`uponRandom`](Quantum/MainAnyKey.lean#L10) | [`UponRandom`](Quantum/Statement/AnyKey.lean#L176) | With random oracles for the proof system these games stand in the environment of the classical theorems. | 122 |
| [`wiredQSound`](Quantum/MainAnyKey.lean#L11) | [`WiredFigure`](Quantum/Statement/Tables.lean#L15) | The error W/2^129 plus a chain of four digests at 3/2^128 is at most 5W/2^128 up to the work 2^120. | 6 |
| [`trial_pins`](Quantum/Witness/Trial.lean#L49) |  | Pins for messages, coins and fair outputs in the quantum trial game. | 86 |
| [`trial_needs`](Quantum/Witness/Trial.lean#L60) | [`Counted`](../Qrom/Statement/Counted.lean#L22) | The work is needed in both trial bounds, and late keys, too many keys and runs with no message do not count. | 168 |
| [`equal_le`](Quantum/Witness/Trial.lean#L80) |  | No player ties the outputs of two keys more than half the time. | 92 |
| [`sound_kit`](Quantum/Witness/AnyKey.lean#L79) | [`Bounds`](Quantum/Statement/AnyKey.lean#L156) | In a sound toy scheme the premises of parts 1 and 2 hold, both errors vanish, and honest claims alone are accepted. | 509 |
| [`lax_kit`](Quantum/Witness/AnyKey.lean#L89) |  | A verifier that accepts all loses, and the liar wins. | 307 |
| [`loose_kit`](Quantum/Witness/AnyKey.lean#L96) |  | Paths for unlisted keys lose with both errors zero, so the verifier must read the ring. | 307 |
| [`shared_kit`](Quantum/Witness/AnyKey.lean#L100) |  | Two keys under one public key give more outputs than keys, and the lister wins. | 282 |
| [`tied_kit`](Quantum/Witness/AnyKey.lean#L114) |  | One value for two public keys ties outputs, and only the lister of values sees it. | 355 |
| [`Owned.Witness.reduction_pins`](Quantum/Witness/AnyKey.lean#L128) |  | Pins for the listers and for the player's answer to the outer hash. | 232 |
| [`Owned.Witness.mark_pins`](Quantum/Witness/AnyKey.lean#L142) |  | Pins for the marks of calls, the side world and the player's first step. | 215 |
| [`hits_pin`](Quantum/Witness/AnyKey.lean#L151) |  | One claim hits a set of density 1/2 with chance 1/2 and no call of its own. | 229 |
| [`error_at`](Quantum/Witness/Tables.lean#L9) |  | The error on soundness is below 2^-42 at 2^40 queries in 2^40 layers, 2^64 calls and 2^20 claims. | 8 |
| [`Owned.Witness.superposed`](Quantum/Witness/Tables.lean#L18) |  | A player with one query in superposition meets the premise on counts. | 106 |
| [`twin_needs`](Quantum/Witness/Tables.lean#L27) |  | A function that is not injective has a twin with no call. | 82 |
| [`idealTell`](Quantum/MainIdeal.lean#L4) | [`IdealTell`](Quantum/Statement/Ideal.lean#L34) | For an ideal permutation, a quantum attacker with tests tells the values of U members from uniform ones with at most the cost of n + 1 batches of keyed calls, 3 (n + U) ε and three rare events, where values at one label are free and routines of j calls cost 2 j queries in 2 j layers. | 207 |
| [`idealTellPage`](Quantum/MainIdeal.lean#L5) | [`IdealTellPage`](Quantum/Statement/Ideal.lean#L40) | At 320-bit blocks and 160-bit keys, with up to 2^29 members and 2^65 values, the advantage is at most sqrt(8 W/2^128) + 2^-60, and the split form plus 2^-60. | 205 |
| [`idealTwin`](Quantum/MainIdeal.lean#L6) | [`IdealTwin`](Quantum/Statement/Ideal.lean#L48) | For an ideal permutation, a listed label and value fit two keys with chance at most W (&#124;K&#124; - 1)/(&#124;B&#124; - 1), at any labels, where W counts calls of the permutation and three for each pair, and the hash of labels is free. | 174 |
| [`idealTwinPage`](Quantum/MainIdeal.lean#L7) | [`IdealTwinPage`](Quantum/Statement/Ideal.lean#L50) | At the page's sizes this chance is at most W/2^160. | 175 |
| [`idealBudgets`](Quantum/MainIdeal.lean#L8) | [`IdealBudgets`](Quantum/Statement/Ideal.lean#L53) | The budgets of tellers and listers give those of the bounds for an ideal permutation. | 137 |
| [`mapsSized`](Quantum/MainIdeal.lean#L9) | [`MapsSized`](Quantum/Statement/Ideal.lean#L57) | The maps in and out of the Ascon mode have the page's sizes. | 30 |
| [`twinCovers`](Quantum/MainIdeal.lean#L10) | [`TwinCovers`](Quantum/Statement/Ideal.lean#L77) | Collisions and the committing game with the labeller that reads no calls reduce to twins with their counts kept, and twins reduce to the committing game by listing all keys. | 202 |
| [`idealWitness`](Quantum/MainIdeal.lean#L11) | [`Claim`](Quantum/Witness/Ideal.lean#L61) | The mode loses without out or without a one-to-one in, a test and a shared key gain their chances, a query in superposition meets the budgets under bounds below 1, and marks, costs and wrappers are fixed. | 298 |
| [`steering`](Quantum/Witness/Goals.lean#L21) | [`Steering`](Quantum/Witness/Goals.lean#L12) | Pins for steering after one message: the count of messages, the keys shown so far, the input and the target. | 19 |
| [`hitting`](Quantum/Witness/Goals.lean#L32) | [`Hitting`](Quantum/Witness/Goals.lean#L28) | Pins for hits on two inputs: one key must hit both, in rings of that key alone. | 14 |
| [`clauses`](Quantum/Witness/Goals.lean#L49) | [`Clauses`](Quantum/Witness/Goals.lean#L36) | The bounds under any key give each of their clauses, spelled out. | 444 |
| [`tellFigures`](Quantum/Witness/Goals.lean#L58) | [`TellFigures`](Quantum/Witness/Goals.lean#L55) | After 2^64 requests in turn the split bound on telling passes 1/2 between 2^58 and 2^60 queries, after 2^32 it is below 1/2 at 2^61, and it is linear in classical queries. | 7 |
| [`twiceFigures`](Quantum/Witness/Twice.lean#L17) | [`TwiceFigures`](Quantum/Witness/Twice.lean#L13) | Twice the bound on δ is below 1/2 up to 2^56 queries and above it from 2^57 with 24 bytes of salt and 2^64 requests, and with 16 bytes it is at least 1 from 2^63.5 requests and once the work times the requests reaches 2^124. | 15 |
| [`modelSound`](Quantum/MainSound.lean#L5) | [`ModelSound`](Quantum/Statement/Sound.lean#L20) | In the model's hashes the Ascon ring VRF's proof is sound against quantum queries at W/2^129 plus a chain of four digests at 3/2^128, for a fresh salt of any length. | 1029 |
| [`calledSound`](Quantum/MainSound.lean#L6) | [`CalledSound`](Quantum/Statement/Sound.lean#L23) | On the code's calls with hashed trees it is sound at W/2^129 plus a chain of 13 digests at 3/2^128, and for N classical calls at 4N/2^128 + 2N^2/2^256 beside any side world. | 1200 |
| [`calledSimSound`](Quantum/MainSound.lean#L7) | [`CalledSimSound`](Quantum/Statement/Sound.lean#L28) | Beside n simulated proofs a false new statement is accepted with at most that error plus W^2/2^256, where W counts n + 3 runs of the verifier. | 1323 |
| [`soundFigures`](Quantum/MainSound.lean#L8) | [`SoundFigures`](Quantum/Statement/Sound.lean#L32) | These bounds are below 2^-26 at the work 2^100 and below 2^-20 at 2^106, and pass 1/2 between 2^122 and 2^123. | 7 |
| [`simulatorLifts`](Quantum/MainHide.lean#L4) | [`ToldLifts`](Quantum/Statement/Simulator.lean#L65) | The simulator on the code's calls answers a query with no draw, one test at most and one call at most, on hashed trees and in the suite Aes. | 1201 |
| [`hidesCalled`](Quantum/MainHide.lean#L5) | [`CalledHides`](Quantum/Statement/Hide.lean#L18) | On hashed trees, with messages of any type, the prover and the simulator with tests differ by at most sqrt(W/&#124;Seed&#124;) + n stuck + twice the price sqrt(W n/D) + n^2/(2D) of the fresh salt, the salt and three digests, where the first digest reads the statement through the salt alone. | 1321 |
| [`hidesCalledAt`](Quantum/MainHide.lean#L6) | [`CalledHidesAt`](Quantum/Statement/Hide.lean#L22) | At the page's sizes this is sqrt(W/2^128) + n stuck + twice the price of the fresh salt + eight times the price at 2^256. | 1323 |
| [`hidesFigures`](Quantum/MainHide.lean#L7) | [`PrefixFigures`](Quantum/Statement/Hide.lean#L27) | With 24 bytes of fresh salt and 2^64 proofs the prices add to 2 sqrt(W/2^128) + sqrt(W)/2^93 + 2^-63, and with 16 bytes to 3 sqrt(W n/2^128) + 2 n^2/2^128. | 8 |
| [`code_meets`](Quantum/Witness/Hide.lean#L15) | [`Exact`](../Vole/Statement/Protocol.lean#L63) | The premises hold at the code's parameters for any length of the fresh salt, and with 24 bytes the bound is below 2^-22 at 2^64 proofs and W = 2^80. | 758 |
| [`Hide.Witness.superposed`](Quantum/Witness/Hide.lean#L56) |  | One query in superposition and then a request meet the premise on counts. | 1138 |
| [`sim_serves`](Quantum/Witness/Hide.lean#L124) |  | The simulator serves an honest request with chance 1 - stuck. | 1232 |
| [`mute_loses`](Quantum/Witness/Hide.lean#L143) |  | A simulator that gives no proof loses to one request. | 1157 |
| [`plain_loses`](Quantum/Witness/Hide.lean#L154) |  | A simulator that programs nothing loses to a check of the bits of work. | 1212 |
| [`checks_fits`](Quantum/Witness/Hide.lean#L63) | [`Fits`](Quantum/Statement/Games.lean#L75) | That check makes one request and 8 (nv + 16) classical calls. | 1136 |
| [`code_controls`](Quantum/Witness/Hide.lean#L224) |  | At the code's sizes the controls' premise holds and they lose with chance above 1/4. | 680 |
| [`Hide.Witness.game_pins`](Quantum/Witness/Hide.lean#L243) |  | Pins for the prover's host, the simulator's host, its tests and the gap. | 157 |
| [`simulator_pins`](Quantum/Witness/Hide.lean#L256) |  | Pins for the simulator's answers at counters and labels, the patch of read bits and the book. | 1159 |
| [`bound_pins`](Quantum/Witness/Hide.lean#L278) |  | Pins for the terms of the bound. | 492 |
| [`qBlinds`](Quantum/MainHonest.lean#L4) | [`QBlinds`](Quantum/Statement/Honest.lean#L134) | Part 3 against quantum queries: the simulator is within the errors of zero knowledge with tests and of the weak PRF with tests, plus sqrt(W U/&#124;V&#124;), n U/&#124;V&#124; and n U/&#124;Y&#124;. | 531 |
| [`qForge`](Quantum/MainHonest.lean#L5) | [`QForge`](Quantum/Statement/Honest.lean#L142) | Part 4 against quantum queries: a forgery costs these two errors, simulation soundness and U&#124;K&#124;/&#124;V&#124;, and a frame costs W^2/&#124;Y&#124; and (n + 1)(&#124;K&#124; + U)/&#124;V&#124; in place of the last term. | 526 |
| [`honestLifts`](Quantum/MainHonest.lean#L6) | [`HonestLifts`](Quantum/Statement/Honest.lean#L152) | The asker, the teller, the liar and the judges keep the attacker's slots and layers, with named classical calls. | 479 |
| [`honestBound`](Quantum/MainHonest.lean#L7) | [`HonestBound`](Quantum/Statement/Honest.lean#L181) | Parts 3 and 4 on any proof system that hides and is sound beside simulated proofs. | 598 |
| [`calledQuantum`](Quantum/MainHeadline.lean#L6) | [`CalledQuantum`](Quantum/Statement/Headline.lean#L70) | The four parts and correctness for the Ascon ring VRF on the code's hash calls, up to twins and telling for Ascon's mode at named programs with their budgets. | 1743 |
| [`calledQuantumAt`](Quantum/MainHeadline.lean#L7) | [`CalledQuantumAt`](Quantum/Statement/Headline.lean#L81) | At the code's parameters hiding costs 4 sqrt(W/2^128) + 2^-62 for 2^64 requests with 24 bytes of salt and a factor sqrt(n) with 16 bytes, where W counts 2^18 honest calls, soundness and the terms of part 2 are charged at a work with 2^83 of them, or 2^18 (n + 3) with 16 bytes, and a gap has chance at most 2^-744; calledQuantum gives part 2 at the owner's own work. | 1918 |
| [`landsIdeal`](Quantum/MainHeadline.lean#L8) | [`LandsIdeal`](Quantum/Statement/Headline.lean#L109) | For attackers that call Ascon's permutation the reductions play the games of the mode at that permutation, and with an ideal one in its place they have the bounds sqrt(8 W/2^128) + 2^-60 and W/2^160, where W counts the calls of the reductions, requests as rounds and three calls for each pair listed. | 357 |
| [`landsSplit`](Quantum/MainHeadline.lean#L9) | [`LandsSplit`](Quantum/Statement/Headline.lean#L116) | With an ideal permutation in Ascon's place the same tellers also have the bound that counts layers and requests apart, plus 2^-60. | 324 |
| [`tape_meets`](Quantum/Witness/Honest.lean#L132) |  | A toy with an oracle meets all premises of parts 3 and 4 together, with a player that queries in superposition. | 677 |
| [`zk_controls`](Quantum/Witness/Honest.lean#L158) |  | A proof that shows the key, and a simulator that shows a test, are told from the prover. | 224 |
| [`ss_controls`](Quantum/Witness/Honest.lean#L177) |  | A lax verifier loses, and one that ignores the message loses after one simulated proof and not before. | 220 |
| [`forge_controls`](Quantum/Witness/Honest.lean#L198) |  | A lax verifier is forged, and keys with openings are forged and framed although the proof system has no error. | 310 |
| [`blind_control`](Quantum/Witness/Honest.lean#L214) |  | A proof that names its member loses the game of part 3 by 1/2. | 371 |
| [`wrapper_controls`](Quantum/Witness/Honest.lean#L229) |  | The liar of a forger wins on a lax verifier, and a teller's test passes at a member's key in the real world alone. | 401 |
| [`members_pins`](Quantum/Witness/HonestPins.lean#L9) |  | Pins for the members' code. | 213 |
| [`QHonest.Witness.reduction_pins`](Quantum/Witness/HonestPins.lean#L22) |  | Pins for the asker, the teller and the liar. | 285 |
| [`QHonest.Witness.game_pins`](Quantum/Witness/HonestPins.lean#L41) |  | Pins for the prover, the simulator with tests and the simulator without witnesses. | 128 |
| [`Witness.judge_pins`](Quantum/Witness/HonestPins.lean#L51) |  | Pins for the judge's log and the sum of the two errors. | 354 |
| [`QHonest.Witness.mark_pins`](Quantum/Witness/HonestPins.lean#L61) |  | Pins for the marks of parts 3 and 4. | 274 |
| [`frameRoot`](Quantum/MainTrees.lean#L10) | [`QFrameRoot`](Quantum/Statement/Twins.lean#L24) | On any proof system and any form of ring, framing has the bound of part 4 plus the chance that a named lister, whose counts are given, names two lists with one root. | 547 |
| [`tell_reads`](Quantum/Witness/Reads.lean#L13) |  | Both bounds on telling, read back at the maps of the Ascon mode with 2^29 members and 2^65 values. | 213 |
| [`hits_reads`](Quantum/Witness/Reads.lean#L22) |  | The bound on bias by choice of key, read back in a toy scheme, is 1/2 with no call. | 298 |
| [`root_reads`](Quantum/Witness/Reads.lean#L28) |  | The length and the counts of the lister for framing under a root, read back with numbers. | 381 |
| [`twins`](Quantum/MainTrees.lean#L11) | [`QTwins`](Quantum/Statement/Twins.lean#L38) | The term for two lists with one root depends on the form of ring alone. | 117 |
| [`twins_closed`](Quantum/Witness/Twins.lean#L8) |  | Pin: with no side world the game of two lists is the classical one. | 66 |
| [`twins_pin`](Quantum/Witness/Twins.lean#L17) |  | Where two lists name one ring a lister wins with no call, and a list is no twin of itself. | 152 |
| [`Witness.lister_pins`](Quantum/Witness/Twins.lean#L34) |  | Pins for the lister of rings. | 267 |
| [`wiredOpens`](Quantum/MainTrees.lean#L4) | [`WiredOpens`](Quantum/Statement/Extract.lean#L166) | For the Ascon table in the model's hashes, the extractor that inverts commitments misses one of n accepted proofs with at most the soundness error. | 1081 |
| [`qRooted`](Quantum/MainTrees.lean#L5) | [`QRooted`](Quantum/Statement/Extract.lean#L97) | Parts 1 and 2 for any form of ring, from extraction and named finders of stray paths and collisions. | 513 |
| [`rootedLifts`](Quantum/MainTrees.lean#L6) | [`RootedLifts`](Quantum/Statement/Extract.lean#L106) | The prover and the finders keep slots and layers, and add one extraction a claim. | 351 |
| [`qStrays`](Quantum/MainTrees.lean#L7) | [`QStrays`](Quantum/Statement/Extract.lean#L134) | A table has no stray path. | 69 |
| [`ciphered`](Quantum/MainTrees.lean#L8) | [`Ciphered`](Quantum/Statement/Ciphered.lean#L29) | A counted program does not tell the oracle that inverts commitments from a keyed cipher, at 2^-128 a point. | 1174 |
| [`qForgeRoot`](Quantum/MainTrees.lean#L9) | [`QForgeRoot`](Quantum/Statement/ForgeRoot.lean#L44) | Forging under a root, from extraction beside simulated proofs, a stray path and two lists with one root. | 607 |
| [`sound_root`](Quantum/Witness/Trees.lean#L39) | [`Bounds`](Quantum/Statement/Extract.lean#L117) | Witness: in a sound toy scheme all three errors vanish. | 556 |
| [`broken_root`](Quantum/Witness/Trees.lean#L45) |  | Control: loose paths, a lax verifier and shared public keys each lose at their own term. | 307 |
| [`blind_root`](Quantum/Witness/Trees.lean#L61) |  | Control: an extractor that gives nothing misses, and a simulated statement does not count. | 222 |
| [`root_pins`](Quantum/Witness/Trees.lean#L68) |  | Pins for the games, wrappers and marks of extraction. | 274 |
| [`cipher_pins`](Quantum/Witness/Trees.lean#L80) |  | Pins for the keyed cipher and the inverse calls. | 275 |
| [`form_pins`](Quantum/Witness/Trees.lean#L95) |  | Pins for the ideal run. | 319 |
| [`lift_figure`](Quantum/Witness/Trees.lean#L102) |  | Pin for the number of leaves, and the cost of the move to a cipher at one budget. | 235 |
| [`extract_pins`](Quantum/Witness/TreePins.lean#L14) |  | On tables the extractor returns the first witness read off the groups' strings at the inverted seeds, and nothing else. | 188 |
| [`opener_pins`](Quantum/Witness/TreePins.lean#L31) |  | The opener of the Ascon table runs this extractor, and its inverse calls invert commitments. | 1068 |
| [`world_pins`](Quantum/Witness/TreePins.lean#L35) |  | Pins for the world that inverts commitments and the world with a keyed cipher. | 303 |
| [`found_pin`](Quantum/Witness/TreePins.lean#L43) |  | The finders read the extractor's witness. | 110 |
| [`Witness.finder_pins`](Quantum/Witness/TreePins.lean#L56) |  | Where both keys of a toy scheme are witnesses, the finders name what the extractor returned. | 236 |
| [`rooted_read`](Quantum/Witness/TreePins.lean#L87) |  | Each clause of the bounds under a root, read back. | 475 |
| [`rooted_met`](Quantum/Witness/TreePins.lean#L101) |  | A player with one claim and one query in superposition meets the premises of part 1 under a root. | 315 |
| [`lifts_read`](Quantum/Witness/TreePins.lean#L113) |  | The counts of the reductions and the terms of forging under a root, read back. | 606 |
| [`twins_read`](Quantum/Witness/TreePins.lean#L136) |  | The clauses on stray paths in a table and on the move to a cipher, read back. | 417 |
| [`forged_strays`](Quantum/Witness/TreePins.lean#L71) |  | Control: with paths for unlisted keys the finder of stray paths wins on a forger's claim, and without them it does not. | 411 |
| [`qSound_pin`](Quantum/Witness/Pins2.lean#L7) | [`QSound`](Quantum/Statement/Games.lean#L62) | Pin: soundness covers all attackers with q queries in d layers and h classical calls. | 207 |
| [`lies_pin`](Quantum/Witness/Pins2.lean#L10) |  | Pin: a lie is an accepted proof of a false statement that was not itself simulated. | 153 |
| [`wants_pin`](Quantum/Witness/Pins2.lean#L16) | [`Fits`](Quantum/Statement/Games.lean#L75) | Pin: the budget of an attacker that asks for proofs counts oracle calls and requests. | 165 |
| [`provedOn_pin`](Quantum/Witness/RootReads.lean#L9) |  | Pin: after a request for a proof the lister names the claim's list and the list of the request. | 205 |
| [`term_pins`](Quantum/Witness/ReductionPins.lean#L10) |  | Pin: the games of twins, stray paths and collisions run the program on the drawn tables, and judge what it names. | 68 |
| [`tell_pins`](Quantum/Witness/ReductionPins.lean#L20) |  | Pin: the real world of telling has uniform keys, true values and true tests, and the ideal one has uniform values and no pass. | 151 |
| [`order_pins`](Quantum/Witness/ReductionPins.lean#L31) |  | Pin: the changes of order pass each call to the same oracle. | 132 |
| [`QPins.lister_pins`](Quantum/Witness/ReductionPins.lean#L45) |  | Pin: on all attackers the listers name the keys of the claims' rings and the claimed values, and nothing else. | 160 |
| [`owner_pins`](Quantum/Witness/ReductionPins.lean#L50) |  | Pin: the liar hands in one of the claims, and the player gives the outputs that the verifier accepts. | 207 |
| [`QPins.finder_pins`](Quantum/Witness/ReductionPins.lean#L61) |  | Pin: on all attackers the finders name only what the extractor gave, and the prover hands in the claims. | 186 |
| [`teller_pins`](Quantum/Witness/ReductionPins.lean#L69) |  | Pin: after any proofs the teller passes calls on, asks for values, and tests only the key of a guess. | 272 |
| [`QPins.judge_pins`](Quantum/Witness/ReductionPins.lean#L80) |  | Pin: the judges run the attacker, and give the verdict of the shared game on its log. | 222 |
| [`ideal_pins`](Quantum/Witness/ReductionPins.lean#L88) |  | Pin: the ideal run gives the attacker's result, and the listers of rings name its list and those of its requests to prove. | 283 |
| [`mode_pin`](Quantum/Witness/ReductionPins.lean#L101) |  | Pin: in the mode's world a teller makes the same calls, requests and tests. | 155 |
| [`sound_pins`](Quantum/Witness/WrapperPins.lean#L8) |  | Pin: the games of soundness and extraction run the attacker and the verifier on the same oracles, and judge by the relation with the true public data. | 187 |
| [`budget_pins`](Quantum/Witness/WrapperPins.lean#L20) | [`Lists`](Quantum/Statement/Games.lean#L37) | Pin: the budgets of listers and askers, and the environment of the shared games. | 202 |
| [`forged_pin`](Quantum/Witness/WrapperPins.lean#L28) |  | Pin: the budgets of the forged claim and of the lister of rings, clause by clause. | 389 |
| [`headline_met`](Quantum/Witness/Joint.lean#L52) | [`Sized`](Cipher/Statement/Suite.lean#L69) | Witness: the premises of the headlines on the code's calls and in the suite Aes hold together with players for each game, for a fresh salt of any length. | 1572 |
| [`ideal_met`](Quantum/Witness/Joint.lean#L86) |  | Witness: the premises on the mode hold at the page's sizes, with tellers and listers that query in superposition. | 284 |
| [`sound_met`](Quantum/Witness/Met.lean#L44) | [`Sized`](Cipher/Statement/Suite.lean#L69) | Witness: at the code's parameters, in the model, on the code's calls and in the suite Aes, the premises on soundness hold together with liars that query in superposition. | 1458 |
| [`anyKey_met`](Quantum/Witness/Met.lean#L81) |  | Witness: the premises of parts 1 and 2 hold together at the code's parameters in the model's hashes, for 2^10 keys and inputs of 128 bits, with owners that query in superposition. | 1338 |
| [`inverse_met`](Quantum/Witness/MetTogether.lean#L17) |  | Witness: for the Ascon table of the code, a program queries a leaf and an inverse call in superposition, and extraction has its premises and an attacker with one query and one proof. | 1187 |
| [`root_met`](Quantum/Witness/MetTogether.lean#L35) |  | Witness: at the same table, which is its own root, extraction and stray paths have their bounds, the scheme has its counts of calls, and owners and players meet their budgets. | 1457 |
