# Theorems of this folder

Design or topic: The other symmetric VRFs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`Aes.exacts`](Proof/AesRows.lean#L89) | [`Exacts`](Statement/AesRows.lean#L99) | The two AES circuits have degree 15, hold for the honest witness, and force a key that opens the public key and gives the value. | 391 |
| [`standard`](Proof/AesSpec.lean#L110) | [`Standard`](Statement/AesRows.lean#L103) | On bits the key schedule and the rounds under the AES circuits are those of FIPS 197, for keys of 128 and 192 bits. | 200 |
| [`openings`](Proof/AesRows.lean#L90) | [`Openings`](Statement/AesRows.lean#L107) | A new key of each AES row opens its public key. | 329 |
| [`lengths`](Proof/AesRows.lean#L97) | [`Lengths`](Statement/AesRows.lean#L109) | The plans take 1,856 and 1,152 wires. | 69 |
| [`Aes.valid_exists`](Witness/Aes.lean#L9) |  | Each key of each AES row has a valid statement at each point. | 319 |
| [`one_half`](Witness/Aes.lean#L14) |  | One check of a pair passes each byte at zero, and a hint gives zero there. | 25 |
| [`without_blocks`](Witness/Aes.lean#L22) |  | Without the checks of the public key's blocks, each key passes under each public key. | 328 |
| [`without_value`](Witness/Aes.lean#L28) |  | Without the checks of the value's call, each value passes. | 321 |
| [`vectors`](Witness/Aes.lean#L43) |  | The cipher on strings of bits gives the examples of FIPS 197 for keys of 128 and 192 bits. | 168 |
| [`asconExact`](Top.lean#L7) | [`Exact`](Statement/Short.lean#L59) | The circuit of Ascon's 128-bit form on 832 wires has degree 9, holds for the honest wires, and forces the key and the value. | 227 |
| [`size`](Top.lean#L8) | [`Count`](Statement/Size.lean#L20) | The number of slim proofs is the power of two that the size formula gives, for hashed and for AES trees, and the formula gives the bytes of the tables. | 386 |
| [`idealBinds`](Top.lean#L9) | [`AtPrimitive`](Statement/Primitive.lean#L19) | The keys of the AES-sum VRF, the AES-mode VRF and Ascon's 128-bit form bind at W/2^128, 44 W/(2^128 - 1) and W/2^190 for an ideal primitive, and at the classical bounds of section 4 for one named key, and at the primitive itself this game bounds the term that uniqueness leaves. | 695 |
| [`upTo`](Top.lean#L10) | [`FromValues`](Statement/UpTo.lean#L26) | Uniqueness of values up to a key with two openings gives uniqueness and unbiasability of outputs, up to that term for a named owner. | 339 |
| [`held`](Top.lean#L11) | [`Held`](Statement/Side.lean#L22) | A player of the listing game can run the proof's oracles itself, and the reductions from pseudorandomness make the stated numbers of calls, requests and guesses. | 1133 |
| [`Top.hashed`](Top.lean#L12) | [`LeanAnyKey`](Statement/Schemes.lean#L60) | Each row with an exact circuit and hashed trees is correct, unique under any key up to soundness and binding, unbiasable if its key binds against all owners, and pseudorandom up to hiding and its listing game. | 1212 |
| [`Top.ciphered`](Top.lean#L13) | [`AesAnyKey`](Statement/Schemes.lean#L102) | The same with AES trees, for ideal ciphers in the trees. | 1251 |
| [`quantum`](Top.lean#L14) | [`QuantumSecret`](Statement/Quantum.lean#L18) | Against quantum queries, the distance of each such row with hashed trees, with hashes of the whole statement and keyed or fresh coins, not lean.py's, from its simulator is at most the error of hiding, the chance of a zero offset, its telling game and sqrt(W rho). | 1237 |
| [`listings`](Top.lean#L15) | [`SumListing`](Statement/Games.lean#L43) | The listing game of the AES-sum row is bounded by the advantage against AES-128 plus 10 q/2^128, and those of the AES-mode row and Ascon's 128-bit form are bounded for an ideal primitive. | 735 |
| [`others`](Top.lean#L16) | [`OthersAt`](Statement/Table.lean#L54) | At their parameter sets, Ascon's 128-bit form, the AES-sum VRF and the AES-mode VRF have the page's sizes, are correct, are unique and unbiasable up to a named owner's chance of two openings, and are pseudorandom up to listing. | 2039 |
| [`aesSum`](Top.lean#L18) | [`SumSecret`](Statement/Table.lean#L66) | The AES-sum VRF with hashed trees is pseudorandom up to the advantage of a named distinguisher against AES-128, (10 q + 1)/2^128 and n/2^700 + 4 N^2/2^256. | 1380 |
| [`other_value`](Witness/Short.lean#L11) | [`Meets`](Statement/Row.lean#L23) | Under a public key with one opening, an exact circuit refuses each other value. | 33 |
| [`Witness.valid_exists`](Witness/Short.lean#L15) |  | Each key has a valid statement in Ascon's 128-bit form. | 161 |
| [`without_half`](Witness/Short.lean#L18) |  | Without the second half of the value's call of Ascon, each value passes. | 201 |
| [`short_pin`](Witness/Short.lean#L33) |  | The 128-bit function is Ascon's permutation between two additions of the key, and its two lanes are the whole key. | 177 |
| [`sets_exist`](Witness/Sets.lean#L14) |  | Each pair of trees and challenge bits of the three rows has a basis for its field and one-to-one orders for AES trees. | 198 |
| [`asks_pin`](Witness/Spends.lean#L35) |  | A tester that makes calls of each kind meets the budgets at its own counts and at no smaller ones. | 32 |
| [`budget_pin`](Witness/Spends.lean#L40) | [`Budget`](Statement/Games.lean#L14) | The same holds for a player of the listing game. | 73 |
| [`costs_pin`](Witness/Spends.lean#L52) | [`Costs`](Statement/Schemes.lean#L26) | In the AES-mode row, reading a key takes two hashes and an input one. | 297 |
| [`other_rows`](Witness/Table.lean#L117) |  | At each set of the three rows, a proof with its value has the page's size, an owner with work near 2^100 hits a target of chance 2^-128 with chance 2^-28 and, beside the chance of two openings, forks with chance 2^-27 and gains 2^-26 on late inputs, and each tester with 2^100 calls and 2^64 requests gains 2^-51 or 2^-34 on the listing game. | 1945 |
| [`fair_met`](Witness/Firm.lean#L9) |  | A target of one output and two uniform inputs meet the premises of the figures for hits and late inputs. | 8 |
| [`Witness.sum_figure`](Witness/Table.lean#L133) |  | At 4,962 bytes each tester with 2^98 calls of each oracle gains 2^-24 on the advantage against AES-128. | 1514 |
| [`aes_budget`](Witness/Table.lean#L151) |  | With AES trees the reduction lists four offsets for each call of the proof's oracles. | 1220 |
| [`quick`](Top.lean#L17) | [`QuickAt`](Statement/Table.lean#L62) | The claims for AES trees hold at the set chosen for 0.5 ms of proving, with commitments of 19 bytes. | 1517 |
| [`aesSumQuantum`](Quantum.lean#L9) | [`Apart`](Statement/QuantumSum.lean#L16) | Against quantum queries, the AES-sum VRF with hashed trees rests on hiding, AES-128 as a PRP under 2 n + 2 classical calls and the chance of a second key. | 1602 |
| [`quantumFigures`](QuantumFigures.lean#L6) | [`SumFigure`](Statement/QuantumFigures.lean#L22) | At the page's sets, with the error of hiding put in, the quantum bound of the AES-sum VRF adds at most 2^-12 to its assumptions at the work 2^100. | 1702 |
| [`freshHides`](QuantumFigures.lean#L7) | [`FreshHides`](Statement/QuantumFigures.lean#L32) | With digests and fresh coins the proof of each VRF row with hashed trees hides, below 2^-13 at the work 2^100 for a nonce of 256 bits, and the bound is void for one of 128 bits. | 920 |
| [`quantumLifts`](QuantumFigures.lean#L8) | [`SumLifts`](Statement/QuantumLifts.lean#L11) | The attacker on AES in this bound keeps the queries and layers. | 1379 |
| [`sumFigure_met`](Witness/QuantumFigures.lean#L19) |  | The premises of the figure for the AES-sum VRF hold at both sets, for a player with a call and a request. | 1299 |
| [`runningAnyKey`](Quantum.lean#L10) | [`RunningAnyKey`](Statement/QuantumKeys.lean#L16) | With a running transcript, any salt and any coins, a row is unique and unbiasable if its key binds against all owners. | 974 |
| [`kept`](Quantum.lean#L11) | [`ToldKept`](Statement/QuantumServed.lean#L24) | On a running transcript and with digests, the schemes of the quantum theorems are unique and unbiasable up to a named owner's chance of two openings, and outright if the key binds against all owners. | 1102 |
| [`served`](Quantum.lean#L12) | [`ToldCorrect`](Statement/QuantumServed.lean#L38) | Their proofs are never wrong, and an attacker with the work W finds an input with no proof with chance at most W times the chance that all counters fail. | 1038 |
| [`told_met`](Witness/Served.lean#L61) | [`ToldAt`](Witness/Served.lean#L32) | At each set for hashed trees, the three rows meet the premises on a running transcript, and their schemes are unique at W/2^128 beside two openings and correct at W/2^700. | 1756 |
| [`digests_met`](Witness/Digests.lean#L20) |  | With digests, a hashed statement as the salt and keyed coins, the AES-sum VRF is unique up to two openings and fails with chance below 2^-444. | 1494 |
| [`sum_lifts`](Witness/Digests.lean#L34) |  | The reductions for the AES-sum VRF make n requests, one test for a call of the proof's hashes, and 2 n further hashes or requests. | 1394 |
| [`verifier_pins`](Witness/Served.lean#L75) |  | The verifiers of these schemes run the verifier of the slim proof on the statement of (pk, x, y). | 761 |
| [`namedSecret`](Quantum.lean#L14) | [`NamedSecret`](Statement/QuantumKeys.lean#L32) | The quantum bound for a row passes to the VRF whose hashes see (pk, x, y), given the error of hiding with digests and coins without a key. | 1337 |
| [`keyedSecret`](NamedKeyed.lean#L4) | [`KeyedSecret`](Statement/NamedKeyed.lean#L18) | The same where the coins have a key of their own. | 1339 |
| [`keyedVerifier`](NamedKeyed.lean#L5) | [`KeyedVerifier`](Statement/NamedKeyed.lean#L27) | Pin: the verifier there is that of the row with hashed trees, and the coins take the owner's key. | 767 |
| [`keyedLift`](NamedKeyed.lean#L6) | [`KeyedLift`](Statement/NamedKeyed.lean#L31) | Its reduction keeps the quantum queries and layers, with one test for a hash of the proof and the stated numbers of requests and hashes. | 1122 |
| [`keyedHides`](NamedKeyed.lean#L7) | [`KeyedHides`](Statement/NamedKeyed.lean#L43) | With digests, keyed coins and no sent salt the proof of each row with hashed trees hides, below 2^-13 at the work 2^100. | 922 |
| [`rowsLift`](Quantum.lean#L13) | [`RowsLift`](Statement/QuantumServed.lean#L55) | The reductions to the telling game of a row keep the quantum queries and layers, with one test for a hash of the proof and the stated numbers of requests and hashes. | 1161 |
| [`ended`](Quantum.lean#L15) | [`EndedRows`](Statement/EndingRows.lean#L23) | On a running transcript, completeness, uniqueness if the key binds against all owners, and the quantum bound on secrecy hold with each ending that refuses the challenge zero. | 1472 |
| [`idealBridges`](Ideal.lean#L5) | [`ModeBridge`](Statement/Ideal.lean#L41) | For the AES-mode VRF and Ascon's 128-bit form one player bounds the advantage at the real primitive and is bounded at an ideal one, and the AES-sum VRF with AES trees rests on AES-128 as a PRP. | 1833 |
| [`namedOwners`](Ideal.lean#L6) | [`Owners`](Statement/Owners.lean#L16) | The term that uniqueness leaves for an owner that computes the primitive is at most that owner's chance in the game of two openings, with one key for a fork. | 218 |
| [`mode_figures`](Witness/Joins.lean#L37) |  | At 4,170 and 3,799 bytes the player of the AES-mode bridge wins with chance 2^-26 at ideal ciphers. | 1604 |
| [`short_figures`](Witness/Joins.lean#L69) |  | At 3,488 and 3,197 bytes the player of the bridge for Ascon's 128-bit form wins with chance 2^-28 at an ideal permutation. | 1491 |
| [`Joins.sum_figure`](Witness/Joins.lean#L103) |  | At 4,415 bytes the terms beside AES sum to at most 2^-26. | 1497 |
| [`computing_pin`](Witness/Owners.lean#L9) |  | The owner makes each call where the player makes it, and none for the primitive. | 27 |
| [`fork_figure`](Witness/Owners.lean#L17) |  | For the AES-mode VRF the term of a fork is at most a chance that is below 2^-27 at an ideal cipher, for 2^100 calls. | 485 |
| [`ruled_met`](Witness/EndingRows.lean#L13) |  | For the AES-sum row at (9, 115, 17), the points for transcripts and the cut of one hash into ground bits and a challenge exist. | 574 |
| [`shortGame`](ShortGame.lean#L4) | [`ShortGame`](Statement/ShortGame.lean#L43) | For Ascon's 128-bit form and a player that calls the permutation in superposition, the reduction passes these calls on, plays the telling game at Ascon's permutation, and meets the bounds for an ideal one with these calls counted. | 1348 |
| [`short_joined`](Witness/ShortGame.lean#L18) |  | Up to the work 2^100, the distance of the 128-bit form from its simulator is at most the error of hiding, 2^-128, 2^-110 and the advantage at Ascon's permutation, which is at most 2^-11 at an ideal one. | 1443 |
| [`short_hides`](Witness/ShortGame.lean#L55) |  | The premise on hiding holds at both sets of the 128-bit form with hashed trees. | 1079 |
| [`shortBeside_pin`](Witness/ShortGame.lean#L72) |  | At Ascon's permutation the keys and values of the mode are those of the row. | 242 |
| [`inMode_pin`](Witness/ShortGame.lean#L76) |  | A call of the permutation reaches the oracle of the mode, and the reduction is that of the 136-bit form. | 755 |
| [`committed`](Witness/Joint.lean#L61) | [`Committed`](Witness/Joint.lean#L40) | For the AES-sum row at (9, 115, 17) with digests and fresh coins the premises of the quantum bounds hold together, with an error of hiding below 2^-13 up to the work 2^100. | 1548 |
| [`effort`](Witness/Joint.lean#L63) | [`Fits`](../Statement/AsconAnyKey.lean#L19) | An owner with one quantum query and one classical call has an effort. | 124 |
| [`works`](Witness/Joint.lean#L67) |  | The work of the players with one quantum query and a request, with the calls of the reductions, is below 2^100. | 2 |
| [`Met.hashed`](Witness/Met.lean#L68) | [`Hashed`](Witness/Met.lean#L36) | For the AES-sum row at (9, 115, 17) the premises for hashed trees hold together, binding against all owners at ε = 1 only, with the form of its proofs, a tester and an owner with one claim. | 1367 |
| [`Met.ciphered`](Witness/Met.lean#L77) | [`Ciphered`](Witness/Met.lean#L70) | For the same row at (7, 110, 17) the premises for AES trees hold together, again with ε = 1. | 1371 |
| [`bridged`](Witness/Met.lean#L90) | [`Bridged`](Witness/Met.lean#L84) | The premises hold for the AES-sum row at (9, 115, 17), with a tester that makes each kind of call. | 1194 |
| [`listers`](Witness/Met.lean#L101) | [`Listers`](Witness/Met.lean#L94) | In each of three listing games a player with calls of two oracles, a request, a guess and a listed key meets the budget. | 412 |
| [`tables`](Witness/MetTogether.lean#L91) | [`Tables`](Witness/MetTogether.lean#L83) | At each set of the three rows, and at the set within 0.5 ms, there are a tester with each kind of call and owners with one claim in each game of uniqueness. | 1650 |
| [`values`](Witness/MetTogether.lean#L102) | [`Values`](Witness/MetTogether.lean#L95) | For the AES-sum row at (9, 115, 17) the oracles are tables and values are unique up to two openings, which are the premises of the step from values to outputs. | 1242 |
| [`twice`](Witness/MetTogether.lean#L126) | [`Twice`](Witness/MetTogether.lean#L110) | Owners with a quantum query, a classical call and one key meet the counts of the game of two openings, at the AES-sum row and at the three ideal primitives. | 521 |
| [`steadies`](Witness/MetTogether.lean#L145) | [`Steadies`](Witness/MetTogether.lean#L137) | The oracles of the AES-mode row at (9, 115, 17) meet the premise of the step from an owner to the game of two openings. | 667 |
| [`bridges_met`](Witness/MetTogether.lean#L188) | [`Bridges`](Witness/MetTogether.lean#L179) | The premises of the bridges hold for the AES-mode row and Ascon's 128-bit form at nine hashed and seven AES trees, and for the AES-sum row at seven AES trees. | 1548 |
| [`Together.exacts`](Witness/MetTogether.lean#L207) | [`Exacts`](Witness/MetTogether.lean#L203) | At each pair of trees and challenge bits the three rows have finitely many statements and exact circuits. | 729 |
| [`lifts`](Witness/MetTogether.lean#L213) | [`Committed`](Witness/Joint.lean#L40) | For the AES-sum row at (9, 115, 17) the premises of the quantum bounds hold together with the costs of reading a key and hashing an input. | 1551 |
| [`ended_met`](Witness/MetTogether.lean#L221) | [`Ended`](Witness/MetTogether.lean#L216) | Where one hash gives the ground bits and the challenge, the AES-sum row at (9, 115, 17) meets the premises of uniqueness up to two openings and of correctness. | 713 |
| [`keeps`](Witness/MetTogether.lean#L255) | [`Keeps`](Witness/MetTogether.lean#L242) | With digests and keyed coins the AES-sum row at (9, 115, 17) meets the premises of uniqueness and correctness, with owners and a player that looks for a gap. | 1407 |
| [`short_level`](Witness/ShortSecond.lean#L12) |  | At the work 2^119 and 2^64 requests the ideal game of the 128-bit form is bounded by 0.18, and twice its sum with the main term of hiding is below 1/2. | 1308 |
| [`inMode_calls`](Witness/ShortSecond.lean#L30) |  | Hashes, requests and tests reach the same oracles in the game of the mode. | 260 |
| [`sum_read`](Witness/HeadsSecond.lean#L17) |  | Beside AES and a second key, the quantum bound for the AES-sum VRF is at most 2^-12 at the work 2^100 and 1/7 at 2^120. | 1694 |
| [`counts_read`](Witness/HeadsSecond.lean#L30) |  | The counts of the attacker on AES are written out. | 1372 |
| [`binds_read`](Witness/BindsSecond.lean#L11) |  | The six bounds on two openings at ideal primitives are written out. | 588 |
| [`owners_read`](Witness/BindsSecond.lean#L24) |  | The owner of a list of claims is bounded by its own chance of two openings, where each listed key counts. | 185 |
| [`quantum_read`](Witness/BindsSecond.lean#L38) |  | Uniqueness on a running transcript and the four terms of the quantum bound are written out, with each ending that refuses the challenge zero and with hashes of (pk, x, y). | 1557 |
| [`fresh_read`](Witness/BindsSecond.lean#L62) |  | With fresh coins and digests both sets of Ascon's 128-bit form hide at the written error. | 1063 |
| [`players_read`](Witness/BindsSecond.lean#L68) |  | The counts of the player for the AES-sum VRF are written out. | 1448 |
| [`wired`](Witness/MetRest.lean#L16) |  | In the field of nine trees, each key of each of the three rows has, at all hashes, a valid statement and wires that meet the row's circuit. | 716 |
| [`claims_running_any_key`](Witness/ClaimsThird.lean#L11) |  | Uniqueness on a running transcript, for a key that binds against all owners, is written out. | 969 |
| [`claims_runs`](Witness/ClaimsThird.lean#L17) | [`Runs`](Statement/QuantumKeys.lean#L12) | The premise on the sizes of a running transcript is written out field by field. | 54 |
| [`claims_priced`](Witness/ClaimsThird.lean#L22) |  | The premise on priced sets and the error of soundness with hashed trees are written out. | 67 |
