# Theorems of this folder

Design or topic: The VRF of the crate against quantum queries, for many owners.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`crateQuantum`](Main.lean#L7) | [`CrateQuantum`](Statement.lean#L102) | For m uncorrupted owners under one set, δ is at most the root of 4d + 1 times the sum of the named predictor's chance in the game for m owners and the error of hiding, plus (2m + C(m, 2))/2^128. | 1739 |
| [`crateTester`](Main.lean#L8) | [`CrateTester`](Statement.lean#L115) | The advantage of a quantum tester against m owners is at most two such roots, for two named players with its counts, plus twice the error of keys. | 1652 |
| [`predictorLifts`](Main.lean#L9) | [`PredictorLifts`](Statement.lean#L106) | The predictor has the counts of the one for one owner, with the calls for the keys m times. | 1543 |
| [`crateLands`](Main.lean#L10) | [`CrateLands`](Statement/Ideal.lean#L42) | An attacker that calls the permutation is a case when it computes Ascon's, and the predictor with these calls passed on has the same chance and the counts of the ideal bound for m owners. | 1507 |
| [`crateJoined`](Main.lean#L11) | [`CrateJoined`](Statement/Ideal.lean#L57) | At an ideal permutation the predictor's chance and the error of hiding add to at most 499W/2^128 + z + m&#124;X&#124;/2^320, where z is 2^-34 for 2^64 requests and 2^-54 for 2^32, and δ is at most that root with what Ascon's permutation adds, plus the error of keys. | 1805 |
| [`testerJoined`](Main.lean#L12) | [`TesterJoined`](Statement/Ideal.lean#L76) | The advantage of a tester that calls the permutation is at most two such roots, for two named players, plus twice the error of keys. | 1716 |
| [`joinedApplied`](Main.lean#L13) | [`JoinedApplied`](Witness/Joined.lean#L15) | At the three sets an attacker with a layer on the permutation, one on H′ and a request to each of two owners meets all premises of the figure, whose claims read as written out. | 1785 |
| [`testerApplied`](Main.lean#L14) | [`TesterApplied`](Witness/Joined.lean#L53) | For a tester with two layers, a request to one owner and a challenge at another, the figure and the counts of both predictors read as written out. | 1742 |
| [`applied`](Main.lean#L15) | [`Applied`](Witness/Pins.lean#L20) | At the three sets an attacker with one layer and a request to each of two owners meets the premises, and the bound and the counts read as written out. | 1757 |
| [`sums`](Main.lean#L16) | [`Sums`](Witness/Pins.lean#L43) | The error of keys is 2^-127 for one owner, at most 2^-64 up to 2^32 owners and above 1/4 at 2^64, and the tester's bound reads as written out for two owners. | 1652 |
| [`crowd_void`](Witness/Crowd.lean#L6) |  | For inputs of 32 bytes, the two roots of the tester's figure at an ideal permutation reach 1/2 from (4d + 1)m = 2^60 on and 1 from 2^62 on, whatever the queries. | 153 |
| [`probedPins`](Main.lean#L17) | [`ProbedPins`](Witness/Pins.lean#L57) | Tests and checks pass just for the owner they name, a value that its owner gave does not win, and the keys are independent. | 471 |
| [`branches`](Main.lean#L18) | [`Branches`](Witness/Pins.lean#L82) | A call of H′ or for a salt is a guess for the owner of its key, and requests, tests and checks go to the owner they concern. | 1221 |
| [`bytesQuantum`](MainBytes.lean#L4) | [`ManyQuantum`](Statement/Bytes.lean#L17) | For m owners of the crate on bytes, δ is at most the root of crateQuantum plus the error of keys, and a tester's advantage two such roots plus twice that error. | 2069 |
| [`bytesJoined`](MainBytes.lean#L5) | [`ManyJoined`](Statement/Bytes.lean#L30) | The figures of crateJoined and testerJoined for m owners hold on bytes, for attackers that call Ascon's permutation. | 2142 |
| [`bytesApplied`](MainBytes.lean#L6) | [`BytesApplied`](Witness/BytesThird.lean#L21) | At the three sets an attacker and a tester on bytes with two layers and a message to each of two owners meet the premises, fail smaller counts, and the bounds read as written out. | 2156 |
| [`written`](Main.lean#L19) | [`Written`](Witness/Read.lean#L11) | For any number of owners and all counts, the bounds, the figure at both numbers of requests and the error of keys read as written out. | 1892 |
| [`wrappers`](Main.lean#L20) | [`Wrappers`](Witness/Read.lean#L50) | The game is the crate's for m owners, a padded check reads the key and pads of the entry it names, and the predictor only runs the attacker, with each branch as written. | 1463 |
