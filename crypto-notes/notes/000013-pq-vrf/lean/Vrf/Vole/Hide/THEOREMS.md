# Theorems of this folder

Design or topic: Zero knowledge of the proofs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`leanHides`](Main.lean#L15) | [`LeanHides`](../Statement/Claims.lean#L93) | Theorem 3 with free parameters: the slim proof shows only its further messages, up to a right guess at the offset. | 665 |
| [`wholeHides`](Main.lean#L16) | [`WholeHides`](../Statement/Claims.lean#L98) | The same on one tree, with t q over the number of seeds. | 676 |
| [`wholeHidesShort`](Main.lean#L17) | [`WholeHidesShort`](../Statement/Claims.lean#L103) | The same with derived coins and a short hashed salt, which up to t statements share. | 663 |
| [`leanHidesDirect`](Main.lean#L13) | [`LeanHidesDirect`](../Statement/Direct.lean#L17) | Theorem 3 for every relation whose further messages follow from the statement. | 668 |
| [`wholeHidesDirect`](Main.lean#L14) | [`WholeHidesDirect`](../Statement/Direct.lean#L23) | The same on one tree. | 679 |
| [`directCases`](Main.lean#L10) | [`DirectCases`](../Statement/Direct.lean#L37) | Messages in the statement and fixed messages are such relations. | 73 |
| [`leanHidesAt`](Main.lean#L18) | [`LeanHidesAt`](../Statement/Direct.lean#L30) | Theorem 3 with the page's numbers: n/2^1044 + 4N²/2^256, with one guess a query. | 657 |
| [`parts`](../Proof/ExplainParts.lean#L21) | [`Parts`](../Statement/Explain.lean#L78) | The prover and the simulator are made of the parts in Statement/Explain.lean. | 330 |
| [`oneToOne`](../Proof/ExplainOne.lean#L56) | [`OneToOne`](../Statement/Explain.lean#L107) | On any tables the simulator's draws with the left-over coins and the hidden entries determine each other. | 217 |
| [`explains`](../Proof/ExplainAlg.lean#L175) | [`Explains`](../Statement/Explain.lean#L111) | On tables that hold the hidden entries the prover sends the simulated proof. | 270 |
| [`leanOpens`](../Proof/Hide/TreeLean.lean#L96) | [`LeanOpens`](../Statement/Explain.lean#L131) | Openings of the correlated trees and their hidden entries determine each other. | 123 |
| [`wholeOpens`](../Proof/Hide/VeilWhole.lean#L109) | [`WholeOpens`](../Statement/Explain.lean#L172) | On one tree a uniform opening with left-over seeds has the law of uniform tops with fresh answers. | 300 |
| [`zkOfFresh`](Main.lean#L36) | [`FreshZk`](../Statement/Fresh.lean#L31) | A fresh string with spread η gives zero knowledge at a cost of t q η. | 485 |
| [`freshHeadAt`](Main.lean#L29) | [`FreshHeadAt`](../Statement/Fresh.lean#L55) | The slim proof with 128 fresh bits first and fresh coins is zero knowledge, up to the chance that more than t proofs send the same nonce. | 661 |
| [`hides_derived`](../Witness/HideFresh.lean#L9) | [`Hides`](../../Nizk/Statement.lean#L158) | The premises hold together at nine trees and 112 bits with derived coins. | 821 |
| [`hides_fresh`](../Witness/HideFresh.lean#L14) | [`Hides`](../../Nizk/Statement.lean#L158) | The same with fresh coins and a sent nonce of 256 bits. | 824 |
| [`hides_whole`](../Witness/HideFresh.lean#L94) | [`Hides`](../../Nizk/Statement.lean#L158) | The premises hold together on one tree, with 128 sent bits and t = 4. | 836 |
| [`hides_short`](../Witness/HideFresh.lean#L111) | [`Hides`](../../Nizk/Statement.lean#L158) | The same with derived coins and a salt of 128 bits. | 835 |
| [`served`](../Witness/Hide.lean#L16) |  | A request is served in the instance. | 271 |
| [`two_proofs`](../Witness/Hide.lean#L40) |  | Two proofs from one salt and one tree give the witness. | 199 |
| [`offset_zero`](../Witness/Hide.lean#L77) |  | With offset zero one request and no query tell the games apart, if the forms of some products add up to zero. | 472 |
| [`needs_offset`](../Witness/Hide.lean#L164) | [`Exact`](../Statement/Protocol.lean#L63) | All other premises hold in an instance that does not hide at offset zero. | 684 |
| [`fresh_served`](../Witness/Fresh.lean#L12) |  | The premises of zkOfFresh on the relation hold together. | 136 |
| [`fixed_not_spread`](../Witness/Fresh.lean#L17) |  | A string that the request fixes has no spread. | 59 |
| [`zero_not_zk`](../Witness/Fresh.lean#L22) |  | With offset zero the proof is not zero knowledge, under the same condition. | 466 |
| [`zk_fresh`](../Witness/HideFresh.lean#L36) |  | At nine trees and 112 bits, with a constraint on the witness, a fresh head and a sent nonce of 256 bits give zero knowledge. | 820 |
| [`zk_nonce`](../Witness/HideFresh.lean#L65) |  | A sent nonce of 128 bits serves at t = 4, with a term below 2^-192 for 2^64 proofs, and with no nonce that term is at least 1 for more than t proofs. | 825 |
| [`pin_simulator`](../Witness/Guesses.lean#L13) |  | The simulator's state, the points that it answers and its replies, written out. | 328 |
| [`pin_guess`](../Witness/Guesses.lean#L28) |  | A guess names a simulated proof and is read from the query beside that proof. | 328 |
| [`pin_labels`](../Witness/Guesses.lean#L39) |  | The labels that the simulator notes are those that the verifier hashes. | 154 |
| [`pin_hashed`](../Witness/Guesses.lean#L52) |  | The hashed simulators program the counters at the last digest alone, and read coins, labels and the hidden path as guesses. | 226 |
| [`pin_leanGuess`](../Witness/Guesses.lean#L73) |  | What the simulators of the slim proof count as a guess, exactly. | 347 |
| [`pin_wholeGuess`](../Witness/Guesses.lean#L92) |  | On one tree the coins and the labels alone count. | 351 |
| [`pin_outer`](../Endings/Witness/Pins.lean#L40) |  | In both forms of message the secret is the cut witness, and a guess is taken as it is. | 62 |
| [`lean_met`](Witness/Met.lean#L11) | [`Direct`](../Statement/Direct.lean#L10) | All premises of the slim claims hold side by side at nine trees and 112 bits with derived coins, those on the page's numbers too, and a request is served. | 856 |
| [`whole_met`](Witness/Met.lean#L28) | [`Exact`](../Statement/Protocol.lean#L63) | The premises of the claims for one tree hold at 11 groups of 2^11 leaves, for fresh coins and for derived coins with a salt of 128 bits, and a request is served. | 329 |
| [`fresh_met`](Witness/Met.lean#L48) |  | The premises of zero knowledge from a fresh head of 128 bits hold at nine trees and 112 bits, with a constraint on the witness and the bound on hiding. | 876 |
| [`explains_met`](Witness/Met.lean#L85) |  | At nine trees and 112 bits some draws of the simulator have their hidden entries in tables with one value for each oracle. | 562 |
| [`opens_met`](Witness/Met.lean#L99) |  | Some opening of the correlated trees has its hidden inner nodes in these tables. | 343 |
| [`members`](Witness/Met.lean#L69) |  | Simulators, proofs and simulated proofs exist at these sizes, and a fixed string has the spread 1. | 626 |
| [`wholeOpens_met`](Witness/Met.lean#L118) |  | On one tree of 11 groups of 2^11 leaves an opening is too long if no seed is allowed, fits into 2^15 seeds, and has its hidden nodes in some tables. | 348 |
| [`whole_stuck`](Witness/Met.lean#L132) |  | On that tree no counter serves with chance 2^-1300 at most, for fresh and for derived coins. | 517 |
| [`numberingSpelled`](Witness/HeadsSecond.lean#L10) |  | Pin: the reduction for fresh strings on each kind of call, and its premises. | 83 |
| [`freshSpelled`](Witness/HeadsSecond.lean#L21) |  | Pin: the three parts of the claim on fresh strings. | 478 |
| [`atSpelled`](Witness/HeadsSecond.lean#L28) |  | Pin: Theorem 3 at the page's numbers, with one guess a query. | 647 |
| [`directSpelled`](Witness/HeadsSecond.lean#L37) |  | Pin: Theorem 3 with free parameters, in both forms. | 726 |
| [`leakSpelled`](Witness/ClaimsThird.lean#L8) |  | Pin: Theorem 3 for messages in the statement, in both forms and with a short hashed salt. | 724 |
| [`apartSpelled`](Witness/ClaimsThird.lean#L26) | [`Unkeyed`](../Statement/Claims.lean#L21) | Pin: what keeps proofs apart for fresh and for derived coins, and the term for shared salts. | 18 |
| [`three_zero`](../Witness/Hide.lean#L185) |  | In all tables on the crate's places the forms of three products add up to zero. | 177 |
| [`zero_at_tables`](../Witness/Hide.lean#L199) | [`Exact`](../Statement/Protocol.lean#L63) | At nine trees and 112 bits that attack wins but for 2^-11. | 825 |
