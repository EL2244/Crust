# Theorems of this folder

Design or topic: Extraction and soundness of the proofs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`wholeExtracts`](Main.lean#L92) | [`WholeExtracts`](../Statement/Claims.lean#L70) | Theorem 1 with free parameters: extraction on one tree, beside simulated proofs and for many checks. | 641 |
| [`leanExtracts`](Main.lean#L93) | [`LeanExtracts`](../Statement/Claims.lean#L76) | The same for the slim proof with long commitments. | 630 |
| [`leanSound`](Main.lean#L94) | [`LeanSound`](../Statement/Claims.lean#L85) | Theorem 2 with free parameters: soundness of the slim proof with short commitments, beside simulated proofs. | 634 |
| [`wholeExtractsSharp`](Main.lean#L69) | [`WholeExtractsSharp`](../Statement/Sharp.lean#L12) | In Theorem 1, of the honest calls only those for challenges and the digests after them pay for lucky challenges. | 642 |
| [`leanExtractsSharp`](Main.lean#L70) | [`LeanExtractsSharp`](../Statement/Sharp.lean#L17) | The same for the slim proof with long commitments. | 631 |
| [`leanSoundSharp`](Main.lean#L71) | [`LeanSoundSharp`](../Statement/Sharp.lean#L23) | The same for Theorem 2, where bad salts and ambiguous twigs cost N/2^134. | 636 |
| [`leanLawful`](Lawful.lean#L127) | [`LeanLawful`](../Statement/Claims.lean#L64) | The slim proof's prover, verifier and simulator keep their counts of calls and guesses. | 525 |
| [`wholeLawful`](Lawful.lean#L129) | [`WholeLawful`](../Statement/Claims.lean#L66) | The same for the proof on one tree. | 535 |
| [`theorem1`](Figures.lean#L9) | [`WholeAt`](../Statement/Numbers.lean#L30) | Theorem 1 at the page's sizes. | 663 |
| [`theorem1_lean`](Figures.lean#L10) | [`LeanLongAt`](../Statement/Numbers.lean#L39) | The same for the slim proof with 256-bit commitments. | 655 |
| [`theorem2`](Figures.lean#L11) | [`LeanAt`](../Statement/Numbers.lean#L60) | Theorem 2 with 1.03 N/2^128, for any fitting trees and at each printed set. | 683 |
| [`grinds`](Numbers.lean#L115) | [`Grinds`](../Statement/Numbers.lean#L67) | The counter test of lean.py has the density that Theorem 2 asks. | 34 |
| [`contrast`](Figures.lean#L14) |  | One cheat loses against a small instance, and wins with no line check, a salt of one value or commitments of one value. | 617 |
| [`cheat_calls`](Witness/Broken.lean#L177) | [`Calls`](../../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | The cheat makes at most 71 calls. | 309 |
| [`sound`](Figures.lean#L12) | [`SoundAt`](../Statement/Numbers.lean#L49) | The slim proof at 9 trees and 112 bits is sound. | 833 |
| [`lean_sound`](Witness/Real.lean#L56) | [`SoundAt`](../Statement/Numbers.lean#L49) | The premises of Theorem 2 hold at 9 trees and 112 bits, where 2^64 calls win with chance below 2^-63. | 856 |
| [`lean_extracts`](Witness/Real.lean#L65) | [`Extracts`](../../Nizk/Statement.lean#L164) | The premises of extraction hold for the slim proof with 256-bit commitments. | 828 |
| [`whole_extracts`](Witness/Real.lean#L95) | [`Extracts`](../../Nizk/Statement.lean#L164) | The premises of Theorem 1 hold at 11 groups of 2^11 leaves. | 840 |
| [`holds_one`](Witness/Real.lean#L23) | [`Holds`](../Statement/Rel.lean#L39) | The relation of these instances has a true statement. | 35 |
| [`exists_false`](Witness/Real.lean#L31) |  | It also has a false one. | 102 |
| [`round_false`](Witness/Real.lean#L126) | [`False`](../Statement/Rel.lean#L55) | A relation with a further round has doomed and free statements. | 45 |
| [`lean_complete`](Witness/Honest.lean#L34) | [`Complete`](../../Nizk/Statement.lean#L156) | At the same instance honest proofs are accepted. | 751 |
| [`pin_verify`](Witness/Pins.lean#L14) |  | What the verifier accepts, exactly. | 342 |
| [`pin_extract`](Witness/Pins.lean#L26) |  | The extractor returns witnesses only. | 328 |
| [`pin_reads`](Witness/Pins.lean#L29) |  | The extractor returns nothing without seeds in its list. | 328 |
| [`pin_same`](Witness/Pins.lean#L39) |  | With fixed messages a statement is new exactly if it was not simulated. | 337 |
| [`pin_empty_lean`](Witness/Pins.lean#L64) |  | The slim extractor gets nothing from an empty list. | 502 |
| [`pin_empty_whole`](Witness/Pins.lean#L66) |  | The same on one tree. | 513 |
| [`pin_roundErr`](Witness/Pins.lean#L69) |  | The round error is the largest of four shares. | 36 |
| [`pin_room`](Witness/Pins.lean#L72) | [`Room`](../Statement/Claims.lean#L23) | A salt of one value, or a bare salt, leaves no room. | 5 |
| [`first_extracts`](Witness/Page.lean#L19) | [`Extracts`](../../Nizk/Statement.lean#L164) | Theorem 1 applies with all constraints in the degree check, the statement in the first digest and a 128-bit salt. | 808 |
| [`two_sound`](Witness/Page.lean#L34) | [`SoundAt`](../Statement/Numbers.lean#L49) | Theorem 2 applies at degree 2. | 837 |
| [`pin_same_late`](Witness/Pins.lean#L41) |  | Statements that the hashes do not tell apart are the same if one answer carries both or the prover runs once. | 328 |
| [`pin_late`](Witness/Pins.lean#L49) | [`Carries`](../Statement/System.lean#L56) | Late statements stay apart with fresh coins, and are all the same with derived coins. | 341 |
| [`pin_bounds`](Witness/Pins.lean#L55) |  | The bounds of Theorems 1 and 2, written out. | 4 |
| [`pin_nc`](Witness/Pins.lean#L60) |  | The first term charges all q calls of the adversary, 4 for a simulated proof and 6 for a check, where these make up to 213,632 calls. | 247 |
| [`at_sets`](Witness/Sets.lean#L12) | [`Exact`](../Statement/Protocol.lean#L63) | At each set among which lean.price chooses, the tables of the crate are exact and an instance meets Theorem 2. | 849 |
| [`met_short`](Witness/Met.lean#L16) |  | The premises of Theorem 2 hold together at 9 trees, 112 bits and 17-byte commitments, with the margins of Lemma 2. | 333 |
| [`met_long`](Witness/Met.lean#L28) |  | The premises of Theorem 1 hold together for the slim proof at 9 trees, 112 bits and 256-bit commitments. | 317 |
| [`met_whole`](Witness/Met.lean#L35) |  | The premises of Theorem 1 hold together on one comb-shaped tree of 11 groups of 2^11 leaves, at 121 bits and 11 further bits. | 327 |
| [`met_run`](Witness/Met.lean#L74) |  | At 9 trees and 112 bits some tables give an honest proof that the verifier accepts. | 701 |
| [`met_types`](Witness/Met.lean#L82) |  | Proofs, simulators and records of simulated proofs exist at these sizes, in both forms. | 576 |
| [`met_two`](Witness/Met.lean#L92) | [`Flat`](../Statement/Numbers.lean#L11) | The premises on the relation hold at degree 2. | 302 |
| [`met_round`](Witness/Met.lean#L118) |  | The premises on the relation hold together with one further round of error 2^-128, at 9 trees and 112 bits. | 331 |
| [`heads_free`](Witness/HeadsSecond.lean#L11) |  | Pins: Theorems 1 and 2 with free parameters and the counts of calls, written out. | 717 |
| [`heads_page`](Witness/HeadsSecond.lean#L57) |  | Pins: the same at the page's numbers. | 751 |
| [`terms_page`](Witness/HeadsSecond.lean#L85) |  | Pins: terms and conditions that these claims name. | 664 |
| [`terms_calls`](Witness/HeadsSecond.lean#L128) |  | Pins: the numbers nv and np that bound the calls of the verifier, the simulator and the prover. | 42 |
| [`terms_rel`](Witness/HeadsSecond.lean#L141) |  | Pins: what is asked of constraints and of rounds. | 42 |
| [`terms_outer`](Witness/HeadsSecond.lean#L169) |  | Pins: what is asked of a relation on top of the constraints, and both forms of message read a string as it is. | 84 |
| [`pin_reader`](Witness/ReaderSecond.lean#L10) |  | The extractor returns what is read from the string of a group, summed from seeds in its list. | 328 |
| [`pin_seed`](Witness/ReaderSecond.lean#L27) |  | A seed is found only in a query for its leaf whose answer has the commitment. | 226 |
