# Theorems of this folder

Design or topic: The endings of lean.py, lean.c and ref.py: no third hash at degree 2, and one hash with Δ = 0 accepted.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`endPlain`](../Sound/Main.lean#L96) | [`EndPlain`](../Statement/Endings.lean#L96) | The plain ending gives the systems of Statement/Claims.lean. | 665 |
| [`endLawful`](../Sound/Lawful.lean#L124) | [`EndLawful`](../Statement/Endings.lean#L99) | With each ending the prover, the verifier and the simulator keep their counts of calls and guesses. | 682 |
| [`wholeEndExtracts`](../Sound/Main.lean#L76) | [`WholeEndExtracts`](../Statement/Endings.lean#L105) | Theorem 1 holds for each ending, with the same bound. | 727 |
| [`leanEndExtracts`](../Sound/Main.lean#L79) | [`LeanEndExtracts`](../Statement/Endings.lean#L110) | The same for the slim proof with long commitments. | 712 |
| [`leanEndSound`](../Sound/Main.lean#L82) | [`LeanEndSound`](../Statement/Endings.lean#L116) | Theorem 2 holds for each ending. | 717 |
| [`leanEndComplete`](Complete.lean#L8) | [`LeanEndComplete`](../Statement/Endings.lean#L123) | The slim proof is complete for each ending. | 670 |
| [`wholeEndComplete`](Complete.lean#L12) | [`WholeEndComplete`](../Statement/Endings.lean#L126) | The same on one tree. | 683 |
| [`endRunComplete`](Running.lean#L14) | [`EndRunComplete`](../Statement/EndingsQuantum.lean#L49) | Each ending is complete on a running transcript too, with the same bound. | 709 |
| [`endValid`](Complete.lean#L16) | [`EndValid`](../Statement/Endings.lean#L130) | The share of valid counters is the density times the share of challenges that are taken and have an opening. | 57 |
| [`endStuck`](Complete.lean#L17) | [`EndStuck`](../Statement/Endings.lean#L133) | The simulators give up with the chance that all counters of one digest fail. | 422 |
| [`cipherTwoAccepts`](Complete.lean#L20) | [`CipherTwoAccepts`](../Statement/CipherTwo.lean#L14) | With AES trees and no third hash, each proof that the prover returns is accepted. | 392 |
| [`cipherTwoComplete`](Complete.lean#L22) | [`CipherTwoComplete`](../Statement/CipherTwo.lean#L16) | The same form is complete. | 544 |
| [`theoremBTwo`](../CipherSound/Main.lean#L39) | [`SoundTwo`](../Statement/CipherTwo.lean#L32) | Theorem B holds with AES trees and no third hash, for classical and for quantum queries, also where the hashes cover a name. | 726 |
| [`hidesTwo`](../AesHide/Main.lean#L106) | [`HidesTwo`](../AesHide/Statement/Two.lean#L28) | Theorem C holds in the same form against classical queries, with both of its errors. | 701 |
| [`leanEndHides`](Hide.lean#L22) | [`LeanEndHides`](../Statement/Endings.lean#L136) | Theorem 3 holds for each ending. | 751 |
| [`wholeEndHides`](Hide.lean#L29) | [`WholeEndHides`](../Statement/Endings.lean#L141) | The same on one tree. | 764 |
| [`wholeEndHidesShort`](Hide.lean#L40) | [`WholeEndHidesShort`](../Statement/Endings.lean#L147) | The same with derived coins and a short hashed salt. | 752 |
| [`wholeOneAt`](Main.lean#L12) | [`WholeOneAt`](../Statement/EndingsAt.lean#L12) | Theorem 1 with the challenges of ref.py, where the first term is at most 2.25 N/2^128 at its set and at two further sets of crtmask.price. | 749 |
| [`leanTwoAt`](Main.lean#L29) | [`LeanTwoAt`](../Statement/EndingsAt.lean#L20) | Theorem 2 at degree 2 with no third hash, at each printed set. | 753 |
| [`leanTwoFigures`](Main.lean#L42) | [`LeanTwoFigures`](../Statement/EndingsAt.lean#L30) | Completeness with 2^-1044 and Theorem 3 with n/2^1044 + 4N²/2^256 in the same form. | 749 |
| [`Real.gate_holds`](Witness/Two.lean#L16) |  | At 8 trees, 110 bits and degree 2 the premises hold together, for a relation with true and false statements. | 915 |
| [`noThird`](Witness/Two.lean#L93) | [`Brief`](../Sound/Proof/Calls.lean#L10) | With no third hash and constraints in the degree check, 68 calls win. | 690 |
| [`ref_holds`](Witness/One.lean#L37) | [`Extracts`](../../Nizk/Statement.lean#L164) | At the set of ref.py for Ascon the premises of extraction, completeness and hiding hold together. | 932 |
| [`zero_taken`](Witness/One.lean#L98) |  | There an honest proof with Δ = 0 is accepted, and the plain verifier refuses it. | 645 |
| [`pin_verifyAt`](Witness/One.lean#L130) |  | What the verifier of an ending accepts, exactly. | 408 |
| [`pin_chains`](Witness/One.lean#L143) |  | With no third hash the counters are tried at the digest of the last message, and with one hash a counter is one call. | 191 |
| [`pin_top`](Witness/One.lean#L151) |  | At Δ = 0 the homogeneous form keeps the part of top degree. | 6 |
| [`Cipher.gate_holds`](Witness/Aes.lean#L26) | [`True'`](../AesHide/Statement/Meaning.lean#L10) | With AES trees at 8 trees, 110 bits and degree 2, the premises of soundness, hiding and acceptance hold together. | 893 |
| [`gate_complete`](Witness/Aes.lean#L52) |  | There an honest proof fails with chance at most 2^-1044. | 721 |
| [`pin_two`](Witness/Aes.lean#L59) |  | The verifier at degree 2 never calls the third hash, and the plain one does. | 186 |
| [`pin_wrapper`](Witness/Pins.lean#L11) |  | An ending changes the prover and the verifier of a system, and no other part. | 394 |
| [`pin_systemAt`](Witness/Pins.lean#L19) |  | The systems of both forms are these wrappers, and their simulators differ from the plain ones in the choice of the counter alone. | 656 |
| [`pin_chain`](Witness/Pins.lean#L34) |  | The chain of an ending differs from the plain one after the rounds alone. | 144 |
| [`unguessed`](Witness/Unguessed.lean#L50) |  | With derived coins and no guess counted, two queries and one request tell the games apart, at each ending. | 714 |
| [`idle_loses`](Witness/Unguessed.lean#L149) |  | A query that asks for no coins, label, node or leaf does not win. | 709 |
| [`share_levels`](Witness/Twelve.lean#L9) |  | With a hashed salt of 128 bits, t = 4 serves 2^100 hashed statements and not 2^104, and t = 12 serves 2^120. | 0 |
| [`twelve_hides`](Witness/Twelve.lean#L24) |  | At the set of ref.py for Ascon and t = 12 the error of hiding is below 1/6 for 2^120 calls. | 917 |
| [`met_two_sound`](Witness/Met.lean#L28) |  | The premises of Theorem 2 with no third hash hold together at 8 trees, 110 bits and 17-byte commitments. | 360 |
| [`met_two_hides`](Witness/Met.lean#L39) |  | The premises of completeness and Theorem 3 hold together at the same set, for a relation with a statement that is served. | 350 |
| [`met_two_extracts`](Witness/Met.lean#L61) |  | The premises of extraction hold together there with 256-bit commitments. | 331 |
| [`met_one`](Witness/Met.lean#L75) |  | The premises of Theorem 1, completeness and hiding with a short salt hold together at the set of ref.py for Ascon. | 390 |
| [`met_one_hides`](Witness/Met.lean#L92) |  | The premises of Theorem 3 on one tree hold together there with a salt of 256 bits, for a relation with a statement that is served. | 354 |
| [`met_running`](Witness/Met.lean#L119) |  | The premises of completeness on a running transcript hold together at 9 trees and 112 bits, and on the tree of ref.py. | 631 |
| [`met_two`](Witness/Met.lean#L133) |  | With AES trees the premises of Theorems B and C at degree 2 hold together at 8 trees, 110 bits and 17-byte commitments. | 554 |
| [`met_players`](Witness/Met.lean#L158) |  | There a simulator exists, and players with one hash call fit any quantum counts. | 547 |
| [`met_types`](Witness/Met.lean#L174) |  | Simulators exist for each form and ending, and proofs at the sets of lean.py and ref.py. | 543 |
| [`met_namer`](Witness/Met.lean#L169) | [`Calls`](../../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | The same player fits the counts where the hashes cover a name. | 538 |
| [`met_unguessed`](Witness/Met.lean#L51) |  | The premises of the control on guesses hold together at 8 trees and 110 bits. | 272 |
| [`heads_endings`](Witness/HeadsSecond.lean#L13) |  | Pins: counts, soundness and completeness for each ending, written out. | 990 |
| [`heads_endHides`](Witness/HeadsSecond.lean#L71) |  | Pins: hiding for each ending, written out. | 819 |
| [`heads_endAt`](Witness/HeadsSecond.lean#L92) |  | Pins: the claims with the page's numbers, and the listed sets on one tree. | 887 |
| [`terms_endings`](Witness/HeadsSecond.lean#L127) | [`Ok`](../Statement/Endings.lean#L61) | Pins: what each ending asks and takes. | 64 |
