# Theorems of this folder

Design or topic: Honest proofs are accepted.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`accepted`](../Proof/CompleteRun.lean#L223) | [`Accepted`](../Statement/Complete.lean#L33) | With exact tables and correct trees, every proof that the prover returns for a witness is accepted, whatever the hashes are. | 283 |
| [`leanCorrect`](../Proof/CompleteTrees.lean#L112) | [`LeanCorrect`](../Statement/Complete.lean#L40) | Correlated trees sum to the offset and open at every challenge. | 119 |
| [`wholeCorrect`](../Proof/CompleteTrees.lean#L122) | [`WholeCorrect`](../Statement/Complete.lean#L47) | One tree for all groups opens at the challenges whose opening fits. | 115 |
| [`leanAccepts`](Main.lean#L18) | [`LeanAccepts`](../Statement/Complete.lean#L71) | The slim proof accepts its honest proofs on all tables. | 405 |
| [`wholeAccepts`](Main.lean#L20) | [`WholeAccepts`](../Statement/Complete.lean#L73) | So does the proof on one tree. | 413 |
| [`cipherAccepts`](Main.lean#L22) | [`CipherAccepts`](../Statement/Complete.lean#L77) | So does the proof with AES trees. | 390 |
| [`cipherFigure`](Main.lean#L23) | [`CipherFigure`](../Statement/Complete.lean#L96) | With AES trees the bound is at most 2^-1044. | 34 |
| [`leanComplete`](../Proof/CompleteHashed.lean#L134) | [`LeanComplete`](../Statement/Complete.lean#L60) | After q queries an honest slim proof is missing or refused with chance at most min(q + 1, &#124;D&#124;) (1 - p)^counters, where p is the chance that a counter is valid. | 556 |
| [`wholeComplete`](../Proof/CompleteHashed.lean#L138) | [`WholeComplete`](../Statement/Complete.lean#L65) | The same bound holds for the proof on one tree, where a valid counter also needs a short opening. | 568 |
| [`cipherComplete`](../Proof/CompleteCipher.lean#L156) | [`CipherComplete`](../Statement/Complete.lean#L81) | With AES trees and ideal ciphers the chance is at most 2^256 (1 - p)^(2^32), for any number of queries. | 543 |
| [`stallFigures`](../Proof/CompleteFigures.lean#L12) | [`StallFigures`](../Statement/Complete.lean#L88) | At 109 to 128 challenge bits and degree at most 9, all 2^32 counters of one digest fail with chance below 2^-1300. | 5 |
| [`leanFigure`](../Proof/CompleteFigures.lean#L27) | [`LeanFigure`](../Statement/Complete.lean#L92) | With digests of 256 bits the bound for the slim proof is below 2^-1044. | 34 |
| [`hashedStuck`](../Proof/CompleteFigures.lean#L43) | [`HashedStuck`](../Statement/Complete.lean#L100) | The simulator of a hashed form gives up with chance (1 - p)^counters. | 232 |
| [`complete_9_112`](../Witness/Complete.lean#L28) | [`Complete`](../../Nizk/Statement.lean#L156) | The premises hold together at nine trees and 112 bits, and give the bound 2^-1044. | 701 |
| [`cipher_9_112`](../Witness/Complete.lean#L54) |  | The same holds with AES trees. | 711 |
| [`returns`](../Witness/Complete.lean#L65) |  | On some tables the prover returns a proof. | 287 |
| [`gives_up`](../Witness/Complete.lean#L93) |  | If no counter can pass the proof of work, the proof is missing with chance 1. | 449 |
| [`needs_exact`](../Witness/Complete.lean#L133) | [`Graded`](../Statement/Rel.lean#L30) | With tables that do not multiply, an honest proof is refused. | 301 |
| [`trialFigures`](Trials.lean#L23) | [`TrialFigures`](../Statement/Trials.lean#L13) | If 2^32 counters hold s/1.44 times the expected number of trials, all counters of one digest fail with chance at most 2^-s, with either kind of tree. | 48 |
| [`trialSets`](Trials.lean#L49) | [`TrialSets`](../Statement/Trials.lean#L20) | The first four sets of params.json and that of a bare key within 4 ms reach s = 1300, and all sets among which lean.price chooses reach 184. | 6 |
| [`complete_whole`](../Witness/Heap.lean#L93) | [`Formed`](../Statement/Trees.lean#L63) | On the tree of ref.py, with nine further bits and at most 106 seeds, the premises hold together and give the bound (q + 1)/2^173. | 715 |
| [`returns_whole`](../Witness/Heap.lean#L102) |  | On some tables the prover on that tree returns a proof, which is accepted. | 561 |
| [`lean_met`](Witness/Met.lean#L20) | [`Exact`](../Statement/Protocol.lean#L63) | At nine trees and 112 bits the slim proof meets all premises and figures, and the prover returns a proof for a witness on some tables. | 610 |
| [`whole_met`](Witness/Met.lean#L32) | [`Exact`](../Statement/Protocol.lean#L63) | On the tree of ref.py, with 11 groups of 2^11 leaves and at most 106 seeds, the premises hold, and the prover returns a proof for a witness on some tables. | 594 |
| [`cipher_met`](Witness/Met.lean#L38) | [`Exact`](../Statement/Protocol.lean#L63) | With AES trees, at nine trees, 112 bits and commitments of 136 bits, the premises and figures hold, and the prover returns a proof for a product of two bits on some tables. | 573 |
| [`chooser_met`](Witness/Met.lean#L71) |  | On both hashed forms, a player that hashes the salt and names a statement with its witness keeps its count of one call. | 340 |
| [`shapes_met`](Witness/Met.lean#L59) |  | The slim proof at nine trees and 112 bits is a case of the claims on all shapes, and the three forms have proofs. | 728 |
| [`stalled_met`](Witness/Met.lean#L77) |  | At nine trees and 112 bits with a threshold of zero, a simulator and a statement with a witness exist, so giving up has a case. | 467 |
| [`heads_complete`](Witness/HeadsSecond.lean#L10) |  | Pins: the claims on completeness and their figures, written out. | 698 |
| [`heads_forms`](Witness/HeadsSecond.lean#L63) | [`LeanCorrect`](../Statement/Complete.lean#L40) | Pins: what the claims on both forms say. | 645 |
| [`terms_accepts`](Witness/HeadsSecond.lean#L108) | [`Accepts`](../Statement/Complete.lean#L28) | Pins: what acceptance on all tables means. | 243 |
