# Theorems of this folder

Design or topic: Soundness against quantum queries.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`adaptive`](Main.lean#L7) | [`Running`](../Statement/Quantum.lean#L42) | Adaptive soundness for any public-coin proof beside any side world: W max(ε_leaf, ε) on a running transcript, and W ε_leaf plus one bound on chains (Vrf.Select.chains) at the largest share with digests. | 251 |
| [`adaptiveIdeal`](Main.lean#L9) | [`RunningIdeal`](../Statement/QuantumIdeal.lean#L18) | The same two bounds where an ideal primitive gives the leaves and a planting in it covers ambiguous commitments. | 264 |
| [`cipherLeaves`](Main.lean#L18) | [`CipherLeaves`](../Statement/QuantumIdeal.lean#L62) | With leaves from an ideal cipher, two blocks under the seed, on any trees that the cipher grows, and hashed labels and challenges, both bounds hold with ε_leaf = r/N for N blocks. | 492 |
| [`wholeQuantum`](Main.lean#L20) | [`WholeQuantum`](../Statement/Quantum.lean#L92) | The proof on one tree accepts a false statement with these chances against quantum queries, and with W/2^128 at 128-bit seeds and 256-bit commitments on a running transcript if d·2^128 ≤ 2^(b + g), which the set of ref.py misses by about one bit. | 528 |
| [`wholeQuantumBits`](Main.lean#L22) | [`WholeQuantumBits`](../Statement/Quantum.lean#L113) | With g further bits the share of a round is max(2^(3b - 512)/6, 2^-128, d/2^(b + g)), for both chains. | 516 |
| [`leanQuantum`](Main.lean#L24) | [`LeanQuantum`](../Statement/Quantum.lean#L98) | The slim proof has ε_leaf = 2^-134 with commitments of 136 bits or more, and error W/2^128 on a running transcript, whose points hold whole transcripts of bounded length, at each set among which lean.price chooses. | 535 |
| [`pinnedValue`](Main.lean#L26) | [`Pinned`](../Statement/Pinned.lean#L44) | An accepted value other than v* is a false statement for a named reduction with counted calls or has an ambiguous public key, and the bounds pass to the soundness game of Vrf.Nizk. | 557 |
| [`pinnedSound`](Main.lean#L27) | [`PinnedBy`](../Statement/Pinned.lean#L51) | A list of claims holds a wrong value with chance at most the quantum bound on soundness, at the calls that check them, plus the chance of an ambiguous public key. | 376 |
| [`leanSystemAt`](Main.lean#L28) | [`LeanSystemAt`](../Statement/Quantum.lean#L119) | For Boolean lists of polynomials the slim proof with digests accepts a statement with no witness with chance at most W/2^134 plus the bound on chains at 2^-128. | 677 |
| [`wholeEndQuantum`](Main.lean#L12) | [`WholeEndQuantum`](../Statement/EndingsQuantum.lean#L57) | The bounds for one tree hold for each ending, on both chains, and at the set of ref.py and two further sets of crtmask.price the share is at most 2.25/2^128. | 564 |
| [`leanEndQuantum`](Main.lean#L14) | [`LeanEndQuantum`](../Statement/EndingsQuantum.lean#L63) | The bounds for the slim proof hold for each ending, with W/2^128 on a running transcript, also at the density of one hash of 64 + b bits. | 569 |
| [`cipherEndLeaves`](Main.lean#L11) | [`CipherEndLeaves`](../Statement/EndingsIdeal.lean#L9) | The bounds for leaves from an ideal cipher hold for each ending. | 522 |
| [`endGames`](Main.lean#L16) | [`EndPlainQuantum`](../Statement/EndingsQuantum.lean#L39) | The plain ending gives the earlier chains and game, and the bound for an ending passes to the soundness game of Vrf.Nizk and to a pinned value. | 700 |
| [`joint`](Witness/Endings.lean#L37) |  | At degree 9, with a third hash and one hash of 176 bits that refuses the challenge zero, the premises of soundness and of hiding hold. | 1068 |
| [`least`](Witness/Endings.lean#L28) |  | At 9 trees and 112 bits, with no third hash and one hash of 176 bits, the premises hold and the error is W/2^128. | 705 |
| [`two`](Witness/Endings.lean#L51) | [`QSound`](../Statement/Quantum.lean#L67) | The premises hold for lean.py at degree 2 with digests. | 674 |
| [`one`](Witness/Endings.lean#L57) | [`QSound`](../Statement/EndingsQuantum.lean#L24) | The premises hold at ref.py's set for Ascon, where the challenge zero is taken. | 696 |
| [`cipherOne`](Witness/Endings.lean#L77) |  | The premises for leaves from a cipher hold with one hash for the counter. | 499 |
| [`needs_ok`](Witness/Endings.lean#L67) |  | With no third hash and constraints in the degree check, 68 calls win with chance above 1 - 2^-20. | 507 |
| [`pin_running`](Witness/Endings.lean#L108) |  | On a running transcript each ending hashes the stated transcript, and a counter with one hash is one call. | 212 |
| [`digests`](Witness/Forms.lean#L19) | [`QSound`](../Statement/Quantum.lean#L67) | At 9 trees, 112 bits and 17-byte commitments all premises hold, and the bound with digests is below 2^-6 at the work 2^120. | 657 |
| [`running`](Witness/Forms.lean#L37) | [`QSound`](../Statement/Quantum.lean#L67) | The same set has a running transcript, with error W/2^128. | 664 |
| [`work_at`](Witness/Forms.lean#L44) |  | At 2^30 queries in 2^30 rounds that error is below 2^-65. | 250 |
| [`falsity`](Witness/Forms.lean#L14) |  | The relation there has false statements and true ones. | 249 |
| [`oneTree`](Witness/Forms.lean#L53) | [`QSound`](../Statement/Quantum.lean#L67) | One tree at 121 bits, 9 further bits and a 128-bit salt meets the premises, with the share 9/2^130. | 673 |
| [`cipherTree`](Witness/Cipher.lean#L25) |  | The premises for leaves from a cipher hold together at 128-bit blocks and 96-bit salts. | 477 |
| [`broken`](Witness/Forms.lean#L70) | [`QSound`](../Statement/Quantum.lean#L67) | With no line check, a salt of one value or commitments of one value, 71 calls win with chance above 1 - 2^-20. | 484 |
| [`unbroken`](Witness/Forms.lean#L76) | [`QSound`](../Statement/Quantum.lean#L67) | The unbroken instance has a bound below 2^-20 at those calls. | 484 |
| [`cheats_pin`](Witness/Small.lean#L10) |  | The attacker wins exactly by an output that is accepted and untrue. | 25 |
| [`sees_needed`](Witness/Small.lean#L41) | [`Ok`](../Statement/Quantum.lean#L26) | The bound fails if the transcript is read from points that the verifier does not call. | 109 |
| [`pinned_terms`](Witness/Small.lean#L67) | [`Ok`](../Statement/Pinned.lean#L21) | Each of the two terms for a pinned value is needed, and the true value is not wrong. | 84 |
| [`heads_quantum`](Witness/HeadsSecond.lean#L10) |  | Pins: adaptive soundness for any public-coin proof and for the hashed forms, written out. | 891 |
| [`heads_endQuantum`](Witness/HeadsSecond.lean#L80) |  | Pins: the same for each ending. | 826 |
| [`terms_games`](Witness/HeadsSecond.lean#L127) |  | Pins: the games and their bounds. | 453 |
| [`heads_ideal`](Witness/HeadsSecond.lean#L151) |  | Pins: the claims on leaves from an ideal primitive and on a pinned value, written out. | 658 |
| [`terms_ciphered`](Witness/HeadsSecond.lean#L233) |  | Pins: the form with leaves from a cipher passes each call on, and changes nothing else. | 175 |
| [`terms_pinned`](Witness/HeadsSecond.lean#L258) | [`Ok`](../Statement/Pinned.lean#L21) | Pins: the premises, the true value, the reduction and the ambiguous keys of a pinned value, on any oracles. | 74 |
| [`terms_coin`](Witness/HeadsSecond.lean#L291) |  | Pins: the premises and the game of a public-coin proof. | 110 |
| [`terms_coinIdeal`](Witness/HeadsSecond.lean#L315) |  | Pins: the same beside an ideal primitive. | 69 |
| [`pinned_slim`](Witness/PinnedSecond.lean#L43) |  | Witness: the bound for a pinned value holds on the slim proof at 9 trees and 112 bits, beside any steady side world of tables, so its premises hold together. | 700 |
| [`cheatsIdeal_pin`](Witness/Pins2.lean#L8) |  | Pins: beside ideal tables, the attacker wins exactly by an output that is accepted and untrue. | 59 |
| [`met_lean`](Witness/Met.lean#L30) |  | The premises for the slim proof hold together at 9 trees, 112 bits and 17-byte commitments, with points that hold whole transcripts. | 510 |
| [`met_whole`](Witness/Met.lean#L41) |  | The premises for one tree hold together at 121 bits and degree 9, with such points and 9 or 11 ground bits. | 328 |
| [`met_adaptive`](Witness/Met.lean#L119) | [`runAt`](Witness/Met.lean#L102) | The verifier of the slim proof at 9 trees and 112 bits meets the premises of adaptive soundness for any public-coin proof, on both chains. | 659 |
| [`met_cipher`](Witness/Met.lean#L178) | [`CipherMet`](Witness/Met.lean#L162) | The premises for leaves from a cipher hold together at 128-bit blocks, 32 groups of two leaves, a field of 2^32 elements and a relation with no witness bits, on both chains, for the plain ending and for one hash. | 421 |
| [`met_ideal`](Witness/Met.lean#L271) | [`runIdealAt`](Witness/Met.lean#L219) | The same instance meets the premises of adaptive soundness with an ideal primitive, on both chains, with a round error of at most 2^-30 and a false statement. | 606 |
| [`met_pinned`](Witness/Met.lean#L316) |  | The premises for a pinned value hold together with the slim proof at 9 trees and 112 bits as the check and its bound with digests, for a key of one bit. | 729 |
| [`met_players`](Witness/Met.lean#L343) | [`Tabled`](../../../../../000001-threshold-ml-dsa/lean/Quantum/Lift/Statement/Lift.lean#L31) | Players with one hash or cipher call exist against each form, chain and ending at these sizes. | 728 |
| [`met_system`](Witness/Met.lean#L359) | [`Dooms`](../Statement/System.lean#L53) | The premises under which the bounds pass to Vrf.Nizk hold together at 112 bits, and with no third hash at 110 bits, with the bound for digests. | 739 |
| [`met_reads`](Witness/Met.lean#L372) |  | The verifier that reads both points accepts on each table. | 19 |
| [`met_doubled`](Witness/Met.lean#L283) | [`doubled`](Witness/Met.lean#L216) | Under the cipher that is the identity for all keys, two seeds give one commitment. | 54 |
| [`met_controls`](Witness/Met.lean#L366) | [`QSound`](../Statement/Quantum.lean#L67) | The four broken proofs meet the bound 1, so the premises of the controls hold. | 514 |
| [`terms_chain`](Witness/ClaimsThird.lean#L7) |  | Pin: the bound on chains that the claims with digests name. | 2 |
