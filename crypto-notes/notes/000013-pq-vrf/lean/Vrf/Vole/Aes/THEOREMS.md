# Theorems of this folder

Design or topic: The AES trees are sound for an ideal cipher.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`count`](Main.lean#L6) | [`Count`](Statement/Count.lean#L52) | For independent uniform permutations, and for one ideal AES-128 under keys derived by an ideal AES-256, every first message has at most the product of Lemma B's bounds, one of them replaced by 6M N, of pairs of challenge and tags, except with the listed chance. | 249 |
| [`crate`](Main.lean#L7) | [`Crate`](Statement/Count.lean#L62) | The crate's three sets have at most 2^122.5, 2^128 and 2^118.7 such pairs, except with chance 2^-140 a salt. | 227 |
| [`sets`](Main.lean#L8) | [`Sets`](Statement/Count.lean#L64) | The rows of calc.out with AES trees and at least 1 ms of proving have at most 2^126.3. | 228 |
| [`quick`](Main.lean#L9) | [`Quick`](Statement/Count.lean#L67) | The sets within 0.5 ms have at most 2^128.8, with commitments of 19 and 17 bytes. | 227 |
| [`edge`](Main.lean#L10) | [`Edge`](Statement/Count.lean#L69) | Up to 12 trees and 116 challenge bits have at most 2^128.8 with commitments of 17 bytes or more, for an even split into trees of 2^3 to 2^22 leaves. | 227 |
| [`inUse`](Main.lean#L11) | [`InUse`](Statement/Count.lean#L78) | The count holds for the proof of lean.c and the crate, under each salt and for all hashes. | 333 |
| [`used`](Main.lean#L12) | [`Used`](Statement/Count.lean#L83) | The same at a parameter set, with 2^B pairs and chance 2^-140. | 337 |
| [`crate_exists`](Witness/Points.lean#L28) |  | Parameter sets of the crate's three shapes meet the premises. | 34 |
| [`chal_le_points`](Witness/Points.lean#L71) |  | For all tables, some first message has a pair for every challenge, so no bound below 2^b holds. | 284 |
| [`equal_keys`](Witness/Points.lean#L132) |  | If all keys give one permutation, some first message has 2^(128 tau) pairs. | 296 |
| [`facts`](Main.lean#L13) | [`Facts`](Statement/Model.lean#L100) | Facts 1 to 3, for trees written by the arguments of their ciphers and for independent tables that take few prescribed values rarely. | 56 |
| [`lemmaB`](Main.lean#L18) | [`LemmaB`](Statement/Model.lean#L104) | Lemma B for ordinary trees, and the bound 6M N for the others. | 54 |
| [`model`](Witness/Keys.lean#L41) |  | The AES trees meet the premises of these facts. | 45 |
| [`keys_apart`](Witness/Keys.lean#L11) |  | The keys of all levels, leaf blocks and labels of one proof have distinct addresses. | 41 |
| [`label_keys`](Witness/Keys.lean#L36) |  | The hash of a label is the sum of the ciphers under the two keys of its product. | 254 |
| [`broken`](Witness/Broken.lean#L97) | [`Short`](Witness/Broken.lean#L13) | Commitments of c <= 128 bits leave 2^((128 - c) tau) pairs, so the recommended set fails its bound with 14 bytes; equal first keys at the leaves break the count whatever the nodes' ciphers are; the index keeps children on one side apart, and without it a tree from zero seeds repeats four times; no case shows that the count fails without the index or with equal keys at the nodes. | 360 |
| [`heads_count`](Witness/HeadsSecond.lean#L9) |  | Pins: the count and each list of sets, written out. | 354 |
| [`terms_count`](Witness/HeadsSecond.lean#L64) |  | Pins: the event of the count and its two chances. | 213 |
| [`heads_facts`](Witness/HeadsSecond.lean#L89) |  | Pins: Facts 1 to 3 and Lemma B, written out. | 80 |
| [`risk_pin`](Witness/Pins2.lean#L8) |  | Pins: each risk is the share of ciphers under which some first message has more than W points. | 213 |
| [`set_met`](Witness/Met.lean#L12) | [`Ok`](../Statement/Cipher.lean#L32) | At nine trees, 112 bits and commitments of 136 bits, a set meets the count with 2^122.5 pairs and chance 2^-140, its cut, keys, points and tables exist, and its proof reads the ciphers as the count asks. | 547 |
| [`count_met`](Witness/Met.lean#L19) |  | At that set M = 24, x = 61, l = 9 and W = 2^123 meet the premises of the count with free parameters, and the error is at most 2^-140. | 243 |
| [`facts_met`](Witness/Met.lean#L40) | [`Rand`](Statement/Model.lean#L29) | A tree of 2^13 leaves under independent permutations meets the premises of the facts, and has nodes of heights 1, 2 and 3. | 284 |
| [`lemmaB_met`](Witness/Met.lean#L45) |  | Under some permutations that tree is ordinary and wide, for M = 24, x = 61 and blocks of 2^9 leaves. | 296 |
