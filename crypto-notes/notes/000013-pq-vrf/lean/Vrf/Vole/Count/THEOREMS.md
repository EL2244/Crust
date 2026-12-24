# Theorems of this folder

Design or topic: Counting openings of seed trees.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`secondLemma`](Main.lean#L18) | [`Openings`](Statement/Tree.lean#L42) | Lemma 2 of d-symmetric: a correlated tree with no heavy node and no ambiguous twig has at most N + 2x valid openings, and over the leaf hashes a node is heavy with chance at most 2^-140 for each tree, whatever the inner hashes. | 82 |
| [`pointCounts`](Main.lean#L19) | [`OnePoint`](Statement.lean#L31) | A first message fixes one point for each challenge on any trees unless an opened leaf is ambiguous, and on correlated trees at most the product of the bounds of Lemma 2, which is 2^B at each listed set. | 364 |
| [`twigPlants`](Main.lean#L20) | [`EvenMostly`](Statement/Tree.lean#L61) | With free parameters: nearly all positions have small and even classes of seeds, and the plantings for bad salts and ambiguous twigs cover their game with the stated loads and heaps. | 211 |
| [`firstLemma`](Main.lean#L21) | [`Lemma1`](Statement.lean#L136) | On fresh tables with 128-bit seeds and commitments of 136 bits or more, these loads and heaps are at most 2^-134, so an attacker of work W names a bad salt or an ambiguous twig with chance at most W/2^134. | 305 |
| [`inRom`](Main.lean#L22) | [`InRom`](Statement.lean#L146) | The same on random oracles with any domain, and for classical programs beside any side world. | 287 |
| [`inRomMany`](Main.lean#L31) | [`InRomMany`](Statement.lean#L156) | The same for outputs that name up to m salts, and for ambiguous twigs alone (Lemma 1 of d-symmetric). | 288 |
| [`sharedLeaves`](Main.lean#L53) | [`Leaves5b`](Statement.lean#L85) | An attacker opens a leaf whose commitment a second seed gives with chance at most W &#124;seeds&#124; / (2 &#124;commitments&#124;), where W counts two calls for each opened seed. | 285 |
| [`numbers`](Proof/Numbers.lean#L45) | [`Numbers`](Statement/Tree.lean#L84) | All sets among which lean.price chooses meet the condition of Lemma 2 and have 2^(3B - 512)/6 ≤ 2^-128, and B is at most 112.6 and 123.1 at the two sets for Ascon. | 25 |
| [`listed`](Proof/Numbers.lean#L44) | [`Listed`](Statement/Tree.lean#L88) | The list has 274 distinct sets, among them the first four of params.json and those of the crate. | 12 |
| [`tight`](Proof/Numbers.lean#L59) |  | At those two sets B is above 112.5 and 123, and no smaller x passes the same test. | 14 |
| [`claim`](Witness.lean#L184) | [`Honest`](Witness.lean#L13) | Honest commitments open at each leaf and have a point at each challenge, the premises hold together at each set, exact tests exist, each premise and the factor 2 of Lemma 2 are needed, and commitments with one value lose each game. | 413 |
| [`types_met`](Witness/Met.lean#L40) |  | At nine trees, 112 bits and commitments of 17 bytes, points, answers, tables, chains, hashes and proofs exist. | 437 |
| [`sizes_met`](Witness/Met.lean#L49) |  | These sizes meet the conditions of both lemmas, and fresh tables exist. | 325 |
| [`tables_met`](Witness/Met.lean#L63) |  | At these sizes nothing is heavy, ambiguous or spoilt on a table whose commitments hold the seed, a proof opens, and each event occurs on a table whose commitments are zero. | 529 |
| [`games_met`](Witness/Met.lean#L84) |  | At these sizes tests exist that pass on the events alone and do pass on one table, and a player with one call at a leaf keeps its counts. | 453 |
| [`many_met`](Witness/Met.lean#L101) |  | At these sizes, for outputs that name two salts, a test that passes on an ambiguous twig alone, and does pass on one table, meets both clauses. | 347 |
| [`leaves_met`](Witness/Met.lean#L124) |  | At nine trees with seeds of 128 bits and commitments of 256 bits, fresh tables, an exact test for shared seeds and a player that names one seed after one call exist. | 418 |
| [`heads_tree`](Witness/HeadsSecond.lean#L11) |  | Pins: Lemma 2, even positions and the sets, written out. | 93 |
| [`heads_points`](Witness/HeadsSecond.lean#L45) |  | Pins: the claims on points, written out. | 339 |
| [`heads_plants`](Witness/HeadsSecond.lean#L71) |  | Pins: Lemma 1 and the bound on shared leaves, written out. | 343 |
