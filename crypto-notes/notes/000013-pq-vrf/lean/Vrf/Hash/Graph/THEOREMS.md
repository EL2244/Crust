# Theorems of this folder

Design or topic: Lower bounds for graphs of hashes.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`law`](Main.lean#L10) | [`TradeOff`](Statement.lean#L22) | A hash graph that a scheme plays in the prediction game has P·2^(k-1) at least max(W, N/T), or a named program with k proofs and kT hashes beside the output's predicts a fresh output with certainty. | 222 |
| [`work`](Main.lean#L11) | [`ProverBound`](Statement.lean#L33) | Under the same condition a prover with S fixed nodes, the public ones included, and U hashes has N at most S(U + T), and a key generation that evaluates the graph hashes at least N nodes. | 213 |
| [`state`](Main.lean#L12) | [`Forward`](Statement.lean#L45) | Forward security at delay w, under any clock, gives N at most P·w·2^(k-1), and a verifier with a state of P nodes serves at most P·T·2^(k-1) next slots, or a named program predicts. | 247 |
| [`model`](Main.lean#L13) | [`Schemes`](Statement.lean#L59) | Every valid graph is a scheme whose honest proofs verify within T hashes beside the output's, and with one owner it plays its graph in the prediction game. | 220 |
| [`trees`](Main.lean#L14) | [`Forests`](Statement.lean#L82) | The chain tree and the Merkle table are hash graphs with k = h + 1 and T = L + h, alone or side by side, when each position is read at one message. | 343 |
| [`tight`](Main.lean#L15) | [`Fewest`](Statement.lean#L101) | If L > h no graph with the chain tree's P and T has fewer than its h + 1 nodes in order, or fewer than h - 1 for an order whose chains need the height h, and the table at 2^20 slots is least in nodes, in each case unless the named program predicts. | 300 |
| [`layouts`](Main.lean#L18) | [`EveryOrder`](Statement.lean#L110) | Every order lies on W + N/L chains, the four layouts have their widths, a laid-out chain tree is unpredictable by Theorem 1, and the forward-secure tree survives a theft L slots later. | 539 |
| [`controls`](Main.lean#L21) | [`Secure`](Witness/Controls.lean#L29) | The page's schemes meet the premises against spies, thieves and followers, and attain the bounds for slots in any order, for thefts and for followers, while broken uses lose and pins fix the game, the budget and the sizes. | 619 |
| [`binding`](Main.lean#L23) | [`Unique`](Statement/Binding.lean#L24) | Two different accepted outputs of a valid graph give, in 2T hashes, a node with one value from two lists of inputs, and for chain trees a collision. | 127 |
| [`keys`](Main.lean#L24) | [`Spread`](Statement/Spread.lean#L16) | An order whose W + N/L chains fit under n roots lies on n chain trees, which play its game as one graph and are unpredictable by Theorem 1. | 400 |
| [`shapes`](Main.lean#L26) | [`Wide`](Witness/Shapes.lean#L30) | A graph with three inputs, a shared node and two reads meets the premises, the bounds on the prover and on key generation are met within a factor 2(P + 1)/P and within P nodes, and pins fix what is stored, counted, checked and known. | 373 |
| [`histories`](Main.lean#L29) | [`Keeper`](Witness/Controls.lean#L81) | A verifier of the Merkle table that holds a node it computed meets the premises on followers with up to 2^32 openings; on a small graph the spy needs the hash that gave the state and two openings; in the games of an order each history opens just the listed entries, on all messages alike. | 509 |
| [`wired`](Witness/Wired.lean#L36) | [`Covers`](Witness/Wired.lean#L7) | The lower bounds cover each valid graph, system and partial order, each clause of the law can fail alone, and tightness and unpredictability hold all of their clauses. | 327 |
| [`spelled`](Witness/Spelled.lean#L177) | [`Class`](Witness/Spelled.lean#L7) | The class of graphs, provers, states and systems has no further condition, a win is one certain guess, a valid graph with a hashing verifier is forked under a constant hash, and the lower bounds, the 18 cells of least proofs, uniqueness, the constructions at 2^20 slots, their verifiers and the widths of the four orders hold as written out. | 810 |
| [`working`](Witness/Met.lean#L14) | [`Valid`](Statement/Model.lean#L61) | A key of 1,024 roots over chains of length 1,024 meets the premises on the prover and on key generation together, in a system where the spy loses. | 298 |
| [`inOrder`](Witness/Met.lean#L19) |  | The 2^20 slots in order on the chain tree of 352 B meet the premises on tightness together, and the spy loses. | 212 |
| [`forked`](Witness/Met.lean#L35) |  | Under a hash with collisions each chain tree is a valid and binding graph with a full key that accepts two outputs at each slot. | 113 |
| [`guesses`](Witness/Met.lean#L28) | [`Costs`](Statement/Game.lean#L34) | In each system a guesser with one hash is within each budget of one call or more. | 36 |
