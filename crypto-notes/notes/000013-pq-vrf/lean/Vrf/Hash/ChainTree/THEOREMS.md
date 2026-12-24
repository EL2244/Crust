# Theorems of this folder

Design or topic: The chain tree and the Merkle table: correctness and uniqueness.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`chainTree`](Main.lean#L5) | [`Correct`](Statement.lean#L26) | Honest proofs of the chain tree verify under every hash; the last pair of points that differ in the checks of two accepted proofs for one position is a collision, for every fixed hash and key; a named reduction finds it with 2(L + h) more calls, also around a quantum adversary; and a random oracle gives the birthday bound, or a cubic bound for quantum queries. | 356 |
| [`table`](Main.lean#L7) | [`Correct`](Statement.lean#L48) | The same for the Merkle table, with 2(1 + h) more calls. | 348 |
| [`treeFigures`](Main.lean#L8) | [`TreeFigures`](Statement/Figures.lean#L13) | With N queries in all, two proofs for one position, or a fork, have chance at most N²/2^257, or 8N³/2^256 for quantum queries, and quantum adversaries play these games by Born's rule. | 296 |
| [`treeNumbers`](Main.lean#L9) | [`BelowSearch`](Statement.lean#L60) | The bounds on collisions lie under N/2^128 and 4N²/2^128 up to 2^127 queries, different points of one scheme are different and prefix-free strings if messages have fewer than 2^64 bytes, and accepted proofs for 2^20 slots have 656, 512, 416, 352, 288, 160 and 32 bytes. | 88 |
| [`treeControls`](Main.lean#L11) | [`Pins`](Witness/Controls.lean#L18) | Under a constant hash two proofs open and the reductions find the collision but need more than three calls, equal proofs do not count, and a verifier that takes two chains in either order is forked with three calls. | 345 |
| [`wired`](Witness/Wired.lean#L21) | [`Joint`](Witness/Wired.lean#L8) | The shared bounds and counts hold their classical and their quantum halves, the figures bind each listed game and the broken verifier misses them, and a collision has two different points with one hash. | 268 |
| [`headlines`](Witness/Headlines.lean#L103) | [`Counted`](Witness/Headlines.lean#L7) | Two proofs count just if both are accepted and differ, in the secret or in the path; the named pair holds points that the two checks hash, and the reduction returns it; the counts, the bounds and the claims on both schemes are written out at the inputs of SHA-256, for up to 2^32 chains. | 499 |
| [`tries`](Witness/Tries.lean#L16) | [`Tries`](Witness/Tries.lean#L6) | The top sibling in a table's proof may be any string, so an owner gets a new key and an accepted output with two hashes. | 36 |
| [`twice`](Witness/Met.lean#L11) |  | Under the constant hash each secret is accepted at each position, in chain trees and tables of each shape. | 49 |
