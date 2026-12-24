# Theorems of this folder

Design or topic: Bias of hash-based tables.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`main`](Main.lean#L5) | [`Claim`](Statement/Schemes.lean#L53) | For schemes that open an input by hashes that lead to the key and hash the key into the output, with N calls in all, where each registered key counts as one, and c = 3/2^256 for the chain tree and the Merkle table: an owner of any key shows a wanted list of chance ε with chance at most Nε + N²c, or 10N²ε + 10N³c for quantum calls; on inputs drawn after registration, each with chance at most μ, and for distinct pairs of key and input, it gains at most N²c + Nμ over a random function, or √(10N³c) + 2√(Nμ) in the root; if accounts whose names are fixed in advance register and t beacons of 256 bits follow, its chance is at most ε + N²c + tN/2^256, or √ε + √(10N³c) + 2tN/2^128 in the root. | 373 |
| [`witnesses`](Witness/Main.lean#L124) | [`Claim`](Witness/Claims.lean#L83) | A table whose output omits the key loses the game for any key, a table that does not check the opening loses both games on late inputs, each against the classical and the quantum bound, the quantum bounds bind classical programs and a query in superposition, honest owners show their outputs, also with two accounts and two beacons, small runs fix the games, the bounds hold at the byte map for messages of bounded length, and at ε = 2^-128 the bounds are below 2^-27 for 2^100 classical calls and below 2^-4 for 2^60 quantum ones. | 446 |
| [`wired`](Witness/Wired.lean#L9) | [`Joint`](Witness/Wired.lean#L7) | The bounds on the bias of a scheme hold both halves of all three games. | 213 |
| [`page`](Witness/Page.lean#L94) | [`Spelled`](Witness/Page.lean#L7) | The halves bind attackers of any size and depth, the terms are those of the page, the games read whole lists, and with 2^20 claims, 2^40 accounts and 2^20 beacons the chain tree and the Merkle table meet 2^-27 and 2^-54 at 2^100 classical calls, and 2^-4 and 2^-35 in the root at 2^60 quantum ones. | 331 |
| [`plain`](Witness/Met.lean#L7) |  | In the chain tree steps and parents are plain points, outputs are not, and an honest proof opens its position. | 91 |
| [`together`](Witness/Met.lean#L42) | [`Ok`](Statement/Paths.lean#L28) | A chain tree of 2^20 slots meets all premises of the bound for any key, at one wanted output of chance 2^-256, and all premises of the bound on late inputs, at a beacon of 256 bits. | 163 |
| [`wants`](Witness/Met.lean#L36) |  | For each type of inputs one wanted output meets the premises on lists and on accounts, at ε = 2^-256. | 8 |
| [`drawn`](Witness/Met.lean#L53) |  | A draw of a 256-bit message at one position of this chain tree holds a given input with chance at most 2^-256, the premise on late inputs of a scheme. | 15 |
| [`picked`](Picked.lean#L64) | [`PickedClaim`](Statement/Picked.lean#L27) | If the owner picks the names of its accounts when it registers them, the bounds for accounts and t beacons hold with N counting the registered names, for the class of schemes, the chain tree and the Merkle table. | 284 |
| [`pickedPage`](Witness/Picked.lean#L79) | [`Entered`](Witness/Picked.lean#L12) | An input counts under the first key registered with its name and under no other, also with two names and two beacons, the bounds cover the class of schemes, and with 2^40 picked names of 32 bytes, 2^20 beacons and 2^20 claims the chain tree and the Merkle table meet 2^-54 at 2^100 classical calls and 2^-35 in the root at 2^60 quantum ones. | 305 |
