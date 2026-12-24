# Theorems of this folder

Design or topic: Lucky answers of random oracles.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](Main.lean#L4) | [`Claim`](Statement.lean#L160) | If one call wins a game on the table of answers with chance at most ε unless a digest comes late or twice, q classical calls win with chance at most q ε + (k + 1/2)(c q)^2 γ; this gives the bounds for one challenge at a time, for a chain of digests, and for soundness and extraction of proof systems, also beside a simulator that programs points of its own statement only. | 268 |
| [`witnesses`](Main.lean#L5) | [`Met`](Witness/Games.lean#L20) | The premises can be met, with the term q ε reached at one call, and controls break the bounds when the chance of a lucky answer, steadiness, the counts of names and linked points, the spread of digests, the joint cell or the separation of programmed points is dropped. | 311 |
| [`stays`](Main.lean#L7) | [`Stays`](Witness/Pins.lean#L7) | Pin: the mark of a won or clashing table stays set, whatever is called later. | 62 |
| [`premises`](Main.lean#L8) | [`Premises`](Witness/Pins.lean#L15) | Pins: small games meet the premises only because these leave out tables that are won, clash, are not ready or lack a side point, and a game that is won from the start breaks the bound. | 131 |
| [`logged`](Main.lean#L9) | [`Logged`](Witness/Pins.lean#L40) | Pins: which tables and logs the premises on proof systems range over, and a simulator that programs the point of its own statement is apart. | 106 |
| [`walks`](Main.lean#L10) | [`Walks`](Witness/Pins.lean#L45) | Pins: a walk reads all messages in order and ends at an invalid challenge, and the bound has its stated terms and is below 2^-63 for 2^64 calls, challenges of 128 bits and digests of 256 bits. | 71 |
| [`cells`](Witness/Cells.lean#L21) | [`Cells`](Witness/Cells.lean#L10) | Witness and control: a cell of two linked points meets the premises at c = 2 and breaks the bound for c = 1, and the premises on fresh cells can be met. | 106 |
| [`applied`](Witness/Cells.lean#L31) | [`Applied`](Witness/Cells.lean#L16) | Witness: the claims on fresh cells, chains and proof systems apply to the small games, with the bound 7/8 for players with one call and (q + m)/32 for q calls and m proofs. | 180 |
