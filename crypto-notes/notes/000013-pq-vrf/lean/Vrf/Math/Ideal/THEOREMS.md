# Theorems of this folder

Design or topic: Ideal permutations and ciphers, and the H-coefficient method.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`lazyCipher_eq`](Main.lean#L6) | [`LazyCipher`](Statement.lean#L62) | An ideal cipher drawn whole and one drawn as it is read give one joint law of a program's result and the entries that it read. | 37 |
| [`lazyPerm_eq`](Main.lean#L7) |  | The same for an ideal permutation, as a cipher with one key. | 37 |
| [`hCoefficient`](Main.lean#L10) | [`Coefficient`](Statement.lean#L79) | The H-coefficient method: the advantage is at most the loss on good transcripts plus the chance of a bad one in the second world. | 46 |
| [`worlds`](Main.lean#L11) | [`Worlds`](Witness/Pins.lean#L14) | Pins: a product of worlds is the two environments side by side, a table is a random oracle, and the permutation and the cipher are those of Vrf.Core. | 94 |
| [`forms`](Main.lean#L12) | [`Forms`](Witness/Pins.lean#L24) | Pins: the order of a transcript, composed values, and members of the types in the claims. | 53 |
| [`switch`](Main.lean#L13) | [`Switch`](Witness/Pins.lean#L37) | Witness: the method gives the switch from a permutation to a function with the bound C(q, 2)/&#124;B&#124;, which two calls reach. | 57 |
| [`loss`](Main.lean#L14) | [`Loss`](Witness/Pins.lean#L45) | Witness: for a fair bit against a fixed one the least loss is one half, which one call reaches. | 34 |
| [`listed`](Witness/Entries.lean#L24) | [`Listed`](Witness/Entries.lean#L9) | Pins: the entry that a call lists in each direction, and the answers that the entries allow. | 32 |
| [`valued`](Witness/Entries.lean#L28) | [`Valued`](Witness/Entries.lean#L17) | Witness: with a further value in the transcript the method gives the bound 1/2, which one call reaches, and without it the premise fails below the loss 1. | 38 |
