# Theorems of this folder

Design or topic: Programming the oracle late.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`delay`](Main.lean#L8) | [`Claim`](Statement.lean#L106) | For an acyclic family of secrets and hashes with any number of outputs, the game on a random oracle and the game that programs each point only once the values inside it are known differ by at most hδ + 2√(jqdδ) + ε, also in roots; unknown values are independent of the ideal game; a scheme's own code is tied to the real game under each fixed hash. | 195 |
| [`simulates`](Main.lean#L9) | [`PlaysAll`](Statement/System.lean#L57) | A system whose secrets form such a family is within hδ + 2√(qdδ) + ε of the ideal game of the named simulator, also in roots, with requests free; the simulator reads one value a call, and its other work is not counted. | 317 |
| [`witnesses`](Witness/Controls.lean#L97) | [`NeedsHidden`](Witness/Controls.lean#L12) | A point with no secret and two outputs at one point each tell the games apart by 1/2, a shown value is programmed, and an unshown bit is guessed with chance at most 1/2. | 111 |
| [`pins`](Witness/Pins.lean#L138) | [`NeedsQuery`](Witness/Pins.lean#L9) | One quantum query with no classical ask tells the games apart by 1/2, a point may be hidden on calm values alone, closeness to the ideal game holds both root forms, and on a system with one secret the simulator is exact if the act opens the output and is caught beyond the bound if it does not. | 374 |
| [`wired`](Witness/Wired.lean#L9) | [`Covers`](Witness/Wired.lean#L7) | The claims cover each family that meets the premises. | 33 |
| [`headlines`](Witness/Headlines.lean#L48) | [`Premises`](Witness/Headlines.lean#L7) | The premises on a family, the calls that count, and the claims on families and on systems are written out. | 374 |
| [`plays_pin`](Witness/Pins2.lean#L7) | [`Plays`](Statement/System.lean#L55) | Pins: the programs covered are those that act as an attacker with the stated quantum queries, depth and classical calls. | 81 |
| [`calm`](Witness/Met.lean#L18) | [`Ok`](Statement.lean#L43) | For 2^40 Merkle tables of 2^20 slots at the byte map, the premises on calm values hold together, with ε = 2^-133, δ = 2^-128 where the salts differ, and an attacker with one hash and one request; the δ for all values, which these bounds do not read, is 1. | 364 |
| [`hidden`](Witness/Met.lean#L27) | [`Ok`](Statement.lean#L43) | For 2^40 chain trees of 2^20 slots at the byte map, the premises on all values hold together, with ε = 2^-136 and δ = 2^-196. | 245 |
