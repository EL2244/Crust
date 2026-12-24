# Theorems of this folder

Design or topic: Lucky challenges in each round.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`shares`](Main.lean#L9) | [`Shares`](../Statement/Rounds.lean#L50) | The lucky sets of the line matrix, a further round, the combination and the last challenge have shares n³/(6 &#124;K&#124;^lines), ε, 1/&#124;K&#124; and max(2, d)/2^b times the density of valid counters, each at most roundErr. | 106 |
| [`replays`](Main.lean#L20) | [`Replays`](../Statement/Rounds.lean#L88) | On a table, the verifier's run has the named digests and challenges. | 124 |
| [`unlucky`](Main.lean#L21) | [`Unlucky`](../Statement/Rounds.lean#L93) | An accepted run whose point lies in the set has a lucky challenge, or the points that pass lie on a line whose slope meets all constraints and does not fail. | 160 |
| [`slopeIsString`](Main.lean#L24) | [`SlopeIsString`](../Statement/Rounds.lean#L106) | A Boolean slope through two points from the same leaves is the string of each group in which their challenges differ. | 73 |
| [`accepted`](Witness/Small.lean#L123) |  | Over the field with four elements an honest run is accepted with no lucky challenge, and its slope is the witness. | 224 |
| [`line`](Witness/Small.lean#L93) | [`LuckyLine`](../Statement/Rounds.lean#L29) | For three points off a line, one matrix is lucky and another is not. | 99 |
| [`ask`](Witness/Small.lean#L80) | [`LuckyAsk`](../Statement/Rounds.lean#L36) | One challenge of a further round is lucky and another is not. | 105 |
| [`chi`](Witness/Small.lean#L82) | [`LuckyChi`](../Statement/Rounds.lean#L39) | The same for the combination. | 90 |
| [`last`](Witness/Small.lean#L84) |  | The same for the last challenge. | 76 |
| [`unlucky_met`](Witness/Met.lean#L19) |  | At nine trees and 112 bits with digests, a false statement fails at each point and its runs are lucky, and a true one fails at one point and not at another. | 448 |
| [`honest_met`](Witness/Met.lean#L33) |  | Over the field with four elements, on a chain with fixed challenges and no hash, the premises of the case with no luck hold together. | 212 |
| [`slope_met`](Witness/Met.lean#L41) |  | At nine trees and 112 bits two points from zero leaves lie on a line with a Boolean slope that is not zero. | 282 |
| [`heads_rounds`](Witness/HeadsSecond.lean#L9) |  | Pins: the claims on lucky challenges, written out. | 217 |
| [`terms_portion`](Witness/HeadsSecond.lean#L38) |  | Pin: a share is the number of values with the property over the number of all values. | 2 |
| [`terms_lucky`](Witness/HeadsSecond.lean#L47) |  | Pins: a run is lucky by one of the four sets, and by nothing else. | 139 |
