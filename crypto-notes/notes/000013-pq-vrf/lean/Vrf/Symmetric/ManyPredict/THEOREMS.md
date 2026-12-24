# Theorems of this folder

Design or topic: Prediction with tests and checks, for many owners.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`predicting`](Main.lean#L5) | [`PredictingAny`](Statement.lean#L28) | For m owners of a keyed ideal permutation, a quantum attacker with tests and with checks of values predicts an unrequested value with a chance that does not multiply its queries by m. | 314 |
| [`predicting128`](Main.lean#L6) | [`PredictingAny128`](Statement.lean#L46) | For the Ascon mode that chance is at most (sqrt(8.2 W/2^128) + sqrt((W/2^138)^4 + 2^-61))^2 and a share 2^-320 for each input of each owner. | 383 |
| [`pins`](Main.lean#L7) | [`Pins`](Witness/Games.lean#L20) | A test that gives one owner's key away wins with two calls, a requested value does not count, and the other owner's value stays fresh. | 197 |
| [`probed_pins`](Witness/PinsSecond.lean#L10) |  | Pin: what a test, a check and a request show in the game of prediction. | 49 |
| [`check_marks`](Witness/PinsSecond.lean#L16) |  | Pin: the second budget counts hashes of the seed and of inputs, requests and checks alone. | 76 |
