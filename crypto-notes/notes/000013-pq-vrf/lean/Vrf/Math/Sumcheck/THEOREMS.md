# Theorems of this folder

Design or topic: Multilinear extensions and sumcheck rounds.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`extends_hold`](Main.lean#L5) | [`Extends`](Statement.lean#L41) | The multilinear extension is the one function of degree 1 in each variable that agrees with its table, partial sums lead from the sum over the cube to the value at a point, and honest rounds keep a true claim true. | 53 |
| [`sound`](Main.lean#L20) | [`Sound`](Statement.lean#L42) | Over a field a false claim stays false for all but d challenges of a round of degree d, and the same holds for drawing a point or a combination one element at a time. | 44 |
| [`pins`](Main.lean#L25) | [`Pins`](Witness/Pins.lean#L10) | Pins and witness: the count of exceptions, the degree, a product of two extensions, and the variables still to come. | 20 |
| [`reached`](Main.lean#L26) | [`Reached`](Witness/Pins.lean#L16) | Control: a false claim of degree 2 passes at two challenges modulo 7, and at four modulo 8, which is no field. | 18 |
| [`rounds`](Witness/Rounds.lean#L17) | [`Rounds`](Witness/Rounds.lean#L11) | Witness: false claims on x² modulo 7, in a plain round and in one weighted by eq, pass at exactly two challenges, and no message passes at more in the second. | 30 |
