# Theorems of this folder

Design or topic: Edges of a line, and the walk.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`line`](Line.lean#L132) | [`Line`](Statement.lean#L37) | On a line of Gaussian weights both edges at a point are nonnegative, a point receives its own weight from its two neighbours, and the edges add up to 1 but at the central point. | 19 |
| [`parity`](Parity.lean#L77) | [`Parity`](Statement.lean#L43) | On a line of variance at least a ≥ 1/9, the two edges add up to 1 within the first terms of Poisson's sum. | 13 |
| [`numbers`](Numbers.lean#L48) | [`Numbers`](Statement.lean#L46) | That excess is at most 2^-7 at a = 1.4167164944 and 2^-8 at a = 1.5603791612. | 6 |
| [`cut`](Precision.lean#L43) | [`Cut`](Statement.lean#L68) | The series cut after 24 terms are within exp(-575N/2S) of their sums. | 19 |
| [`precision`](Main.lean#L11) | [`Precision`](Statement.lean#L74) | A rule on M coins whose three numbers are right to within η is within 5η + 2/M + 3 exp(-575N/2S) of the exact step. | 39 |
| [`reach`](Walk.lean#L54) | [`Reach`](Statement.lean#L134) | A walk ends at its start plus moves with coefficients 0, 1 or -1, nonzero where the bit is 1. | 11 |
| [`given`](Main.lean#L12) | [`Given`](Statement.lean#L138) | Under given bits the exact walk ends by weight at the states whose parity is the bits. | 60 |
| [`ends`](Main.lean#L13) | [`Ends`](Statement.lean#L143) | Under uniform bits the law of an exact attempt depends neither on the moves nor on a mask of the bits. | 71 |
| [`close`](Walk.lean#L90) | [`Close`](Statement.lean#L148) | Walks whose steps are within δ are within δ for each bit 1. | 12 |
| [`coins`](Walk.lean#L141) | [`Coins`](Statement.lean#L151) | A rule on independent uniform coins makes the walk whose steps have the rule's law. | 17 |
| [`toy_moves`](Main.lean#L40) | [`Moves`](Statement.lean#L116) | Witness: the integers with S = 2 and the move 1 meet the premises on moves. | 32 |
| [`precise_exact`](Precision.lean#L183) | [`Precise`](Statement.lean#L63) | Witness: the rule with no error is precise. | 14 |
| [`walkOn_close`](Main.lean#L23) |  | A walk on uniform coins by precise rules is within the error of one step, for each bit 1, of the exact walk. | 64 |
| [`solid_moves`](Witness.lean#L28) | [`Moves`](Statement.lean#L116) | Witness: on triples of integers two different pairs of moves, not orthogonal, meet the premises. | 38 |
| [`precise_rounded`](Witness.lean#L81) | [`Precise`](Statement.lean#L63) | Witness: the rule that rounds both sums down to a multiple of η is precise. | 17 |
| [`solid_close`](Witness.lean#L88) |  | With coins of 16 bytes and sums rounded to 2^-114, the walk on triples is within 2^-110 of the exact one. | 73 |
| [`toy_start`](Witness.lean#L37) |  | Pin: on the integers the start is note 000001's discrete Gaussian, given that it is even. | 33 |
| [`step_pin`](Witness.lean#L53) |  | Pin: the chances of the exact step, and the parts of an attempt. | 60 |
| [`forced`](Witness.lean#L60) |  | Pin: a precise rule has a choice only within 2η or 3η of the two thresholds. | 14 |
| [`forced_toy`](Witness.lean#L70) |  | Pin: at S = 2, N = 1, μ = 2 and I = 0, three of eight coins have each one answer. | 14 |
| [`needs_room`](Witness.lean#L98) |  | Control: on a line of variance 1/2 one edge alone is at least 1.7. | 8 |
