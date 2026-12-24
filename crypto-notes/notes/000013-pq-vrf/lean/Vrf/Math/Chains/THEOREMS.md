# Theorems of this folder

Design or topic: Chains that cover an order.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`dilworth`](Main.lean#L10) |  | W chains cover a finite partial order of width at most W. | 2 |
| [`short_chains`](Main.lean#L16) |  | W + N/L chains of length at most L cover a partial order of N elements and width at most W. | 2 |
| [`layout`](Main.lean#L23) |  | Each element gets its own place on one of W + N/L chains of length L, and places on a chain follow the order. | 2 |
| [`greedy`](Main.lean#L32) |  | If each element names fewer than T earlier ones, T colours tell every element from those it names. | 0 |
| [`width_of_chains`](Witness/Small.lean#L9) | [`WidthLe`](Statement.lean#L7) | A cover by m chains bounds the width by m, so by `dilworth` the width is the least number of chains. | 2 |
| [`line`](Witness/Small.lean#L15) | [`WidthLe`](Statement.lean#L7) | The linear order on n points has width at most 1. | 2 |
| [`square`](Witness/Small.lean#L18) | [`WidthLe`](Statement.lean#L7) | The square of a two-point order has width 2. | 2 |
| [`greedy_needs`](Witness/Small.lean#L23) |  | Two colours do not suffice if an element may name two earlier ones. | 0 |
| [`greedy_meets`](Witness/Small.lean#L25) |  | Three elements that name all earlier ones meet the premises at T = 3, and three colours serve them. | 0 |
| [`short_meets`](Witness/Small.lean#L28) | [`WidthLe`](Statement.lean#L7) | Four points in a line need the two chains of length at most 3 that the bound gives. | 2 |
