# Theorems of this folder

Design or topic: A uniform row against a fixed short vector.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`lemma1`](Main.lean#L52) | [`Lemma1`](Statement.lean#L67) | Lemma 1 of d-lattice at d = 256: for a nonzero x with coefficients at most X, m uniform rows all give &#124;a·x&#124; ≤ E with chance at most (2((2E + 35X)/q)^256)^m. | 41 |
| [`cube_le`](Main.lean#L22) | [`Cube`](Statement.lean#L45) | At d = 2^k, for such an x and b ≥ 0 with 4d·exp(-6b²/d) ≤ 1, &#124;o + a·x&#124; ≤ E has chance at most 2((2E + 2bX)/q)^d. | 43 |
| [`cubeRows`](Main.lean#L29) | [`CubeRows`](Statement.lean#L51) | The same for independent rows, as a power. | 45 |
| [`cells`](Main.lean#L6) | [`Cells`](Statement.lean#L34) | For each nonzero entry x_l, cells of W_u residues are met with chance at most the product of (W_u - 1 + &#124;x_l&#124;_1)/q. | 44 |
| [`cellsRows`](Main.lean#L35) | [`CellsRows`](Statement.lean#L59) | The same for independent rows, as a product. | 46 |
| [`cellsTail`](Main.lean#L14) | [`CellsTail`](Statement.lean#L39) | For x and b as in cube_le, cells of W_u ≥ 1 residues are met with chance at most twice the product of (W_u - 1 + 2bX)/q. | 44 |
| [`factor_256`](Main.lean#L41) | [`Factor`](Statement.lean#L30) | The factor b = 17.5 meets the tail condition at d = 256. | 2 |
| [`controls`](Witness.lean#L11) | [`Controls`](Witness.lean#L8) | Witness and control: the vector (1) meets the premises of Lemma 1 with a bound below 1, and the vector (0) gives the event for each row. | 40 |
| [`chance_pin`](Witness/Pins.lean#L8) |  | Pin: the chance is the share of the points. | 3 |
| [`values`](Witness/Pins.lean#L12) |  | Pin: a product, a sum of sizes, centred residues and a cell that wraps round, in degree 2 modulo 10. | 37 |
| [`factor_iff`](Witness/Pins.lean#L30) | [`Factor`](Statement.lean#L30) | Pin: the tail condition is b ≥ 0 and 4d·exp(-6b²/d) ≤ 1. | 2 |
| [`not_factor`](Witness/Pins.lean#L20) | [`Factor`](Statement.lean#L30) | Control: b = 17 fails the tail condition at d = 256. | 2 |
| [`exact`](Witness/Pins.lean#L42) |  | Witness and control: at x = (1) and q = 1000 the chance in Lemma 1 is (201/1000)^256, cells of 7 residues meet their bound with equality, and at x = (0) the conclusion of Lemma 1 fails. | 41 |
