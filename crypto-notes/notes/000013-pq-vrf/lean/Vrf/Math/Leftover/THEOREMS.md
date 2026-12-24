# Theorems of this folder

Design or topic: Leftover hashing and a change of modulus.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`forms`](Main.lean#L7) | [`Forms`](Statement.lean#L16) | A bound on the mean square of a distance over the key bounds its mean and the share of keys where it is large. | 6 |
| [`leftover`](Main.lean#L8) | [`Hash`](Statement.lean#L28) | Under a universal family into Y, the hash of a source with collision chance c is within sqrt(&#124;Y&#124; c)/2 of uniform, in mean square, in mean and with the key shown. | 19 |
| [`leftoverSide`](Main.lean#L9) | [`HashSide`](Statement.lean#L33) | The bound in mean square holds with a side value shown, for the collision chance weighted by any law on side values. | 14 |
| [`subsets`](Main.lean#L10) | [`Subsets`](Statement.lean#L38) | Subset sums of M uniform group elements are universal, and within 2^-(b+1) of uniform on average if 2^M is at least 2^(2b) times the group's size. | 15 |
| [`characters`](Main.lean#L11) | [`Characters`](Statement.lean#L66) | A law is invariant under a subgroup just when the characters that are not trivial on it have mean zero. | 7 |
| [`general`](Main.lean#L12) | [`General`](Statement.lean#L69) | If differences of keyed values are flat along a subgroup outside bad pairs of states, the weighted law of the value with a side value is near its average over the subgroup. | 24 |
| [`lemma8`](Main.lean#L13) | [`Lemma8`](Statement.lean#L75) | For additive maps with an offset, the L1 distance from invariance has a mean of at most the root of the group's size times the chance of a bad difference, under any reweighting into [0, 1]. | 31 |
| [`tests`](Main.lean#L14) | [`Tests`](Statement.lean#L84) | A test into [0, 1] changes by at most that distance when a uniform element of the subgroup is added. | 23 |
| [`exact`](Main.lean#L15) | [`Exact`](Statement.lean#L99) | If Q'g = Qq, rescaling with a uniform coin of g values carries uniform numbers, vectors and pairs modulo Q' to uniform ones modulo Q. | 20 |
| [`proxies`](Main.lean#L16) | [`Proxies`](Statement.lean#L112) | Ternary values have the variance proxy 2/3, and their sum over a uniform subset of M has M/3. | 22 |
| [`noise`](Main.lean#L17) | [`Noise`](Statement.lean#L117) | For subgaussian keys and noise, the rescaled subset sum is near the inner product of the rescaled sample and the key, up to a Gaussian tail. | 62 |
| [`flat_pins`](Witness/Basic.lean#L8) | [`Flat`](Statement.lean#L61) | Witness and control: a uniform difference is flat, and a zero difference is flat only for the trivial subgroup. | 4 |
| [`constant_fails`](Witness/Basic.lean#L14) | [`Universal`](Statement.lean#L21) | Control: a constant map is not universal. | 2 |
| [`point_lumps`](Witness/Basic.lean#L17) |  | Control: a fixed state is not invariant, so the term for bad pairs is needed. | 17 |
| [`rescale_pin`](Witness/Basic.lean#L25) |  | Pin: the twelve values of rescaling from 6 to 4. | 2 |
| [`measure_pins`](Witness/Met.lean#L11) |  | Pins: the collision chance is that of two draws agreeing, and a keyed law has the product of the masses. | 10 |
| [`lemma8_met`](Witness/Met.lean#L27) | [`Flat`](Statement.lean#L61) | Witness: inner products over a finite field F are flat outside zero, and Lemma 8 of d-lattice gives the bound &#124;F&#124;/&#124;F&#124;^n for a uniform source of length n. | 19 |
| [`near_pins`](Witness/Met.lean#L49) | [`Near`](Statement.lean#L108) | Pins: nearness allows a move of at most the bound, and scalars are coefficients of products modulo X^d + 1. | 32 |
| [`noise_met`](Witness/Met.lean#L59) |  | Witness: ternary keys and noise meet the premises on noise, with a tail below 2^-199 at small parameters. | 27 |
| [`unbiased_pins`](Witness/Met.lean#L19) | [`Unbiased`](Statement.lean#L63) | Witness and control: the uniform law is unbiased along each subgroup, and a point only along the trivial one. | 4 |
