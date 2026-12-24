# Theorems of this folder

Design or topic: Binding public keys for symmetric VRFs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`exactAtZero`](Main.lean#L11) | [`ExactAtZero`](Statement/Algebra.lean#L9) | In a field of 256 elements the pair of checks holds for the inverse alone, one check does so with any norm hint, and a hint in the subfield passes. | 5 |
| [`theoremA`](Main.lean#L12) | [`TheoremA`](Statement/Stages.lean#L98) | With any function in the place of eleven rounds of Ascon, an owner with work W names a self-binding key with two openings with chance at most W/2^141. | 195 |
| [`theoremACounter`](Main.lean#L13) | [`TheoremACounter`](Statement/Stages.lean#L122) | The same with the matrices expanded by an ideal cipher in counter mode, whose calls are free, at 1.01 W/2^141. | 208 |
| [`stacked`](Main.lean#L14) | [`Stacked`](Statement/Stages.lean#L104) | A uniform matrix of 320 rows and 200 columns is one to one except with chance 2^-120. | 7 |
| [`rowA`](Main.lean#L15) | [`RowA`](Statement/Calls.lean#L33) | Two blocks under the seed bind it for an ideal cipher at W r/N, where r positions may share a block, by a planting on the cipher alone. | 140 |
| [`rowB`](Main.lean#L16) | [`RowB`](Statement/Calls.lean#L47) | An opened leaf hash has a second seed with chance at most W &#124;K&#124;/(2 &#124;Y&#124;), which is W/2^129 for 128-bit seeds and 256-bit hashes. | 131 |
| [`keyedCalls`](Main.lean#L17) | [`KeyedCalls`](Statement/Calls.lean#L69) | Calls under different cipher keys, with the key added on both sides, bind it at W μ (&#124;K&#124; - 1)/(&#124;X&#124; - 1)^calls, for μ at least 1 and the mean crowd, if five keys rarely share a commitment; one call or two bind at a bound quadratic in the queries of a classical owner. | 161 |
| [`rowC`](Main.lean#L18) | [`RowC`](Statement/Calls.lean#L81) | The key of the AES mode under seed‖0 and seed‖1 binds at W/(N - 1), and at (3 h^2/4 + N)/(N - h - 1)^2 for classical owners. | 152 |
| [`rowD`](Main.lean#L19) | [`RowD`](Statement/Calls.lean#L106) | The key of Ascon's 128-bit form binds at W/2^190 for an ideal permutation, and at (h^2/2 + 2^128)/(2^320 - h) for classical owners. | 162 |
| [`sumKey`](Main.lean#L20) | [`SumKey`](Statement/Calls.lean#L41) | The key of the AES-sum VRF binds at W/N for an ideal cipher, and at (3 h^2/4 + N)/(N - h - 1)^2 for classical owners. | 151 |
| [`modeHashed`](Main.lean#L21) | [`ModeHashed`](Statement/Calls.lean#L100) | The key of the AES mode under hashed cipher keys binds at 44 W/(N - 1), and at (22 h^2 + N)/(N - h - 1)^2 + (h + 1)/N for classical owners. | 136 |
| [`twoCalls`](Main.lean#L22) | [`TwoCalls`](Statement/OneCall.lean#L40) | If the proved relation makes one call and honest witnesses pass on each table that keeps the answers of key generation, a named attacker with n evaluations and the calls of one evaluation predicts a new value or proves another, or the owner's secret proves a second value at an evaluated input, except with chance ε + &#124;secrets&#124; (1 - ε)^n + n ρ. | 84 |
| [`stagesClaim`](Witness/Stages.lean#L105) | [`StagesClaim`](Witness/Stages.lean#L47) | Honest keys open, the classical bound reads (h + 2 m) ε, keys with a merging lift or too few equations lose, one check fails at zero, two schemes meet the premises on one call, the attack fails without completeness, and a reading that ignores the cipher's blocks loses. | 271 |
| [`callsClaim`](Witness/Calls.lean#L102) | [`CallsClaim`](Witness/Calls.lean#L90) | Commitments without the key, the cipher or the seed lose, each game can be won at some table, and row (a) holds at a seed beside a salt. | 179 |
| [`oneCallClaim`](Witness/OneCall.lean#L22) | [`OneCallClaim`](Witness/OneCall.lean#L20) | A secret's own value is no other value, and a complete scheme whose public key is the kept answer loses by prediction alone, exactly when the last input is new. | 86 |
| [`ownersClaim`](Witness/Owners.lean#L217) | [`OwnersClaim`](Witness/Owners.lean#L71) | The bounds read (sqrt n + 2)^2 ε for one quantum query, two games are won by one such query as by no single classical call, the marks and both directions of the cipher are fixed, commitments lose to an inverse call, to free calls and to two names, and the mode under hashed cipher keys loses without its cipher or its key. | 302 |
| [`owners_met`](Witness/Met.lean#L28) | [`OwnersMet`](Witness/Met.lean#L23) | Owners with one quantum query meet the counts of the binding games for the self-binding key, with maps from hashes or from the cipher, and for a 128-bit cipher. | 177 |
| [`premises_met`](Witness/Met.lean#L52) | [`RowAMet`](Witness/Met.lean#L37) | The premises hold for row (a) and for keyed calls with offsets zero at 128 bits, for the lift of the key, for a field of 256 elements and for a keyed hash on 128 bits. | 120 |
| [`ambiguous`](Witness/Met.lean#L75) | [`Ambiguous`](Witness/Met.lean#L68) | In rows (a), (c) and (d), for keyed calls and for the AES-sum key, some draw makes a commitment ambiguous, at 128-bit keys. | 60 |
| [`rowOwners`](Witness/Met.lean#L98) | [`RowOwners`](Witness/Met.lean#L90) | Owners with one quantum query meet the counts of rows (a), (b) and (d) at their sizes, and a leaf has a second seed at some table. | 123 |
| [`atOne`](Witness/Met.lean#L119) | [`AtOne`](Witness/Met.lean#L82) | At ε = 1 each key in two stages binds, each commitment and each key under hashed cipher keys is hard, and an owner with one quantum query on the hashed keys meets the count of those games. | 241 |
| [`amb_pin`](Witness/Pins2.lean#L7) | [`amb`](Statement/Calls.lean#L62) | Pins: a commitment by keyed calls is ambiguous exactly if its cipher keys differ and two keys give all its values. | 10 |
| [`rows_read`](Witness/HeadsSecond.lean#L12) |  | Rows (b) and (c) give W/2^129 and W/(2^128 - 1) for one named commitment, and row (c) gives 2^-55 for 2^100 classical calls. | 122 |
| [`stages_read`](Witness/HeadsSecond.lean#L30) |  | The bound on stacked matrices and exactness at zero are written out. | 5 |
| [`twoCalls_read`](Witness/HeadsSecond.lean#L36) |  | With secrets of 400 bits and 2^12 evaluations, the attack on a complete scheme with one call wins with chance at least 0.89. | 77 |
