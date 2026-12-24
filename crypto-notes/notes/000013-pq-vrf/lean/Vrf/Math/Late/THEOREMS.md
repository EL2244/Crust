# Theorems of this folder

Design or topic: Cells that are opened late.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`engine`](Main.lean#L6) | [`Engine`](Statement.lean#L37) | Off bad states, oracle answers from all cells and from the state alone differ by sqrt(W ε), whatever the number of cells. | 135 |
| [`spoils`](Main.lean#L7) | [`Spoils`](Statement.lean#L66) | With n requests, each of which spoils a good book of length i with chance η + i δ, the book is bad with chance n η + n² δ / 2 at most. | 51 |
| [`congr`](Main.lean#L8) | [`Congr`](Statement.lean#L73) | Kernels with one law on good tables give games that differ by the chance of the other tables. | 42 |
| [`plants`](Main.lean#L9) | [`Plants`](Statement.lean#L110) | Planting by slots costs sqrt(W ε), the chance of a bad book on the right, and the chance of a table that is not good. | 147 |
| [`prefixes`](Main.lean#L10) | [`Prefixes`](Statement.lean#L119) | New values under n uniform prefixes in D cost sqrt(W n / &#124;D&#124;) + n² / (2 &#124;D&#124;). | 136 |
| [`keyed`](Main.lean#L11) | [`Keyed`](Statement.lean#L130) | Coins read under hidden keys are fresh coins up to sqrt(W / &#124;Key&#124;), whatever the number of keys. | 125 |
| [`overwrite`](Main.lean#L12) | [`Overwrite`](Statement.lean#L140) | New values at points that the rest of the table names leave the law as it was. | 11 |
| [`until'`](Main.lean#L13) | [`Until`](Statement.lean#L145) | Two hosts that agree through a map of states until a bad state differ by the chance of that state. | 21 |
| [`met`](Witness.lean#L84) | [`Ok`](Statement.lean#L28) | The premises of the engine and of planting hold on four points with the share 1/4, and the engine's fails with 1/8. | 105 |
| [`spot_gap`](Gaps.lean#L13) |  | One classical call makes a gap of 1/4 where the engine allows 1/2, and the bound at the share 1/32 would be too small. | 130 |
| [`prefixes_gap`](Gaps.lean#L42) |  | With four prefixes, one call and one request make a gap of 1/8 where the claim allows 5/8. | 56 |
| [`keyed_gap`](Gaps.lean#L65) |  | With four keys, one call and one request make a gap of 1/8 where the claim allows 1/2. | 54 |
| [`keyed_needs`](Gaps.lean#L87) |  | If a request also reads the point of the coins, a player with no call makes a gap of 1/2. | 118 |
| [`spoils_gap`](Gaps.lean#L101) |  | Two requests for slots among four meet with chance 1/4 where the claim allows 1/2. | 48 |
| [`overwrite_needs`](Gaps.lean#L126) |  | A new value at a point that another point names keeps the law, and one at a point that names itself changes it. | 10 |
| [`until_met`](Gaps.lean#L141) |  | Two hosts that differ in a bad state meet the premises, and one call reaches that state with chance 1/2. | 6 |
| [`trapped`](Witness/Engine.lean#L31) | [`Trapped`](Witness/Engine.lean#L22) | In a game of the engine with free calls and bad states, one call separates the two games by 1/&#124;Z&#124;, an opened cell closes the gap, and on bad states the gap is 1. | 152 |
| [`named`](Witness/Engine.lean#L61) | [`Named`](Witness/Engine.lean#L55) | The premises on overwriting hold for a point that another answer names, and the law changes if the overwritten points name it. | 18 |
| [`parted`](Witness/Engine.lean#L78) | [`Parted`](Witness/Engine.lean#L72) | Two hosts that part at a bad state meet the upper bound of Vrf.Late.until' with 1 = 1/4 + 3/4. | 31 |
| [`desks`](Witness/Desks.lean#L22) | [`Desk`](Witness/Desks.lean#L11) | Pins: what a desk answers to each call, which books of two entries are bad, and that a counted program on the hash stays a player with the same counts after one request and one other call. | 128 |
| [`spoiled`](Witness/Desks.lean#L63) | [`Spoiled`](Witness/Desks.lean#L52) | Slots and flags each meet the premises on spoiled books with the other term zero, one flag meets that bound, and two kernels meet the bound on good tables. | 70 |
| [`prefixed`](Witness/Desks.lean#L94) | [`Prefixed`](Witness/Desks.lean#L85) | The premises on prefixes hold, a query before the request separates the games by 1/(2&#124;D&#124;), and a query after it agrees with the reply in both. | 134 |
| [`coined`](Witness/Desks.lean#L120) | [`Coined`](Witness/Desks.lean#L113) | The premises on keyed coins hold with four keys, and one query gives 5/8 against 1/2. | 127 |
| [`planted`](Witness/Desks.lean#L174) | [`Planted`](Witness/Desks.lean#L162) | The premises of planting hold for two slots with notes, writes, stuck cells and tables that are not good, one query gives 5/8 against 1/2, and one stuck request meets the bound. | 182 |
| [`engineSpelled`](Witness/HeadsSecond.lean#L8) |  | Pin: the bound of the engine, for players with layers. | 130 |
| [`plantsSpelled`](Witness/HeadsSecond.lean#L14) |  | Pin: the three terms of the bound on planting. | 142 |
| [`booksSpelled`](Witness/HeadsSecond.lean#L20) | [`Calls`](../../../../../000001-threshold-ml-dsa/lean/Common/Oracle.lean#L67) | Pin: the bounds on spoiled books and on tables that are not good. | 45 |
| [`overwriteSpelled`](Witness/HeadsSecond.lean#L31) |  | Pin: a finite family of distinct points may be overwritten if the rest of the table names them. | 6 |
