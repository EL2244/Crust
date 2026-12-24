# Co-funded bundles and shielded rewards: the arithmetic

These files prove the arithmetic and counting in Appendix A of [the page on co-funded bundles](../../../notes/wallets/co-funded-bundles.md). They take as given that all parties open the hashes alike, so hashes, memos and signatures do not appear. In the names, a *seat* is an account's tile, the range of groups that it signs. The namespace is `Seat`.

`Ring` is the page's recursion for the running sums, modulo $2^{64}$, and `put` is rule 2's unsigned step across a tile. A guest's tile is one without the last group.

| Theorem | What it proves | Used in |
|-|-|-|
| `tele` | Over a guest's tile, the running sums telescope to its net value, modulo $2^{64}$. | Theorem S(b) |
| `put_true` | A guest's put that is at most $v(K)$ equals its net value and is nonnegative, if the bounds on that net and on $v(K)$ sum to less than $2^{64}$. | Theorem S(b) |
| `ring_balance` | The ring gives the bundle's balance over the integers, if its two sides differ by less than $2^{64}$. | Theorem S(b) and (d) |
| `cover` | If the guests' puts are nonnegative and sum to at most $v(K)$, then so do those of any set of tiles, with or without the holder's. | Theorem S(d) |
| `tiles` | The nets of consecutive tiles add up to the net of their union. | Theorem S(d) |
| `holder` | If the bundle and its transparent part balance, the holder's inputs equal its own outputs, $v(K)$ less the guests' nets, the fee note, the payouts and the surplus. | Theorem S(d) |
| `puts_and_holder` | Take a ring under the size bounds of `put_true` and `ring_balance`, whose puts pass rule 2's one comparison. Then every guest's put is its net value, and the holder's put is nonnegative. If the transparent part balances, the holder's inputs equal its own outputs, its put, the fee note, the payouts and the surplus. | Theorem S(b) and (d) |
| `one_seat` | Two runs with one viewing secret that pass the test of marks sign the same tile. | Theorem S(c) |
| `ids_once` | No id is used twice, if that holds for ids of outputs and each block has at most one draw, which names its height. The two kinds of id are distinct by type. | Theorem U |
| `funding` | If the transactions balance and the coinbase takes at most what it may, unspent transparent outputs and the pool's counter together grow by at most the block's issuance, and by exactly that if it takes all. | Theorem U |

`ring_balance` and `puts_and_holder` are in `SeatWitness.lean`, and the others in `SeatCounting.lean`.

`SeatWitness.lean` also has the instances. `sizes` shows that the size bounds hold for values below $2^{51}$ and 4,095 actions. `member` and `member_joint` are the page's payment by Alice and Bob, with a running sum that wraps. `seats` has two guests and a holder. Every tile, the holder's included, can pass the test of marks. If both guests' tiles carry one account's marks, the test refuses every tile, while both pass a run that looks for its mark only on the tile that it signs (`OwnMark`), and under another viewing secret neither does.

Four counterexamples show what the hypotheses are for. In `negative_put`, signed steps sum to $v(K)$ although one tile takes value, and the unsigned comparison refuses it. `needs_size` drops the size bound, `needs_guest` reads a put across the holder's tile, and `needs_height` has a draw that does not name its height.
