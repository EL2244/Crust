# Lower bounds against forgers that redraw the oracle, in Lean

This folder proves the [lower bounds for stateless random-oracle signatures](../../../notes/signing/signature-redraw-floors.md) in the late game, where the forger may redraw oracle answers after its last signature. It has the five lower bounds of the main theorem and the finite theorems under them. Each bound comes from a generic forger with unlimited computation. The folder also proves that the subset tree and the chain tree are secure in that game and meet the bounds.

## The model

Oracle inputs (cells), values and randomness range over finite types. Algorithms are decision trees, and a bound on queries is a bound on a tree's depth, for all keys and strings. This is narrower than the page's model. Some statements assume `qS + v ≤ q`, where `qS` is the signer's depth, and others only `qS ≤ q` and `v ≤ q`. Signatures of at most $\ell$ bits form a type with at most $2^{\ell+1}$ elements.

There are three classes of late forgers. Those of `Level` query and redraw. Those of `LevelR` may also restore a value that they drew themselves. Those of `LevelT` may restore any value that a party has read or drawn, as on the page. The lower bounds assume only `Level` or `LevelR`, and `levels_nest` proves that `LevelT` implies `LevelR`, which implies `Level`.

The page's $q_G$, $n_0$ or $g_0$, $Q$, $\lambda$ and $\ell$ are `Q0`, `t0` (or `n0`, `g0`), `qs`, `lam` and `l`. In names and comments, a *floor* is a lower bound, a *call* is a query, a *law* is a distribution, and *coinless* means deterministic. The namespace `PlainSigFloors` is shared with [the folder for the plain game](../plain-signature-floors), which imports this model.

## The main theorem

The statements are in `MainStatements`. As on the page, they take a perfectly complete scheme with a deterministic verifier, at least $2^{2\lambda}$ messages, and level $\lambda$ for $Q$ signatures against the forgers in the table. They also assume $q_G\le q$, `qS + v ≤ q` and $\lambda\le q$. Each says that for every $\varepsilon>0$ and every exponent $c$ with $q\le\lambda^c$, there is a $K$ such that the bound holds with $\varepsilon$ in place of $o(1)$ once $\lambda\ge K$ and, in (a) to (d), $\lambda^K\le Q\le 2^{\lambda}$. The proofs take $K$ above $e^{40000}$, so these five theorems say nothing at practical levels.

| Part | Theorem | Forgers | Further hypotheses |
|-|-|-|-|
| (a) | `main_a` | `Level` | $q/v\ge K$ |
| (b) | `main_b` | `Level` | |
| (c) | `main_c` | `Level` | $\ell\ge 1$ |
| (d) | `main_d` | `LevelR` | Fixed queries; $\ell\ge 1$ |
| (e) | `main_e` | `LevelR` | Fixed queries; $Q=1$; at most $2^{\lvert pk\rvert+\ell+2}$ pairs of a key and a signature |

The theorem `main_instance` shows that subset trees meet all these hypotheses, beyond every $K$. For integers $t\ge 5$ and $e\ge 10$, the tree with $b=2^t$ and $k=L=2e$ has level $\lambda=te$ for up to $2^{\lambda}$ signatures against all three classes, with $q=10e^24^t$. It has $v\log^2(q/v)\le 30\lambda^2$, the order of (a) at $Q=2^{\lambda}$, and for $t=5$ it has $q\le 410\lambda^2$, the order of (b). Its key and signature together take at most $9t4^te^3$ bits. For fixed $t$ this is $O(\lambda^3)$, which at $Q=2^{\lambda}$ is above (c) and (d) by logarithmic factors.

Chain trees close that gap. The statements are in `ChainInstanceStatement`, and hold at every integer level $\lambda\ge 4^{13}$ against all three classes, for $q\le\lambda^c$. Each names its scheme and holds for every encoding of the stated kind, and such encodings are shown to exist.

| Part | Theorem | Scheme | Signatures | Least $q$ | Length |
|-|-|-|-|-|-|
| (c) | `chain_instance` | `chainAt` | $2^{\lambda}$ | $\lambda^3$ | $\ell\le 30\lambda^3/\log^2\lambda$, with $v\le\lambda^{5/2}$. The left side of (c) is at most $150(c+3)\lambda^3$ |
| (d) | `fixed_instance` | `fixedAt` | $2^{\lambda}$ | $\lambda^3$ | $\ell\le 30\lambda^3/\log\lambda$. The left side of (d) is at most $30(c+3)\lambda^3$ |
| (e) | `slot_instance` | `SLOTF` | 1 | $\lambda^2$ | $\lvert pk\rvert+\ell\le(\lambda+5\lfloor\log_4\lambda\rfloor)^2=(1+o(1))\lambda^2$ |
| Adaptive, one-time | `slot_adaptive_instance` | `SLOT` | 1 | $\lambda^2$ | $\lvert pk\rvert+\ell\le 10\lambda^2/\log\lambda$ |

Each chain of `fixedAt` has one step, and the parameters of Proposition 23(ii) are in `costFixed`. The two slots keep their level under early redraws. By `range_top`, $Q=2^{\lambda}$ lies beyond every $K$ for large $\lambda$, and `ChainChecks` applies `main_c`, `main_d` and `main_e` to the first three schemes.

## The theorems under it

The verifier is deterministic unless the table says otherwise. The last column gives the file that holds the statement.

| On the page | Theorem | Form proved | Statement |
|-|-|-|-|
| Section 4, one run in all the blocks | `redraw_tail` | For every choice of a time in each block | `FloorStatements` |
| Theorem 6 | `no_rewind_floor`, `prGood_ge` | As on the page. The second bounds the probability of a world with completeness $\eta$ | `LevelFloorStatements` |
| Corollary 7 | `no_rewind_explicit` | The explicit bound $t$, with at least $t^2$ messages | `LevelFloorStatements` |
| Theorem 8 | `no_rewind_floor_end_to_end` | With the first choice of $(p,\varepsilon)$ in Lemma 5 | `FloorStatements` |
| Corollary 9 | `no_rewind_level` | As on the page | `LevelFloorStatements` |
| Lemma 10 | `weight_sum_bound` | For every partial sum | `NoRewindStatements` |
| Lemma 11 | `rule_step_bound` | For every rule that pins values of mass at most $2^{-\gamma}$, given $\mathcal{K}$ and the past | `NoRewindStatements` |
| Inequality (1) and its forger | `ineqBadSet`, `forgerExplicit` | For any odds that depend on the time of first reading | `NoRewindStatements` |
| Theorems 12 and 13, first claims | `weighted_floor`, `weighted_floor_theta` | With the first choice of $(p,\varepsilon)$, and planting in $4nq2^{\gamma}$ queries | `NoRewindStatements` |
| Theorem 12, second claim | `asymptotic_floor_const` | As on the page | `AsymptoticStatements` |
| Theorem 16 | `redraw_floor`, `redraw_floor_best` | Each scale, and the best of $J$ scales | `ShortSignatureStatements` |
| Corollary 17(i) | `short_sig_forged` | As on the page | `ShortSignatureStatements` |
| Lemma 18 | `moment_bound` | The pieces, their tail and moment bounds, and the probability of hitting one | `PinnedHitStatement` |
| Theorem 19 | `verifier_floor`, `verifier_floor_coins` | In the second, the verifier's decision is randomized | `RewindStatements` |
| Theorem 19, at level $\lambda$ | `verifier_floor_level` | With explicit constants | `RewindStatements` |
| Theorem 20 | `redraw_floor_form` | Each scale | `ShortSignatureStatements` |
| Theorems 16 and 20 | `redraw_floor_coins` | The verifier's decision is randomized | `ShortSignatureStatements` |
| Corollary 21(i) | `short_sig_forged_fixed` | The verifier's decision is randomized | `ShortSignatureStatements` |
| Proposition 22 | `tree_forge_bound` | The subset tree's query counts, fixed queries, completeness and security | `TreeSchemeStatement` |
| Proposition 23, adaptive verifier | `chain_forge_bound` | The query counts, signature size, completeness and security of `CHAIN` | `ChainTreeStatement` |
| Proposition 23, fixed queries | `chain_fixed_bound` | The same for `CHAINF`, and its fixed queries | `ChainFixedStatement` |
| Proposition 23(iii) | `slot_forge_bound` | The query counts and completeness of `SLOT` and `SLOTF`, and the bound $(t+v)2^{1-\lambda_0}$, also with early redraws | `ChainFixedStatement` |
| Proposition 23, encodings | `constSumExists`, `sumKShort`, `listsExist` | A constant sum when $2^{\lambda_0}(kw+1)\le(w+1)^k$; the sum $k$ when $2k\le 2^w$ and $2^{\lambda_0+1}\le\binom{2k-1}{k}$; a list of $k+D$ chain values for depths that add up to at most $D$ | `ChainTreeStatement`, `ChainFixedStatement` |
| Proposition 23, costs | `costAdaptive`, `costFixed`, `costSlot` | Upper bounds on the lengths, the parameters and the queries, with $\varepsilon$ for $o(1)$, at integer levels. For (iii) in the form of (ii), see `slot_instance` | `ChainCostStatement` |
| Section 9, large key generation | `coinless_floor` | Fixed queries; the finite form | `ShortSignatureStatements` |

The statements with $\varepsilon$ for $o(1)$ also start far beyond practical levels. The proofs use thresholds above $e^{40000}$ on $Q$ in `asymptotic_floor_const`, and on $\lambda$ in `short_sig_forged` and `short_sig_forged_fixed`. In the three costs they exceed 500, on $w$ and on the ratios behind each $\ll$.

In Theorems 16 and 20, the statements say that there are numbers $\zeta_j$, $v_j$ and $\iota_j$ with the page's bounds on their sums. They do not depend on $J$, $\gamma$, $\vartheta$ or $h$. Theorems 19 and 20, Corollary 21(i) and `coinless_floor` assume fixed queries, as on the page, and only their forgers restore answers.

A verifier with a randomized decision is a decision tree that ends in a map from its randomness to a verdict. By `coinTransfer`, replacing it by one that accepts when it would accept with probability at least $\alpha_V$ loses at most $\alpha_V$ of completeness, and a factor $\alpha_V$ of a forger's success.

In the subset tree, addresses are typed and the oracle is drawn at the start. The maps that read an answer as an index or a digest are assumed to be balanced, and `balancedExists` gives such maps whenever the size of the target divides the number of answers. Security is proved against all three classes of forgers.

The chain tree is treated in the same way. All cells have one type of answer, which balanced maps read as a value, an index or a digest, so an index comes from a single answer. The security bound holds for up to $a^{L-1}$ signatures, for any antichain, and for any $r_0$, $k'$ and $b$ with $2^{\lambda_0}r_0^{k'}\le b^{k'}$ and $2^{\lambda_0}a^L\le a^{r_0}$ (`Shape`). By `pageShape`, the page's values qualify. With fixed queries, the signature also lists the digest. The game with early redraws is in `AnytimeGame`: the forger may redraw and restore at any time, and the signer reads the oracle as it stands. The probabilistic part of these proofs is done once, in the `HashGraph` files, for any scheme whose honest values form a graph of cells.

## Checks on the model

These are in `NonVacuityExample`, `GameChecks` and `ChainChecks`.

- `hyps_satisfiable` gives a scheme that meets every hypothesis of Theorem 8.
- `noM_false` and `noQ0_false` show that the theorem fails without its hypothesis on the number of messages, or without the one on key generation. The second uses a scheme with one secret for each message, whose security `tb_sound` bounds crudely.
- `table_level` shows that this scheme reaches every level, for any number of signatures, with $v=1$. So parts (a) and (b) of the main theorem need their bound on key generation.
- `advLazy_eq` shows that, without restores, drawing the oracle lazily or at the start gives the same advantage.
- `full_game_restores` shows on a scheme with four cells that a forger of `LevelT` can put back what key generation, the signer and its own queries have read.
- `redraw_takes_effect` shows on a scheme with one cell that the final verifier reads the redrawn value.
- `replay_no_level` shows that a scheme has no level $\lambda>0$ if a signature on one message always verifies for another. By `constant_depths_no_level`, a slot that opens the same depths for every digest has none either, and by `constant_digest_no_level` neither has a chain tree that gives all messages one digest.
- `levelAny_nest` shows that a level with early redraws is a level for `LevelT`, and `early_redraw_takes_effect` shows on a scheme with one cell that redraws and restores may come before a signature at one query each, that the signer reads them, and that they last.
- `large_instance` shows that the arithmetic conditions on $\lambda$ in the proofs of (c) and (d) hold from some level on, for one choice of the constants.
- `chain_128` gives a chain tree with an adaptive verifier and values of 142 bits that has level 128 for $2^{64}$ signatures of 107,424 bits, and meets the main theorem's hypotheses on the scheme with $v=2{,}989$ and $q=2^{21}$. By `floor_128`, which is Corollary 9 at that size, every scheme with these hypotheses, this level and this $q$ has $v\ge 19$.
- `slot_128` gives a slot with fixed queries that has level 128 for one signature, with $v=73$, $q=2^{11}$ and 19,865 bits for key and signature.

In the folder for the plain game, `instLevel` and `instKeySig` give schemes that meet the hypotheses of Corollary 9 and of Theorem 19 at arbitrarily large $\lambda$.
