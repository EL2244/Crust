# What consensus must check, and swaps without a shared transaction

The files here prove the combinatorial core of [the page of the same name](../../../notes/systems/consensus-checks-swaps.md), and the accounting of that page's swap. Amounts are natural numbers, and hashes, signatures and probabilities play no part. What is not listed below is proved on paper, including the parts of Theorem 6 on approvals, recovery and spending, and Lemma 6 on privacy.

`Polarity.lean` and `Cycles.lean` declare the namespace `WriteSolvency`, where each write sees a finite set of writes and claims a finite set of credits.

| On the page | In Lean | What is proved |
|-|-|-|
| Theorem 1 | `blind_cycles` | If each write sees itself, conditions (a) to (d) are equivalent. |
| Theorem 2 | `kernel` | A set with a fractional kernel is solvent. |
| Lemma 1 | `pair_causal`, `rps_mints`, `rps_safe` | With causal seeing, it is enough to exclude blind pairs. Three writes that see each other in a cycle can mint on one credit, and are solvent on the page's three credits. Here only writes of positive outflow are checked, and `polarity` shows that this solvency is condition (b). |
| Lemma 2 | `prefix_mints`, `cover` | With monotone, causal seeing, a prefix that ends at the later write of a blind pair is not solvent. Without monotonicity, three writes with a blind pair have solvent prefixes. |
| Theorem 3 | `closed_union`, `gfp`, `closed_exits`, `ring_exits`, `twins_mint` | With stable certificates, the union of sets closed at two logs is closed at any common extension, and a finite set has a greatest closed subset. With sound certificates and no blind cycle, a closed set exits at most the minted value. Three writes that fund each other in a cycle meet the hypotheses and attain the bound, and a blind pair exits twice the mint. |
| Proposition 1 | `load_mints` | If each statement follows from itself, the set that holds one statement is closed. |
| Corollary 1 | `deal` | Netting on any graph pays out at most what was put in, if each party's deposit and in-edges cover its payout and out-edges, and each of its in-edges is listed as an out-edge by a sender among the parties. |
| Theorems 4(c) and 5(c) | `keys` | A key set that meets each of $k$ disjoint sets has at least $k$ keys. |
| Corollary 2 | `share`, `two_keys`, `one_key`, `pairs_attain`, `fixed_single` | Along one chain of a solvent `KeyLedger`, rival spends that are each acceptable in the next block share a key. For the rest, each unspent note can be spent alone at every anchor, and a spend stays acceptable until the end of the epoch after its anchor's. If epochs have at least two blocks and every spend of a note names one key, that key never changes while the note is unspent. Let $k$ notes from earlier epochs stay unspent along the chain. A spend of them anchored before the last block of its epoch names at least $2k$ keys, if spends of disjoint sets of notes name disjoint keys and so do spends anchored two epochs apart. On a chain where nothing is spent, the ledger `pairs` meets the hypotheses of (b) and attains the bound, and the ledger `fixed` meets those of (c). |
| Theorem 5(b), sufficiency | `region` | At most $k+1$ values, each at most $B$ and pairwise with $\max+k\min\le B$, sum to at most $B$. |

`Swap.lean` formalizes the chain of Section E with rule (U), together with a witness for each included transaction under rules (R1) to (R5), Leg, Leg claim and Last. Each word is represented by the value it opens to and each commitment $q_i$ by its account. One more field of a deal stands for the salts and the other inputs of $d$, so that different digests are different deals. Tags and readings are left arbitrary, and the prefixes of one chain stand for a chain and its extensions. Rule (R4) is imposed in every asset. The rule on the page implies this, because an account reads costs only in its two.

| On the page | In Lean | What is proved |
|-|-|-|
| Lemma 3 | `own_hit`, `nonce_once`, `walk_hits`, `walk_counts` | The hit at a nonce is the account's own transaction with that nonce, if it has one, and nonces do not repeat. For each of the account's transactions with a smaller nonce than a walk's end, a walk to its slot exists, and that walk and the transaction's own cost together count no more than the whole walk. The whole walk also counts the sum of those costs. |
| Lemma 4 | `ok_mono`, `abort_mono`, `excl`, `decided`, `decided_taken` | A status is permanent, is never both, and is decided once the epoch has ended or both tags are taken. |
| Lemma 5 | `leg_unique` | At most one position opens to a given leg. |
| Theorem 6(a) | `supply` | Fees, exits, balances and open legs add up to at most the deposits, in each asset. |
| Theorem 6(b2), in part | `same_branch`, `payout` | Claims of the two legs are made by the deal's parties, on the same branch. A claim counts what the partner gave on ok, and what its owner gave on abort. |
| Section F | `witnesses`, `deal_ok`, `deal_aborts` | A swap of 50 for 70, closed with Last and claimed in the next epoch, meets all the rules and succeeds. If the second leg never comes, the first is open until the epoch ends and can then be claimed. |

`SetPairs.lean` holds the namespace `SkewSetPairs`. There `skew_bollobas` is the bound on skew set pairs behind Theorem 5(d). The file also serves [routed nullifiers](../../../notes/sets/routed-nullifiers.md), where that bound is Lemma 11 and `ratchet_bound` is the first bound of Theorem 7.
