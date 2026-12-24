# One lattice answer for both spend authority and balance

These files prove the two counts in Lemma 2 of [the page](../../../notes/signing/authority-balance-answer.md), which says that hashed tags bind a hidden value under any published key, even a malicious one.

The key is a list of rows over a ring $R$, with a ring map $\phi$ from $R$ to a finite field $F$. An *opening* is a short $c$ with $\phi(c)\ne 0$, together with a short vector that satisfies every row. The tags on a value $v$ are $w_l+\chi_lv$. A challenge $\chi$ is *bad* if some opening meets the tags with a value other than $v$. Each such opening does so for only one $\chi$, so counting openings counts bad challenges.

`RankinCover.lean` (namespace `TagBindingCount`) has the argument in any finite-dimensional inner product space.

- `bad_challenge_count` and `bad_challenge_density` bound the number and the density of bad challenges, in terms of the number of short lattice points. This is the first bound of Lemma 2(a).
- `opening_count_bound` bounds the number of openings that meet the tags, up to units, when $\chi$ is not bad. It assumes that no nonzero short lattice point vanishes under $\phi$ on the value row and all the tag rows, which the page calls sparseness. This is Lemma 2(b).

`CyclotomicRingCover.lean` (namespace `TagBindingRing`) restates the counts as `bad_challenge_count_ring` and `opening_count_ring`, in $\mathbb{Z}[X]/(X^d+1)$ with $d$ a power of two, the units $\pm X^i$ and the page's weighted norm. It imports [the norms of openings](../../commitments/field-challenge-stateless-balance/OpeningNorms.lean) from the balance argument's folder.

`Witness.lean` shows that the definitions are not empty.

- `word` is the page's map $\phi$ for $d=128$. It sends $g$ to 0 and is onto a field whose order $N$ is proved prime (`word_g`, `N_prime`). `bad_challenge_page` is the first count with this map, five tags and 24 for the rank plus the number of rows.
- A key made from a short secret has an opening, which meets honest tags for every challenge (`key_opens`, `honest_meets`). With a false offset, some challenge is bad (`false_offset_bad`). With such an offset, every challenge is bad if there are no tags, or if the words can be chosen after the challenge is known (`no_tags`, `challenge_first`).
- `sparse_instance` gives a sparse matrix with two rows for each entry of the secret, and `sparse_widths` checks its conditions at the page's widths. The page's keys have 10 rows and rank 14, or 11 rows and rank 13, and with so few rows this instance reaches only rank 5. Under the zero matrix, which is not sparse, the second count fails for some row widths and some norm bound (`sparse_needed`).

The number of short lattice points and the probability that the key matrix is sparse are bounded on paper, in Lemma 1. The oracle bounds and the parameter values are also outside these files.
