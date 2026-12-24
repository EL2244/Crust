# Pages: the counting lemmas and one store and load in Lean

These files prove most of the counting arguments behind [the construction of pages](../../../notes/short-proofs/stored-polynomial-oracle.md), which carry a vector from one hash-based proof to another. They show that few vectors can match an arbitrary tree, that random evaluations (the *pins*) single out one of them, and that a vector which matches few leaves rarely passes a random comparison. They join these facts for one store and one load with ideal challenges. Hashes, oracles and the base IOP are not modeled. The random-oracle argument of Theorem 1 is proved on the page.

## PinLoadLemmas.lean

The namespace is `StoredVectorPages.Pages`. The code is abstract: all that is asked of it is that any $k$ positions determine the message.

| Theorem | What it shows | In the text |
|-|-|-|
| `list_bound` | The counting bound on the messages that agree with a partial word in at least $a$ positions | Lemma 2(a) |
| `eq_points` | Distinct polynomials of degree at most $d$ agree on at most $d$ points | Lemma 3(a), for one point |
| `pin_count`, `pin_prob` | A bound on the tuples of pin points at which another member of the list meets a fixed message, as a count and as a probability | Lemma 3(b), for all $s$ points, with the counting bound |
| `load_count` | A message with fewer than $a$ agreements passes at most $(a-1)^t$ of the tuples of $t$ positions | Lemma 4(a), for uniform positions |
| `load_exact` | A message that agrees with an honest encoding in $k$ positions is the encoded message | Lemma 4(b) |
| `link_consistent` | Outside the bad pin points, a member of the list that fits the pins is the stored message | The last step of (W1) |
| `rs_mds`, `pin_prob_rs` | The hypothesis on the code, and the pin bound, for interleaved Reed–Solomon codes | Lemmas 1 and 3(b) |

The Reed–Solomon instance uses the monomial basis. As on the page, the entry in row $r$ of column $j$ is the coefficient of $Z^{rm+j}$ (`flat_coeff`).

## PageGame.lean

The namespace is the same. `Wins` says that the loader's copy differs from the stored vector, fits its pins and matches the tree's word at the drawn positions. `Groups` is the position distribution of Section A.

| Theorem | What it shows | In the text |
|-|-|-|
| `load_groups` | A set of fewer than $a$ positions holds all $t$ draws with probability at most $((a-1)/n)^t$, for any grouping | Lemma 4(a) |
| `store_load` | Fix the word and the stored vector, draw the pin points, let the loader pick its copy by any rule, and draw the positions. It wins with probability at most $`\varepsilon_{\mathrm{pin}}+\varepsilon_{\mathrm{ld}}`$, with the counting bound | (W1), for one store and one load |
| `store_load_P1` | With $q=2^{256}$, $(k,m,n)=(1024,8,16384)$, $s=24$ and $t=32+2$, that probability is at most $2^{-136}$. An example supplies the field and the points | Section I |
| `late_tree_wins`, `late_copy_wins`, `no_pins_wins` | A tree chosen after the pins, a copy chosen after the positions, or a scheme without pins lets the loader win always, the first if $`s<km`$ and the second if $`s+tm<km`$ | Proposition 1, cases 2, 3 and 6 |

## MultiPointLeaves/LinkSoundness.lean

The namespace is `MultiPointLeafLink`. Here each leaf holds the values of one polynomial on several points, and different leaves have disjoint sets of points. Any distinct points, $s$ to a leaf, give such a layout (`layout_of_injective`). `layout_P1` in `Instances.lean` has 16,384 leaves of 8 points, on which the bound of `exact_root` is met.

| Theorem | What it shows |
|-|-|
| `list_bound`, `poly_list_bound` | The counting bound on the list |
| `exact_root` | Under an honest root, any other polynomial within the degree bound agrees on fewer than $k$ leaves |
| `pin_count`, `card_badPin` | The pin bound for one pair, and for a set of possible stored polynomials, which gives the factor $\ell$ of Theorem 1 |
| `strata` | Lemma 4(a) for one group, with a uniform position in each of $t$ equal intervals |
| `link_sound` | Outside the bad pin points, a different polynomial that fits the pins passes those positions with at most the probability of Lemma 4(a) |

Two counterexamples mark the limits. `degree_needed` shows that the degree bound cannot be dropped, and `unequal_strata` checks a numerical case in which intervals of unequal length exceed the bound.
