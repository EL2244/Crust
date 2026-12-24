# A mixing bound for separately checked shuffles

These files prove the bounds of Theorem 1 and Corollary 4(i) of [the mixing bound for shuffles](../../../notes/zero-knowledge/shuffle-mixing-bound.md) from a hypothesis on the group, and prove that hypothesis for $A_n$ with $n\ge 10$ and $D=\lfloor n/2\rfloor$. The theorem says that a product of independent uniform factors in a finite group $G$ stays nearly uniform, counting aborts, when each factor must pass a test of its own. All names are in `ShuffleMix`.

The hypothesis on the group is `Quasi G D`, with $D>0$: every nonzero space of mean-zero real functions on $G$ that is invariant under right translation has dimension at least $D$. It holds when $D$ is the least degree of a nontrivial complex irreducible representation, since such a space extends to a complex representation of the same dimension with no fixed vector.

## The games: Game.lean

Stages are numbered from 0 to `B`, so the page's number of stages is `B + 1`. Test $t$ is a function `f t` from $G$ to $[0,1]$, with mean $p_t$, and `e t` is the bijection applied before stage $t$. `real f e B` and `ideal f B` give the probability of each outcome, which is a group element or an abort that shows every factor and result. `distance` is the statistical distance $\Delta$ between them.

| Theorem | What it proves |
|-|-|
| `game_bound_means` | Given `Quasi G D`, $\Delta^2\le\frac{1}{4}D^{-B}\prod_tp_t(1-p_t)$. |
| `game_bound` | Given `Quasi G D`, $\Delta^2\le 4^{-B-2}D^{-B}$. |
| `game_bound_alternating` | The second bound for $A_n$ with $n\ge 10$ and $D=\lfloor n/2\rfloor$, with no hypothesis on the group. |
| `eight_stages` | For $A_{1024}$ and eight stages, $\Delta\le 2^{-40}$. |
| `parity_meets_bound` | In the group $\{\pm 1\}$, tests that pass only on 1 give $\Delta=2^{-B-2}$, the bound for $D=1$. |
| `distance_eq` | $\Delta=\frac{1}{2}\mathbb{E}\vert F-\mathbb{E}F\vert$, where $F$ is the density of the product over the runs in which every test passes. |
| `real_sum`, `ideal_sum` | The probabilities in each game sum to 1. |

## Two dummies: Dummies.lean

There are `m` real items and two dummies, the factors are uniform in $A_{m+2}$, and `c t` is any fixed permutation applied before stage $t$. When all tests pass, `realD f c B` shows the positions of the real items, and `idealD f B` shows a uniform injection. `distance_dummies` proves that their distance is that of the games above when `e t` is replaced by conjugation by `c t`. So `dummies_bound` gives $\Delta^2\le 4^{-B-2}D^{-B}$ under `Quasi` for $A_{m+2}$, and `eight_stages_dummies` gives $\Delta\le 2^{-40}$ for 1,022 real items and eight stages, with no hypothesis.

## The alternating group: Alternating.lean

`quasi_alternating` proves `Quasi` for $A_n$ with $n\ge 10$ and $D=\lfloor n/2\rfloor$. The page's Lemma 3 gives $D=n-1$ in its place, for $n\ge 6$, on paper.

## The mixing inequality: ChainMixing.lean

`chain f1 ps` is the density $F$, defined by repeated convolution. Here `f1` is the first test, and `ps` lists the other stages, last stage first, each as a test together with the inverse of its bijection. `mix_of_quasi` proves that `Quasi G D` implies the mixing inequality `Mix G D`, which is Lemma 2. `chain_mean_product_bound` and `chain_mixing_bound_of_quasi` bound $\frac{1}{2}\mathbb{E}\vert F-\mathbb{E}F\vert$, and give the first two theorems of the table.
