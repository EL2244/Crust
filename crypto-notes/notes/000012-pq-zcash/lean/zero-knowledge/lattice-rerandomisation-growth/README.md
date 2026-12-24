# Lean for four limits on rerandomizing a proof without recursion

These files prove Lemmas 4 and 14 of [Four limits on rerandomizing a proof without recursion](../../../notes/zero-knowledge/lattice-rerandomisation-growth.md). The first is a lemma of probability and the second of linear algebra. The page's statements about lattices, Gaussians and running times are argued on paper.

## Lemma 4: RerandomisationSharing.lean

A hop applies a real multiple of one of at most $2^F$ maps to its input, and adds a shift. Its randomness, which the file calls *coins*, has density at most $W$ against a distribution that ignores the input. Suppose that the input and output are $\varepsilon$-close to independent, with an output whose tail beyond radius $t$ is at most $\delta$ in every direction. The lemma says that the randomness is then *shared*, except with probability $d+(4W/d)(2^F\delta+\varepsilon)$. This means that at least a share $d/(2W)$ of the inputs could have drawn it, and would have landed within $2t$ of one point.

In Lean there are finitely many inputs and headers. The randomness fixes the output header (`cp`), the index of the map (`ix`), the scalar (`sc`) and the shift (`y`). The names below are relative to the namespace `SharedCoinWalk.SharedAcceptedCoins`.

| Theorem | What it says |
|-|-|
| `shared_randomness` | The lemma, with countable randomness and a hop that may abort. Closeness is assumed for the joint distribution of input header, input and output. |
| `core` | Two outputs that both pass the tail test along their difference are within $2t$ of each other. |
| `Sys.frame_lin` | The lemma for one input header, with randomness from a finite set. |
| `SysM.frame_lin` | The same with countable randomness, and a hop that may abort. |
| `const_K`, `SysM.shK` | The choice of constants that makes the probability at most $2d$. |
| `ShareTailBounds.ctl_close`, `ShareTailBounds.ctl_F` | Examples in which the conclusion fails without closeness to independence, or without the bound on the number of maps. |
| `ShareControls.nonvac`, `ShareTailBounds.nonvac`, `ShareTailBounds.nonvac4` | Examples that meet all the hypotheses with a bound below 1: one map with a secret sign and rejection, 100 maps on 100 inputs, and two distant clusters of inputs of which the randomness accepts one. |
| `ShareTailBounds.nonvacM`, `ShareTailBounds.shared_M`, `ShareTailBounds.ctl_M` | The 100 maps with countable randomness. They meet the hypotheses for $t\ge 1$, where the lemma gives the bound $2/5$. At $t=1/2$ no randomness is shared. |
| `Law.ofMeasure`, `ShareControls.tight` | A probability measure under which the headers are measurable is an admissible $Q$, and the bound $2t$ of `core` is attained. |

In the examples that satisfy the hypotheses, the outputs are bounded, $t$ is at or beyond their radius and $\varepsilon=0$. Hence all randomness is shared there, and the terms in $\delta$ and $\varepsilon$ are not exercised. In the example with one map, a single input already reaches the share $d/(2W)$; the others need several inputs.

## Lemma 14: ThinFatLemma.lean

The letters here are those of the page's Section E, where $t$ counts columns and $\epsilon$ is a vector. Let $\mathcal{V}$ be a space of matrices with $t$ columns, of dimension at most $L$, and let $n_0>0$. Then there are $t$ subspaces of dimension below $n_0$, depending only on $\mathcal{V}$ and $n_0$, with the following property. If the vectors $x$ whose outer product with $\epsilon$ lies in $\mathcal{V}$ form a space of dimension $b$, and $`L<bn_0`$, then one of those subspaces contains $\epsilon$.

This is `ThinFatColumns.thin_fat`, where $\epsilon$ is written `ep`. The subspaces are the column spaces at the end of the loop in the page's proof. The loop stops (`run_exists`), and every run of it, whichever columns it picks, keeps $\epsilon$ in one of them (`thin_fat_run`). `instance_proper` meets the hypotheses where all those subspaces are proper, and `tight` shows that the result fails at $L=bn_0$.
