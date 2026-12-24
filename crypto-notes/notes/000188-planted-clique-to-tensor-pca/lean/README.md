# From planted clique to tensor PCA and hypergraphs, in Lean

If planted cliques of every size o(√N) are hard for circuits to find, then tensor PCA of every order P ≥ 3 is hard at every strength o(n^(P/4)), and a faint set of between n^(1/3) and √n / ln n vertices is hard to find in a hypergraph. Both theorems are proved as printed, with real Gaussians, real biases and the sizes of Boolean circuits, and so is the extension of the second to every bias o(1) and size o(√n). The planted clique assumption is the only hypothesis. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](CliqueToHypergraph/Definitions.lean) and [Statements](CliqueToHypergraph/Statements.lean), about 150 lines in all. Mathlib supplies the measures, Gaussians and asymptotics. They use the shared library's finite probability (`Law`), circuit size (`HasCirc`) and two one-line definitions: `stdGaussian`, a vector of independent standard Gaussians, and `uniformSphere`, its direction. A circuit reads and writes a real number as a sign and its binary digits.

| Paper | Statement | Theorem |
|-|-|-|
| Assumption 1.1, Definitions 1.2 and 1.4 | `PlantedCliqueAssumption`, `PcaSolvable`, `withDenseSubhypergraph` | |
| Theorem 1.3 | `CliqueToTensorPca` | `clique_to_tensor_pca` |
| Theorem 1.5 | `CliqueToSubhypergraph` | `clique_to_subhypergraph` |
| Theorem 5.1 | `Tradeoff` | `tradeoff` |
| After Theorem 5.1, the extension of Theorem 1.5 | `CliqueToVanishingBias` | `clique_to_vanishing_bias` |
| Section 4, on cliques of size √(N / lg N) | `OneSizeSuffices` | `one_size_suffices`, `pcaIsHard_of_one_size` |

`Sanity/` shows that the problems are neither hard nor easy for a silly reason. Polynomial circuits do find cliques of size C√N, do find the set in a hypergraph by counting degrees (the remark after Theorem 1.5), and do solve tensor PCA by unfolding at the strength n^(P/4+δ) for every small δ > 0 (`unfolding_finds_signals`), so the exponent P/4 in Theorem 1.3 is exact. Circuits of unbounded size succeed well inside the ranges of the theorems, so the theorems are about cost. Such circuits find cliques of size 32 ln N, sets with θ² s^(P−1) ≥ C ln n (`faint_sets_found_by_search`) and signals of strength C √(n ln n) (`weak_signals_found_by_search`). No polynomial circuit finds a clique of one vertex, and no circuit solves tensor PCA at strength 0. The graph is Mathlib's `G(N, 1/2)` with a clique added (`pr_withClique`).

## The proof

As in the paper, one reduction gives both theorems. The paper's Main Lemma reduces planted clique to a block planted in an array of Gaussians. Here the array is a table of independent signs, so that the whole reduction is finite probability (`findable_of_tableSolvable`, in [CliqueToTable](CliqueToHypergraph/Reduction/CliqueToTable.lean)). Its solver has to output a richer set than the paper's, with |V ∩ S|² ≥ n^(1/4) |V| in place of 100 |V|. A hypergraph is a part of such a table, and a Gaussian tensor is made from one.

| Folder | Step | Main lemma | Paper |
|-|-|-|-|
| `Forgery`, `Prediction` | The forged table fools the solver, or the solver predicts the score | `fooled_or_predicts` | 5.2–5.4 |
| `Learning` | What can be predicted can be learned, by the XOR lemma | `learnable_of_predictor` | 5.5 |
| `Ladder` | Some cheap score responds, and is unpredictable or very quiet | `ladder` | 5.6–5.9 |
| `Table` | Uncorrelated entries inside the clique are enough | `lists_of_tableSolvable` | Section 2.3, Lemma 5.3 |
| `Clique` | A rich set leads to the clique | `findable_of_lists` | Section 5.1 |
| `Tensor` | Sum the table, add noise and rotate | `tableSolvable_of_pcaSolvable` | Theorem 5.1 |
| `Circuits`, `Signs` | Circuits that compute with real numbers; independent signs | `hasCirc_threshold` | Section 5.5; inside Lemmas 5.3 and 5.4 |

The lemmas have the same purposes as those in the paper, but different constants. The part named `C` in the Lean code includes what the paper calls R. The argument takes a different course from the paper's mainly in five places, and those parts of the proofs in the paper are therefore not checked. Files with smaller departures note them at the top.

- The sums over the extra vertices become signs, and a discrete channel copies each of them where the paper adds correlated noise. To reach tensor PCA, a table of higher order is summed once more and smoothed with noise, which takes a central limit theorem in total variation.
- The weights on the edges between A and B are magnitudes of sums of signs, and the predictor reflects a row where the paper uses Gaussian regression. A biased coin, with no Gaussian noise, turns each inner product into a sign, and another does the same for each stored score.
- The ladder fixes the best auxiliary clique at each step, and does not stop at a random time.
- Rounds of counting neighbors on fresh vertices replace the spectral algorithm of Alon, Krivelevich and Sudakov, which is therefore not assumed.
- A threshold gate with real weights has a small Boolean circuit, by Muroga's theorem. So nothing is rounded.

Not formalized: the Main Lemma as printed, the published algorithms (at their sharp constants) and lower bounds that the paper cites for comparison, and its estimates of the constants in Section 4.

To check these proofs, run `python3 check.py planted-clique-to-tensor-pca` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
