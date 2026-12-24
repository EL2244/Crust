# Formal proof

This project proves the results of the paper in Lean 4.34.1 with Mathlib, for the paper's own rule and with its own numbers. Theorem 1.1 reads

    ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.IsRegularOfDegree 3 →
      2 ^ 525000 ≤ Fintype.card V → HasBisection G (0.1202 * Fintype.card V)

Nothing is assumed. Lean's kernel carries out the computations of Section 7 and Appendix A itself, independently of the paper's C programs.

## What to read

Paths are relative to `Bisection/`. The results are stated in `Statements.lean`, in the terms of `Definitions.lean`. Each has fewer than 120 lines. They rest on Mathlib's graphs and measures, and on the multigraphs of the shared library (`Shared/Algebra/Graphs/MultigraphDefs.lean`). The statement of Theorem 1.1 needs only the definitions of a multigraph, its degrees and its cuts, and its version for simple graphs needs only Mathlib's definitions.

`Main.lean` puts the proof together. The idea of the paper, trading many numbers for one, is in `Transfer/Threshold.lean`, `Transfer/Trade.lean` and `Transfer.lean`.

| Paper | Theorem | File |
|:-|:-|:-|
| Theorem 1.1 | `small_bisections`, `small_bisections_of_simple_graphs` | `Main` |
| Lemma 6.2, the transfer | `transfer` | `Transfer` |
| Lemma 6.3, rebalancing | `rebalancing` | `Transfer/Rebalancing` |
| Theorem 6.4, a bisection from any rule | `bisection_from_rule` | `Transfer` |
| Section 5, the tree is the worst case | `tree_is_worst_case` | `Transfer` |
| Section 2, the rules for 0.1623 and 0.1404 | `lyons_bound`, `majority_bound` | `Wave` |
| Corollary 6.5, with no computation | `bisections_by_hand` | `Wave` |
| Proposition 7.1 | `good_rule_exists`, from `isGoodRule_minSumRule` | `Main`, `Rule` |
| Lemma 7.3, the integral recursion | `edge_formula`, `vertex_formula` | `Rule/Densities` |
| Lemma 7.4, Poisson summation | the shared library's `abs_tsum_gaussianWeight_div_sub_one_le`; the case that is used is `sum_φ_le` | `Rule/Mixtures` |
| Lemma 7.5, from integrals to sums | `sum_le_gridP`, `sum_le_gridD`, `sum_le_edge` | `Rule/Sums` |
| Lemma 7.6 | `isBelow_leastMasses`, `IsBelow.next`, `IsBelow.sum_le_probability` | `Rule/Rounds`, `Rule/LastStep` |
| Proposition A.1 | `stars_and_pairs`, from `exists_selection_minSumRule` | `Main`, `Clusters` |

Propositions 7.1 and A.1 are stated as the existence of a rule, and A.1 asks for one rule with both sets of properties. The two theorems that they come from state the same for the paper's rule, `minSumRule (2 ^ 18) 241`.

Four more statements test the definitions. The tree is a cubic tree (`tree_is_cubic_tree`, in `Background/Acyclic`). A local rule has the same probabilities everywhere (`same_everywhere`, in `Background/LocalRules`). Some cubic graphs have only wide bisections, and no local rule gets a balanced cut for free (`wide_graphs_exist` and `no_free_rule`, in `Sanity`). The same file contains examples: the widths of three small multigraphs (`small_widths`), a rule that cuts nothing but is biased (`constant_rule`), rules that fail to be local because they lack symmetry or a large enough radius (`symmetry_is_needed`, `radius_is_needed`), and the fact that half of the edges leaving a star or pair are cut (`IsCluster.half_cut`).

## The computation

`Rule.lean` starts with a map of this part, and `Rule/Definition.lean` has the rule. `Certificate/` has a program for the sums over the grid and the proof that its results are lower bounds. The program writes each row of a table as one large number. `Clusters/Program.lean` extends the program to Appendix A, and `Run/` runs both.

The tables between the rounds are too large to ship, so Lean's interpreter computes them during the build. The interpreter is not trusted, since the command `store` only defines a constant as lists of numerals. For the weights and the patterns, the kernel computes the table again and compares. For the rounds it checks the inequality (7.7) between stored tables. These checks use `decide +kernel`, and so rest on the kernel's own arithmetic of large numbers.

On a busy server the build takes about 70 minutes of processor time, of which the kernel's checks take about 40. The program and the files in `Run/` import only Lean itself, and each needs at most about 3 GB of memory. Replaying all the proofs in one process takes about 10 GB, Mathlib included. Section 6, with the bound 0.1404N, needs none of this computation.

## Where Lean and the paper differ

- The paper computes 240 rounds for each color. Lean checks the first 52 one by one. Since a round is a quadratic map, three inequalities then cover all the rounds along a straight segment between two tables (`Rule/Segments.lean`), and nine segments lead to the end. The four numbers of (7.11) come out less than 10⁻⁶ below the printed ones (`one_end` and `both_ends`, in `Run`), and the two for both ends are below their rounded values in Section 4 as well. This is enough for Proposition 7.1 as printed.
- There is no parameter η. For blue, the computation is the same as for red, with the labels and messages as blue sees them.
- The sums run over [−5.5, 5.5], and over a shorter range where that costs little. In the paper they run over [−6, 6]. The sum for (7.4) has the factor κ², not κ. Lemma 7.3 is stated for events in place of functions h, and Lemma 7.6 for one edge. In the sums J of Section 7.4, the messages into a pinned vertex are taken to be −5, since the vertex ignores them.
- In Appendix A the patterns are the paper's, but the messages that contribute little are left out, and an arc counts as stable only if it is so by round 201, where the paper waits until round 230. So the four lower bounds (about 0.000751 and 0.001 for blue and red stars, 0.002 and 0.003 for blue and red pairs) are smaller than the printed ones, though enough for the proposition. The events of (A.2) are indexed by the color of the edge above a branch in place of the message that comes along it, and (A.1) is used for P in place of D. Slightly more blue pairs count as free, and the further variables of the selection are Gaussian.
- The series (7.1) converges almost surely; the paper states convergence in L². Its truncation is shown to cost at most 10⁻¹², compared with 2⁻¹⁶⁰ in the paper.

Not formalized are the bounds that the paper only cites (among them the lower bound 0.1032N and the companion note's bound for smaller graphs), the last two subsections of Section 3 (the trade for a weighted sum, and large cuts), the descriptive percentages of Section 4, the constant c_random and the comparison with large cuts in Section 5, and Remark 7.2. No proof uses them.

To check these proofs, run `python3 check.py cubic-bisection-tree-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
