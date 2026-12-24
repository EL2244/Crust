# Minimum Bisection has no approximation scheme unless P = NP, in Lean

This project proves that **unless P = NP, neither Minimum Bisection nor uniform Sparsest Cut has an approximation scheme**, the former even on 3-regular graphs. Theorems 1.1 and 1.2 are proved with the factors stated in the paper, 1 + 2⁻⁸⁹ and 1 + 2⁻⁹³, for simple unweighted graphs that a Turing machine writes down in polynomial time. **Nothing is assumed.** The only result that the paper imports, the PCP of Theorem 6.5, is proved in `pcp-by-determinants`, the project of the companion paper. The Cook–Levin theorem is proved in the shared library. The code is written in Lean 4.34.1 with Mathlib.

## What to read

To trust the result, read [Definitions](MinimumBisection/Definitions.lean) and [Statements](MinimumBisection/Statements.lean), about 140 lines. Simple graphs and their degrees are Mathlib's, and the sparsity of a cut is Mathlib's `edgeDensity` between its sides. From the shared library the two files take the size of a cut, Turing machines, the encoding of data on a tape, polynomial time, P, NP and circuits. As a test of the definitions, `schemesIfPEqualsNP` proves the converse: if P = NP, then all three problems do have schemes. [Sanity](MinimumBisection/Sanity.lean) has tests that need no hypothesis: for example, a cut edge is counted once, an algorithm finds a vertex of least degree, no factor below 1 can be met, and the pairs of a system made of blocks do not mix.

To follow the proof, start with [Main](MinimumBisection/Main.lean). Its two halves meet at Proposition 7.2, which is stated in [Equations](MinimumBisection/Equations.lean). The paper's two ideas are in [Graphs/Gadget](MinimumBisection/Graphs/Gadget.lean) and [Parity/Scattering](MinimumBisection/Parity/Scattering.lean).

| Paper | Lean (namespace `MinimumBisection`) | File |
|-|-|-|
| The title and abstract | **`noScheme`**, **`noCloseApproximation`** | Main, Approximation |
| Theorem 1.1 | **`bisectionIsHard`** | Main, Graphs/Bisection |
| 3-regular graphs | **`cubicBisectionIsHard`** | Main, Graphs/Cubic |
| Theorem 1.2 | **`sparsestCutIsHard`** | Main, Graphs/SparsestCut |
| No equation in three or more variables has an ideal gadget (Section 2) | `WeightedGraph.not_ideal` | Graphs/NoIdealGadget |
| Definition 6.1 | `Explicit` | Background/Explicit |
| Theorem 6.5 | `DeterminantPCP.algebraicPCP`, restated as `hasPCP` | PCP |
| Inequality (6.1), Lemma 6.6 | `HasBiasLE.variance_average_le`, `bias_lineStep` | Background/Characters, Parity/Cubes |
| Proposition 7.2 | `hardEquations`, `secondSystem_encodes` | Main, Parity |
| Lemma 7.3 | `onProducts_ev`, `le_onProducts` | Parity/Quadratic |
| Lemma 7.4 | `test_uniform`, `repeats_firstSystem`, `firstSystem_complete`, `firstSystem_sound` | Parity/First, Parity/FirstGap |
| Lemma 7.5 | `sum_cube_honest`, `cube_spreads` | Parity/Cubes |
| Scattering (Sections 3 and 7.4) | `violated_scatter`, `exists_violated_le_scatter`, `Spreads.pairsMix` | Parity/Scattering |
| Formula (2.1), Lemma 8.1 | `gadgetCost_eq`, `gadgetCost_ones` | Graphs/Gadget |
| The gadgets of the graph have this cost (Section 8.1) | `Anchored.le_cut`, `cut_place`, `WeightedGraph.Fits.cutSize_cliques` | Graphs/Network, Graphs/Cliques |
| Inequality (8.1) | `Encodes.totalCost_bounds` | Graphs/Cost |

The names in bold prove statements in Statements. The others are stated beside their proofs.

## Where Lean and the paper differ

- **3-regular graphs.** The paper cites a reduction of Berman and Karpinski. [Graphs/Cubic](MinimumBisection/Graphs/Cubic.lean) proves a self-contained one, which keeps the factor 1 + 2⁻⁸⁹.
- **Proposition 7.2** is proved for every positive error of mixing, with the same arity and gap, as Section 2.3 asks. The field is taken large enough for the error, and `Sanity.field_size` proves that the size 2¹⁸² is enough for the printed one.
- **The two graphs** are designed as one weighted graph with parameters, and a general lemma replaces weights by cliques. They differ from the printed graphs only in which vertices of a clique the outside edges end at.
- **Lemma 7.4(b)** has the bound 726/q⁴ in place of 1/q. Lemma 7.5(b) is stated as the bound on the bias alone.
- **That no gadget is ideal** is a remark in the paper, and no proof uses it. Lean proves it for equations in three or more variables, since a single edge is an ideal gadget for a ⊕ b = 0 (`Sanity.edge_is_ideal`). To read its statement, see `cost` in [Graphs/NoIdealGadget](MinimumBisection/Graphs/NoIdealGadget.lean) and `cut` in [Graphs/Cliques](MinimumBisection/Graphs/Cliques.lean).
- **Not formalized** are the warm-up with long tables in Section 3.1, which the theorem supersedes, the other informal remarks of Part I, and the results of others that the introduction surveys.

To check these proofs, run `python3 check.py minimum-bisection-no-ptas` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
