# Finding a Nash equilibrium is hard if LPN is, in Lean

Lean proves the paper's theorem from end to end. If LPN is hard for circuits of polynomial size at any one noise rate *n*<sup>−δ</sup> with 0 < δ < 1, then a polynomial-time machine draws two-player games in which such circuits almost never find an approximate equilibrium:

    def MainTheorem : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → LpnIsHard Polynomially δ → HardGamesExist Polynomially

The project also covers the paper's other three assumptions, the hardness of PPAD ∩ PLS, and the subexponential forms. Running times are those of Turing machines. No result is assumed from the literature. What the paper takes from its companions is imported from the Lean proofs of [Three XORs](../../000018-pke-from-three-xors/README.md) and [path hiding](../../000033-pke-from-small-obfuscator/README.md). The reduction of Chen, Deng and Teng from lines to games, which the paper cites, is proved here for one inverse-polynomial error. The project uses Lean 4.34.1 and Mathlib.

## What to read

To know what is proved, read [Statements.lean](NashFromLpn/Statements.lean) and [Definitions.lean](NashFromLpn/Definitions.lean), including the `Coded` instances, which say how games and lines are written as bits. They have about 260 lines together, and use the shared library's circuits, polynomial time and LPN. Theorem 5.6, Proposition 10.6 and Theorem 10.7 also use path hiding's definitions of compressing obfuscators and functional encryption. Six further statements test the definitions. For example, every game has approximate equilibria that fit into a solver's output, with the error 1/2 solvers do find them, and hard games separate P from NP. The [Sanity](NashFromLpn/Sanity) folder also tries the definitions on matching pennies and on a line of two vertices, and refutes the assumptions where they should fail: LPN with δ ≥ 1, Goldreich's function with the parity as its predicate, and sparse LPN with single bits and no noise.

| Paper | Statement | Theorem |
|:-|:-|:-|
| Theorem 1.1 | `MainTheorem` | `main_theorem` |
| Theorems 10.2 and 10.3 | `FromEachAssumption` | `from_each_assumption` |
| Theorem 10.7 | `FromFunctionalEncryption` | `from_functional_encryption` |
| Proposition 10.6 | `AssumptionsGivePrimitives` | `assumptions_give_primitives` |
| Theorem 5.6 | `GeneralTheorem` | `general_theorem` |
| End-of-Metered-Line lies in PPAD ∩ PLS | `MeteredLineInPPADAndPLS` | `metered_line_in_ppad_and_pls` |
| From lines to games | `EquilibriaRevealEnds` | `equilibria_reveal_ends` |

## The proof

[Main.lean](NashFromLpn/Main.lean) puts the steps together. The paper's own idea is in [Boxes/Lock.lean](NashFromLpn/Boxes/Lock.lean) and [Boxes/Welding.lean](NashFromLpn/Boxes/Welding.lean).

| Paper | File | Theorems |
|:-|:-|:-|
| Lemmas 6.2 and 6.4 | `Boxes/PuncturedKeys`, `Boxes` | `punctured_key`, `exists_boxEncoding` |
| The spare box, Lemma 7.2 | `Boxes/Spare`, `Boxes/ChangingALeaf` | `publish_correct`, `simulate_truth`, `simulate_lie`, `change_random_path` |
| The lock, Lemma 8.1 | `Boxes/Lock`, `Boxes/Weldable`, `Boxes/Welding` | `opens_for_combination`, `coPath_from_punctured_keys`, `small_siblings`, `box_on_one_path`, `below_welded` |
| The walk, Lemma 8.2 | `Line/Pebbling`, `Line/AnyStep` | `config_steps`, `child_mem_config`, `same_parent`, `ptime_config`, `ptime_move` |
| Proposition 8.4 | `Line`, `Boxes/RootStaysShut` | `isLineThrough`, `exists_line`, `published_ideal` |
| No shortcut, Proposition 9.1 | `Boxes/Welding`, `Boxes/Hybrid`, `Boxes/RootStaysShut`, `HardLines` | `weld_leaf`, `weld_box`, `published_alike_welded`, `root_stays_shut`, `lines_from_boxes` |
| Section 9.2 | `GeneralTheorem` | `hardLinesExist_of_primitives` |
| Lemma 10.4 and Theorem 10.5 | `Assumptions/FromThreeXors`, `Assumptions` | `LowNoiseLpn.schemes`, `SomePredicateHides.schemes`, `SomeProblemIsHard.schemes` |
| Section 10.2 | `Assumptions/Compression`, `HardGames` | `Obfuscators.compressing`, `HardLinesExist.hardGames` |
| Chen, Deng and Teng | `Games/Tube`, `Games/Sampling`, `Games/Payoffs` | `cluster_shows_end`, `samples_stable`, `stable_of_equilibrium` |

## Where Lean and the paper differ

- Hard lines are almost always single lines, which is more than the unique solution of Definition 5.3(a). Subexponential hardness is also carried over to games.
- The losses in Lemmas 6.2 and 7.2(b, c) and in Proposition 9.1 are unspecified polynomials, where the paper has explicit bounds. A solver of size *S* becomes a circuit of size poly(*S*) that opens the root. Lemma 6.4 is proved only for the program of the boxes.
- One program serves all levels of the tree. A leaf is a box with the combination 0, and the proof welds it shut instead of emptying it.
- A solver writes its fractions in lowest terms, and a one-way function has inputs of exactly *n* bits. A compressing obfuscator may exceed its bound on gates with the same small probability with which it may err.
- Lemma 10.4 and Theorem 10.5 are used only in composition. For Goldreich's function and sparse LPN they meet in a variant of the paper's hypothesis, with other constants.
- The reduction to games lays the line directly into a grid of many dimensions, where Chen, Deng and Teng fold up a flat one. Only the hardness half of their completeness theorem is proved, and only for one inverse-polynomial error that the reduction chooses, whereas they reach *n*<sup>−*c*</sup> in games with *n* strategies, for every *c* > 0. For Nash's theorem, only the existence of approximate equilibria is proved.
- The remarks on NP-hardness (Section 1), on the degree of the polynomial (Sections 1 and 10.1), on the second route and on games with a unique equilibrium (Section 4), and on CLS, Sink-of-Verifiable-Line and UEOPL (Section 5) are not formalized. The remark on strong exponentially efficient obfuscation is `SXiOIsCompressing` in path hiding's project, for polynomial security.

To check these proofs, run `python3 check.py nash-hardness-from-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
