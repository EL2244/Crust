# The Lean proofs

This folder proves every theorem and corollary of the paper: the three bounds for Merkle–Damgård hashing with the cases of the STB conjecture that they give, the two bounds for the sponge, and the bound for inverting one of many images. It uses Lean 4.34.1 and Mathlib, and nothing is assumed beyond Lean's three standard axioms. Here is the conjecture for *B* ≥ √*T*, where `stb N S T B` is (*STB* + *T*²)/*N*:

```lean
def ConjectureAboveSquareRoot : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B →
  T ≤ B ^ 2 ∨ S * T ^ 2 ≤ B * N ∨ S ^ 4 ≤ N ∨ S ^ 2 * T ≤ N →
    (mdGame N M B).advantage S T ≤ c * lg N ^ 5 * stb N S T B
```

## What to read

To trust the results, read [`Definitions.lean`](ShortCollisions/Definitions.lean) and [`Statements.lean`](ShortCollisions/Statements.lean), about 240 lines in all. The advice is any function from the whole table to *S* bits, and the online algorithm is any decision tree of depth *T*. Besides Mathlib, these files rest on two short ones of the shared library: `Probability/Definitions` (finite distributions) and `Cryptography/Definitions/Queries` (decision trees).

[`Attack`](ShortCollisions/Attack) tests the definitions. For each of the four games it proves that the known attack, which the paper only quotes or sketches, succeeds as often as the paper says, up to a logarithm. For inversion it covers *M* = *N* and √*T* ≤ *D* ≤ *T*, where the paper calls the attacks optimal. No upper bound depends on this folder.

[`Sanity.lean`](ShortCollisions/Sanity.lean) changes one ingredient at a time. Without the salt the advice alone wins. At *S* = *T* = *N*<sup>0.38</sup> the advantage tends to zero for *B* = *N*<sup>0.2</sup> and stays above a constant for *B* = *T*. Without advice, one query in each direction finds a one-block sponge collision with probability about 1/*N*, compared with at most about *T*²/*R* for *T* forward queries. A stored table inverts one of *D* images without making a query, and a selector that can redo all of the earlier computation wins with probability about *DST*/*N*. The file also has parameters at which the cube-root, short-message, two-block and inversion bounds tend to zero while the earlier bounds that the paper quotes are trivial.

To see why the main bound is true, begin at `main_bound` in [`MerkleDamgard/Theorem.lean`](ShortCollisions/MerkleDamgard/Theorem.lean). Its steps are those of the paper's Section 2, and `advantage_le_of_good_roots` in `MerkleDamgard/FromTrees` joins the last four.

1. `typically_trees`: few roots of the offline graph lead to an accident.
2. `advantage_le_online`: the advice can be traded for the *S* runs that make this graph.
3. `exists_critical`: apart from some unlikely events, a winning run has an offline answer on one of its two walks.
4. `planting`: such a run gives a selector, at the cost of a factor *B*.
5. `hardToSelect_function`: no selector does well. [`Selection/Lemma.lean`](ShortCollisions/Selection/Lemma.lean) outlines the proof.

## Where each result is proved

| Paper | Lean | File |
|-|-|-|
| Theorem 4.2, Corollary 4.5(a) | `main_bound`, `conjecture_above_square_root` | `MerkleDamgard/Theorem` |
| Theorem 4.3, Corollary 4.5(b) | `short_message_bound`, `conjecture_for_short_messages` | `ShortMessages/Theorem` |
| Theorem 4.4 | `cube_root_bound` | `CubeRoot/Theorem` |
| Corollary 4.5(c), (d) | `conjecture_above_cube_root`, `conjecture_almost_above_cube_root` | `CubeRoot/Cases` |
| Theorems 4.6 and 4.7, Corollary 4.8 | `sponge_two_blocks`, `sponge_bound`, `sponge_conjecture_cases` | `Sponge/Theorems` |
| Theorem 4.9 | `inversion_bound` | `Inversion/Theorem` |
| The selection lemma as in Section 2.3 | `selection_lemma` | `Selection/Game` |
| The attacks of Sections 1, 2.3, 4.2 and 4.3 | `attack_matches`, `simple_selectors_match`, `sponge_attack_matches`, `inversion_attacks_match` | `Attack` |

The paper's main lemmas have these counterparts, which are not word for word the same.

| Paper | Lean | File |
|-|-|-|
| Lemmas 6.2, 6.3, 6.5 | `guess_advice`, `exists_short_blocks`, `change_of_measure` | `Runs/Advice`, `MerkleDamgard/ShortBlocks`, `Runs/Tails` |
| Lemma 7.3 (selection) | `hardToSelect_function`, `hardToSelect_permutation` | `Selection/Lemma` |
| Lemmas 7.4 (covering), 7.5 (compression) | `ex_mean_bobsGuess_le` with `le_ex_log_bobsGuess`, `compression` | `Selection/Conversation`, `Selection/Compression` |
| Lemmas 9.3, 10.5, 10.6 | `exists_critical` | `MerkleDamgard/CriticalEdges`, `Sponge/Critical` |
| Lemma 10.3, the selectors of Sections 9 and 10 | `pr_view_le`, `planting` | `Planting/Simulation`, `Planting/Lemma` |
| Lemmas 12.2, 12.4 | `few_ancestors`, `pr_no_hitting_set` | `ShortMessages/Ancestors`, `ShortMessages/HittingSets` |
| Propositions 13.2, 13.3 | `advantage_le_of_narrow`, `few_deletions` | `CubeRoot/Theorem`, `Deletion/Proposition` |
| Lemmas 13.4, 13.16, 13.18 | `betting`, `few_exceptional`, `clean_light` | `Runs/Exploration`, `Deletion/Excursions`, `Deletion/Branching` |

## Where Lean and the paper differ

- **Constants.** The theorems have the paper's exponents and powers of the logarithm, and an unspecified constant, as in the paper. The constants that the proofs yield are larger: 2¹⁰¹ in Theorem 4.2, and 2⁵⁹ for 2³² in Lemma 7.3, which here needs 2¹⁰*ST* ≤ *N* and, for the sponge, *R* ≥ 2¹⁰*LT*. So Lean confirms neither the factor 2⁹¹ at the sizes of SHA-256 nor the numbers printed in the lemmas.
- **Asymptotics.** The *o*(1) of Corollary 4.5(b) is spelled out with ε and δ. Logarithms are not rounded up.
- **Selection.** `Statements.lean` has the game of Section 2.3, for functions. The theorems use the general form, `HardToSelect`, whose selectors are deterministic and whose sample queries are only said to exist. In its proof Bob bets on the erased answers, where the paper has him encode them, and the holes are a public random set.
- **Shared arguments.** One selector serves Merkle–Damgård hashing and the sponge, and one argument gives both bounds for the sponge. The offline salts are fixed by averaging.
- **Sections 12 and 13** prove tail bounds on the offline graph. In Section 13, trees of merges replace the paper's sequences of merges. Each file's opening comment explains its route.

To check these proofs, run `python3 check.py short-collisions-stb-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
