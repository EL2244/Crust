import DecodingToLWE.Tools.Conditioning
import DecodingToLWE.Tools.RandomSums
import DecodingToLWE.Tools.SparseNoise
import DecodingToLWE.Tools.UniformMatrix.LinearEquations

/-! # Tools (Section 7)

The lemmas that several later sections use.

| Paper | What it says | Lean |
|-|-|-|
| Lemma 7.1 (a) | fewer rows, more lists and longer lists are harder | `ProgramHard.subsetSum_mono` |
| Lemma 7.1 (b), (c) | so is a uniform solution, and a heavier one | `ProgramHard.more_summands` |
| Lemma 7.2 | a solution with at most one entry in each list can be made regular | `make_regular_noisy` |
| Lemma 7.3 | a distinguisher finds the solution | `ProgramHard.pseudorandom` |
| Lemma 7.4 | pseudorandomness survives conditioning, if solutions can be checked | `ProgramHard.of_dense_of_check` |
| Lemma 7.5 | pseudorandom digits make a pseudorandom residue, despite the carries | `carries` |
| Corollary 7.7 | so LPN lifts to every power of two | `sparseNoise_hard` |
| Lemma 7.8 | noisy codewords can stand for the columns of a uniform matrix | `uniform_columns` |
| Corollary 7.9 | so the matrix of a hard instance can be made uniform | `ProgramHard.uniform_matrix` |

The folder also holds the Goldreich–Levin theorem (`GoldreichLevin.learn_succeeds`), and a step that the paper makes twice, in
Lemma 8.1 and in Proposition 11.1: sums of a few random equations look like new equations (`manySums_sparse` and
`manySums_uniform`). -/
