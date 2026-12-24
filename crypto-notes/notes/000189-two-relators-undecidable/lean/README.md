# Two relators are enough for undecidability, in Lean

Theorems 1.1 and 1.2, Corollary 1.3, the universal group and the minimum of two relators are proved, with no hypotheses, in Lean 4.34.1 and Mathlib. Algorithms, finitely presented groups, simplicial complexes and contractible spaces are Mathlib's. The classical theorems that the paper cites for these results are proved too: those of Novikov and Boone (in the shared library), of Magnus and of Higman, and the case of the theorems of Hurewicz and Whitehead that is needed.

```lean
def EmbeddingTheorem : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], ∃ r s : Word 2, Embeds G (Presented [r, s])

def TrivialityIsUndecidable : Prop :=
  ∀ k ≥ 2, ¬ComputablePred fun R : Fin k → Word k => Subsingleton (Presented (List.ofFn R))
```

## What to read

To trust the results, read the seven [statements](TwoRelators/Statements.lean) and the definitions of [presentations](TwoRelators/Definitions/Presentations.lean) and [complexes](TwoRelators/Definitions/Complexes.lean), about 120 lines in all. Beyond Mathlib they use one definition from the shared library, the two-line `wordProblem`. "Acyclic" refers to reduced integral simplicial homology, which Mathlib lacks for these complexes and which is defined here. [Examples](TwoRelators/Topology/Examples.lean) checks the topological definitions on solid and hollow simplices. [Sanity](TwoRelators/Sanity.lean) checks that acyclicity detects torsion, tries presentations and moves on examples, and shows that an algorithm can read Mathlib's codes for relators and faces.

To see the idea, read [LongWord](TwoRelators/LongWord.lean), where the layers of the long relator come off, and then [Balanced](TwoRelators/Balanced.lean). [Main](TwoRelators/Main.lean) puts the theorems together.

| Paper | Lean | Proved in |
|-|-|-|
| **Theorem 1.1** | `embedding_theorem`, `unsolvable_word_problem` | `Embedding`, `TwoRelatorGroup` |
| **The minimum is two** | `minimum_is_two` | `Magnus` |
| **One two-relator group contains all** | `universal_group` | `Higman` |
| **Theorem 1.2** | `balanced_presentations` | `Balanced`, `Algorithms` |
| **Corollary 1.3** | `triviality_is_undecidable`, `contractibility_is_undecidable` | `Triviality`, `Topology/` |
| The same for unions of triangles | `contractibility_undecidable_of_triangles` | `Main` |
| Lemma 3.1 | `BaumslagSolitar.layers_vanish`, `longWord_eq_middle` | `LongWord` |
| Lemma 4.1 | `Letters.Satisfy.relator_central`, `.testWord_eq_one` | `Encoding/Relations` |
| Lemma 4.2 | `exists_solution_wreath` | `Encoding/Solution` |
| Lemmas 4.3 and 4.5 | `exists_model`, `exists_model_baumslagSolitar` | `Encoding/TwoLetters` |
| The words, and Remark 4.4 | `encodedWord`, `middleWord`, `length_conjugators` | `Encoding/Words` |
| Proposition 5.1 | `TwoRelatorGroup.testWord_eq_one_iff`, `.central_extension` | `TwoRelatorGroup` |
| Section 7, on Andrews–Curtis moves | `no_computable_bound_of_conjecture`, `trivializability_undecidable_of_positive`, `AndrewsCurtisConjecture.positive` | `Moves` |

`Groups/` sets up the paper's notation, and draws what the paper needs from Mathlib's finite presentations, HNN extensions, amalgams and semidirect products. The algorithms are built as Turing machines, which the shared library proves equivalent to Mathlib's computable functions.

## Where Lean and the paper differ

The words are those of the paper, in its conventions, and the group theory follows the paper's proofs. In three places the argument departs from the paper.

- Section 5 starts from *U*₀ × ℤ in place of *U*₀ ∗ ℤ, and uses the commutator subgroup of a free group in place of the universal central extension.
- Section 6 uses an explicit image of the trefoil group in place of that group.
- That a simply connected acyclic 2-complex is contractible is proved directly, one triangle at a time, without higher homotopy groups (`FiniteComplex.contractible_iff_simplyConnected`).

The theorems of Section 7 are conditional, as in the paper. They assume either the Andrews–Curtis conjecture for two generators, in the form that its authors gave it, or a positive answer to Problem 7.1 for the words defined here. The paper's moves, which conjugate by one generator at a time, trivialize the same presentations as their operations (`exists_trivializedIn_iff`), and are the ones that are counted. Remark 7.2, on the 4-sphere, rests on Freedman's theorem and is not formalized.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py two-relators-undecidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
