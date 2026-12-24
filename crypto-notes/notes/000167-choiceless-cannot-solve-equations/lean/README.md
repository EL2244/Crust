# Choiceless polynomial time cannot solve linear equations, in Lean

This folder proves the three theorems of the paper's introduction, from the syntax and semantics of choiceless programs and of Turing machines. It uses Lean 4.34.1 and Mathlib. Nothing is assumed.

```lean
def NotDefinable : Prop := ∀ (p : ℕ) [Fact (1 < p)], ¬Definable (solvableSystems p)

def DoesNotCapture : Prop :=
  ¬∀ (τ : Vocabulary) [τ.IsRelational] [Finite τ.Symbols], CapturesOn (Set.univ : Set (FinStructure τ))
```

## What to read

[Definitions](Choiceless/Definitions.lean) (about 340 lines) has the model of Blass, Gurevich and Shelah with counting, over any finite relational vocabulary, and [Statements](Choiceless/Statements.lean) (about 130) has the results. [Construction](Choiceless/Construction.lean) (about 115) has the explicit systems, and can be skipped by a reader who only wants to know that they exist.

Mathlib supplies vocabularies, structures and their isomorphisms, and also the hereditarily finite sets with atoms, *p*-groups and the nilpotency class. Turing machines, the encoding of their inputs and polynomial time come from the files `TuringMachine`, `Encoding` and `PolyTime` in `Shared.Complexity.Definitions`.

| Paper | Statement |
|:-|:-|
| Theorem 1.1 | `NotDefinable`, `SolvabilityInPolyTime`, `DoesNotCapture` |
| Theorem 1.1 when a run that exceeds its bound rejects (Remark 4.3) | `NotDefinableByCutoff` |
| Theorem 1.2, for the systems of Definition 5.2 | `ExponentialBound` |
| Theorem 1.2(b) for a program that is given an order on the cells (Sections 2 and 5.4) | `ExponentialBoundWithOrder` |
| The bound 2^Ω(*N*^(1/3)) of the abstract | `CubeRootBound` |
| Theorem 1.3 (a) and (b) | `ColoredGraphs`, `ClassTwoColors` |
| Theorem 1.3 when a run that exceeds its bound rejects | `ColorsByCutoff` |

A lower bound is only as good as its model, so seven more statements test the definitions. Programs give the same answer on isomorphic inputs. They can count, they decide **every** polynomial-time property of linearly ordered structures, and with enough objects one of them accepts exactly the solvable systems. They also do what takes deeply nested sets: over any ordered graph, a program finds the twist in the systems without labels in polynomial time, as Dawar, Richerby and Rossman showed. So `ExponentialBoundWithOrder` is false without the labels (`labels_are_needed`). The objects are exactly the hereditarily finite sets, and each reachable state has finitely many active ones. [Tests/Arrays](Choiceless/Tests/Arrays.lean) also runs two small rules: one fills an array, and the other tries to pick an atom and clashes. [Tests/Reducts](Choiceless/Tests/Reducts.lean) lets a program ignore the order on the cells, so the test of solvability works there too (`solvable_with_order`).

## The proof

Start at the head of [LowerBound.lean](Choiceless/LowerBound.lean), which puts the argument together. A folder has the details of the file with the same name.

| File | Paper | Main steps |
|:-|:-|:-|
| `Model/` | Section 4 | induction on objects, and the action of a permutation on them |
| `GridFamilies`, `Systems` | Section 5 | `commutator_U_V`, `solvable_iff` (5.3), `systems` (5.5), `locatedSystems` |
| `Grid` | Lemmas 5.1 and 6.3 | `exists_boundary_iff` (5.1), `exists_path` and `cycle_is_boundary` (6.3) |
| `SmallOrbits` | Section 6 | `few_faces_move` (6.2), `large_orbit`, `cycle_fixes` (6.5) |
| `Game`, `Transfer` | Section 7 | `imageOf` (7.6), `route_does_not_matter`, `mem_iff_imageOf_mem` and `SameImage.eq` (7.8), `imageOf_bijOn` (7.9), `isDomain_images` and `secondPlayerWins` (7.3) |
| `Runs` | Section 8 | `few_used`, `used_invariant` (8.2), `runs_agree` (8.5) |
| `LowerBound` | Theorem 5.6, Corollary 9.1 | `lower_bound`, `accepts_all` |
| `Theorems`, `Gauss`, `Colors` | Section 9 | the theorems |
| `Tests` | | the tests of the definitions |

These steps use definitions from outside the three files above. That a set with *n* obstacles has an orbit of size at least 2^(*n*/2) is `large_orbit`.

## Where Lean and the paper differ

- The lower bounds of Theorems 1.1 and 1.2 are proved modulo every *p* ≥ 2, prime or not.
- The universe of a grid family is any set with the properties of the sets *A*<sub>σ</sub> that the proof uses.
- Lemma 6.3 is proved by an explicit contraction, in place of Mayer–Vietoris. Lemma 5.1 is then needed, and proved, only for the whole grid.
- The Lean proof of Section 8 applies the winning strategy directly to terms and rules, so it has no formulas and no Lemmas 8.3 and 8.4.
- The encodings for Theorem 1.3 are slightly simpler; `Colors.lean` says how.

Not formalized are the decision diagrams of Section 2 with their measurements, and the results of others that the paper only cites, such as the equivalence of the other presentations of CPT in Remark 4.3.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py choiceless-cannot-solve-equations` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
