import MatrixMortality.Definitions

/-!
# The results of the paper

All of them are proved without hypotheses. In particular, Minsky's theorem on counter machines is not assumed.
-/

namespace MatrixMortality

open Complexity (ComputablePredOn)

/-- **The title.** No algorithm decides, given a list of `2 × 2` integer matrices, whether they form a mortal set. -/
def MortalityUndecidable : Prop :=
  ¬ComputablePred fun L : List (Mat 2 ℤ) => Mortal {A | A ∈ L}

/-- **Theorem 1.1.** There is a finite set `S` of `2 × 2` integer matrices of positive determinant such that no
algorithm decides, given a `2 × 2` integer matrix `R` of rank one, whether `S ∪ {R}` is mortal. -/
def FixedSetMortality : Prop :=
  ∃ S : Set (Mat 2 ℤ), S.Finite ∧ (∀ A ∈ S, 0 < A.det) ∧
    ¬ComputablePredOn {R : Mat 2 ℤ | R.rank = 1} fun R => Mortal (S ∪ {R})

/-- **Theorem 1.2.** For one finitely generated subsemigroup of GL₂(ℚ), three problems are undecidable: (a) whether it
contains a given member of GL₂(ℚ); (b) whether it takes a given vector to another; (c) whether it takes a given point of
the projective line to another. -/
def RationalSemigroup : Prop :=
  ∃ S : Set (GL (Fin 2) ℚ), S.Finite ∧
    ¬ComputablePredOn {T : Mat 2 ℚ | T.det ≠ 0} (fun T => ∃ W ∈ Subsemigroup.closure S, W.val = T) ∧
    ¬ComputablePred (fun ((v, v') : (Fin 2 → ℚ) × (Fin 2 → ℚ)) => ∃ W ∈ Subsemigroup.closure S, W • v = v') ∧
    ¬ComputablePred (fun ((x, y) : OnePoint ℚ × OnePoint ℚ) => ∃ W ∈ Subsemigroup.closure S, W • x = y)

/-- **Theorem 1.3.** The group ℤ² ⋊ SL₂(ℤ), and hence SL₃(ℤ), has a finitely generated subsemigroup with undecidable
membership problem. -/
def SpecialLinearSemigroup : Prop :=
  ∃ S : Set (Mat 3 ℤ), S.Finite ∧ S ⊆ ASL₂ ∧
    ¬ComputablePredOn ASL₂ (· ∈ Subsemigroup.closure S) ∧
    ¬ComputablePredOn {T : Mat 3 ℤ | T.det = 1} (· ∈ Subsemigroup.closure S)

/-- **Section 2.1.** Three matrices can ask whether the Collatz iteration takes `n` to 1. -/
def CollatzMortality : Prop :=
  ∀ n : ℕ, Mortal {!![1, 0; 0, 2], !![3, 1; 0, 2], !![(n : ℤ), -n; 1, -1]} ↔ ∃ t, collatz^[t] n = 1

/-- **Section 3.** Problem (c) of Theorem 1.2 stays undecidable for nonsingular integer matrices. -/
def IntegerProjectiveReachability : Prop :=
  ∃ S : Set (GL (Fin 2) ℚ), S.Finite ∧ (∀ A ∈ S, ∀ i j, ∃ k : ℤ, A i j = k) ∧
    ¬ComputablePred (fun ((x, y) : OnePoint ℚ × OnePoint ℚ) => ∃ W ∈ Subsemigroup.closure S, W • x = y)

/-- **Corollary 5.5.** No algorithm decides, given a finite directed graph whose edges are labelled by affine maps of ℚ,
and two vertices, whether the maps along some nonempty path from the first vertex to the second send 0 to 0. -/
def RegisterReachability : Prop :=
  ¬ComputablePred fun ((G, p, q) : AffineGraph × ℕ × ℕ) => Relation.TransGen G.Step (p, 0) (q, 0)

end MatrixMortality
