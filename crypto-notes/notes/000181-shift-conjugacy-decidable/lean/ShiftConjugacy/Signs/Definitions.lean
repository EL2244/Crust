import ShiftConjugacy.Equivalences
/-!
# Filtered shift equivalences

The two notions that Lemma 14.1 compares, for matrices: respecting the order of the components, which is a condition on
where the zeros are, and preserving the positive cone.
-/
namespace ShiftConjugacy
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- No edge of RS is lost by cancellation, and the edges of RS form a transitive relation. -/
def NoNewPaths (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : Prop :=
  (∀ i j k, R i j ≠ 0 → S j k ≠ 0 → (R * S) i k ≠ 0) ∧ ∀ i j k, (R * S) i j ≠ 0 → (R * S) j k ≠ 0 → (R * S) i k ≠ 0

/-- The non-zero entries of R and S respect the order of the components of RS and of SR. This is the matrix form of the
paper's "ι-filtered for some ι". -/
def Filtered (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : Prop := NoNewPaths R S ∧ NoNewPaths S R

/-- v ↦ vR takes the positive cone of D_A into the positive cone. -/
def EventuallyNonneg (A : Matrix ι ι ℤ) (R : Matrix ι κ ℤ) : Prop := ∃ n : ℕ, Nonneg (A ^ n * R)

end ShiftConjugacy
