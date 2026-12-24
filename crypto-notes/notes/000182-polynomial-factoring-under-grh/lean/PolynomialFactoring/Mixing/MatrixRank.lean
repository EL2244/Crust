import Shared.LinearAlgebra.RankBlocks

/-! # The rank of a matrix under entrywise operations -/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

open scoped Matrix

variable {Ω ι β : Type} (X : Finset Ω) (F G : Ω → Ω → ℝ)

/-- The matrix that is `G` in the rows and columns `X`, and zero elsewhere. -/
def matrixOn : Matrix Ω Ω ℝ := .of fun x y => if x ∈ X then if y ∈ X then G x y else 0 else 0

theorem matrixOn_apply (x y : Ω) : matrixOn X G x y = if x ∈ X then if y ∈ X then G x y else 0 else 0 := rfl

variable [Fintype Ω] [Fintype ι]

theorem rank_matrixOn_dotProduct (φ ψ : Ω → ι → ℝ) : (matrixOn X fun x y => φ x ⬝ᵥ ψ y).rank ≤ Fintype.card ι :=
  Matrix.rank_le_card_of_eq_sum univ (fun k x => if x ∈ X then φ x k else 0) (fun k y => if y ∈ X then ψ y k else 0)
    fun x y => by rw [matrixOn_apply]; split_ifs <;> simp [dotProduct]

theorem rank_matrixOn_const (c : ℝ) : (matrixOn X fun _ _ => c).rank ≤ 1 := by
  simpa [dotProduct] using rank_matrixOn_dotProduct X (fun _ (_ : Unit) => c) fun _ _ => 1

theorem rank_matrixOn_add :
    (matrixOn X fun x y => F x y + G x y).rank ≤ (matrixOn X F).rank + (matrixOn X G).rank := by
  rw [show (matrixOn X fun x y => F x y + G x y) = matrixOn X F + matrixOn X G from
    Matrix.ext fun x y => by simp only [Matrix.add_apply, matrixOn_apply]; split_ifs <;> simp]
  exact Matrix.rank_add_le _ _

theorem rank_matrixOn_mul :
    (matrixOn X fun x y => F x y * G x y).rank ≤ (matrixOn X F).rank * (matrixOn X G).rank := by
  rw [show (matrixOn X fun x y => F x y * G x y) = matrixOn X F ⊙ matrixOn X G from
    Matrix.ext fun x y => by simp only [Matrix.hadamard_apply, matrixOn_apply]; split_ifs <;> simp]
  exact Matrix.rank_hadamard_le _ _

/-- A block diagonal matrix has rank at least the number of its blocks. -/
theorem card_image_le_rank_matrixOn [DecidableEq β] (φ : Ω → β) (blocks : ∀ x ∈ X, ∀ y ∈ X, G x y ≠ 0 ↔ φ x = φ y) :
    #(X.image φ) ≤ (matrixOn X G).rank := by
  choose rep inside value using fun t : X.image φ => mem_image.1 t.2
  have entry (s t : X.image φ) : matrixOn X G (rep s) (rep t) ≠ 0 ↔ s = t := by
    rw [matrixOn_apply, ite_eq_left (inside s), ite_eq_left (inside t), blocks _ (inside s) _ (inside t), value, value,
      Subtype.ext_iff]
  rw [← Fintype.card_coe]
  exact Matrix.card_le_rank_of_triangular rep rep (fun _ => (0 : ℕ)) (fun t => (entry t t).2 rfl)
    fun s t ne h => absurd ((entry s t).1 h) ne

end PolynomialFactoring
