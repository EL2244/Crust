import LatticeGap.Gaussian.Forms
import Shared.Complexity.PolyTime
/-! # Gram matrices as the input of an algorithm -/
noncomputable section
namespace LatticeGap
open Complexity Matrix

/-- A rational Gram matrix of a lattice of rank `n`, written in binary. -/
structure Gram (n : ℕ) where
  entry : Fin n → Fin n → Binary ℚ
  isPosDef : (Matrix.of fun i j => ((entry i j).val : ℝ)).PosDef

variable {n : ℕ}

instance : Coded (Gram n) := .comap Gram.entry fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- The matrix over the rationals. -/
def Gram.rat (G : Gram n) : Matrix (Fin n) (Fin n) ℚ := .of fun i j => (G.entry i j).val

/-- The matrix over the reals. -/
def Gram.real (G : Gram n) : Matrix (Fin n) (Fin n) ℝ := G.rat.map (↑)

theorem Gram.posDef (G : Gram n) : G.real.PosDef := G.isPosDef

variable {α : Type} {e : α → Tree} {r : α → ℕ}

@[ptime] theorem btime_of_apply {ι κ : α → Type} {f : ∀ a, ι a → κ a → ℚ} {i : ∀ a, ι a} {j : ∀ a, κ a}
    (h : BTime e fun a => f a (i a) (j a)) : BTime e fun a => Matrix.of (f a) (i a) (j a) := h

/-- A rational matrix is inverted in polynomial time, by Cramer's rule. -/
theorem btime_inv {A : ∀ a, Matrix (Fin (r a)) (Fin (r a)) ℚ} {i j : ∀ a, Fin (r a)} (hr : PTime e r)
    (hA : BTime (ext (ext e fun a => Fin (r a)) fun p => Fin (r p.1)) fun p => A p.1.1 p.1.2 p.2) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => (A a)⁻¹ (i a) (j a) := by
  refine BTime.congr (f := fun a => (A a).det⁻¹ *
    (Matrix.of fun k l => if k = j a then (if l = i a then 1 else 0) else A a k l).det) (by polytime) fun a => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  congr 2
  ext k l
  simp [Matrix.updateRow_apply, Pi.single_apply]

end LatticeGap
