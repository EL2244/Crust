import LatticeGap.Gaussian.Forms
import Shared.LinearAlgebra.BlockDeterminant
/-!
# One step of Gram-Schmidt

Facts about a lattice of rank `n + 1` are proved by projecting it orthogonally to its first basis vector.
-/
noncomputable section
namespace LatticeGap.Projection
open Matrix Real

variable {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- The components of the other basis vectors along the first. -/
def along : Fin n → ℝ := fun j => S 0 j.succ / S 0 0

/-- The Gram matrix of the projected lattice. -/
def rest : Matrix (Fin n) (Fin n) ℝ := .of fun i j => S i.succ j.succ - S 0 0 * along S i * along S j

variable {S}

private theorem first_row (hS : S.PosDef) (j : Fin n) : S 0 j.succ = S 0 0 * along S j :=
  (mul_div_cancel₀ _ hS.diag_pos.ne').symm

private theorem first_column (hS : S.PosDef) (j : Fin n) : S j.succ 0 = S 0 0 * along S j :=
  (congrFun (congrFun hS.1 0) j.succ).trans (first_row hS j)

private theorem mulVec_cons (hS : S.PosDef) (a : ℝ) (x : Fin n → ℝ) : S *ᵥ vecCons a x =
    vecCons (S 0 0 * (a + along S ⬝ᵥ x)) (rest S *ᵥ x + (S 0 0 * (a + along S ⬝ᵥ x)) • along S) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, first_row hS, mul_add, Finset.mul_sum, mul_assoc]
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, first_column hS, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, rest, of_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring

theorem quad_cons (hS : S.PosDef) (a : ℝ) (x : Fin n → ℝ) :
    quad S (vecCons a x) = S 0 0 * (a + along S ⬝ᵥ x) ^ 2 + quad (rest S) x := by
  rw [quad, quad, mulVec_cons hS, cons_dotProduct_cons, dotProduct_add, dotProduct_smul, dotProduct_comm x (along S),
    smul_eq_mul]
  ring

theorem posDef_rest (hS : S.PosDef) : (rest S).PosDef := by
  refine posDef_of_quad_pos (fun i j => ?_) fun x hx => ?_
  · have symm : S j.succ i.succ = S i.succ j.succ := congrFun (congrFun hS.1 i.succ) j.succ
    simp only [rest, of_apply, symm, mul_right_comm]
  · have pos := quad_pos hS (v := vecCons (-(along S ⬝ᵥ x)) x) fun h =>
      hx (funext fun i => by simpa using congrFun h i.succ)
    simpa [quad_cons hS] using pos

/-- The dual of the projected lattice is the part of the dual that is orthogonal to the first basis vector. -/
theorem quad_inv_cons (hS : S.PosDef) (b : ℝ) (y : Fin n → ℝ) :
    quad S⁻¹ (vecCons b y) = (S 0 0)⁻¹ * b ^ 2 + quad (rest S)⁻¹ (y - b • along S) := by
  obtain ⟨x, hx⟩ : ∃ x, x = (rest S)⁻¹ *ᵥ (y - b • along S) := ⟨_, rfl⟩
  have solves : S *ᵥ vecCons (b / S 0 0 - along S ⬝ᵥ x) x = vecCons b y := by
    rw [mulVec_cons hS, sub_add_cancel, mul_div_cancel₀ _ hS.diag_pos.ne', hx, mulVec_mulVec,
      mul_nonsing_inv _ (posDef_rest hS).isUnit_det, one_mulVec, sub_add_cancel]
  have solution := congrArg (S⁻¹ *ᵥ ·) solves
  simp only [mulVec_mulVec, nonsing_inv_mul _ hS.isUnit_det, one_mulVec] at solution
  rw [quad, quad, ← solution, ← hx, cons_dotProduct_cons, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem det_eq (hS : S.PosDef) : S.det = S 0 0 * (rest S).det := by
  let u : Fin (n + 1) → ℝ := vecCons 0 (-along S)
  have shear : (1 + vecMulVec u (Pi.single 0 1)).det = 1 := (det_one_add_vecMulVec _ _).trans (by simp [u])
  have cleared : (1 + vecMulVec u (Pi.single 0 1)) * S = .of fun i j => S i j + u i * S 0 j := by
    rw [Matrix.add_mul, Matrix.one_mul]
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply]
  rw [← one_mul S.det, ← shear, ← det_mul, cleared, det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by simp [u, first_column hS, mul_comm], add_zero]
  refine congrArg₂ (fun a (M : Matrix (Fin n) (Fin n) ℝ) => a * M.det) (by simp [u]) (Matrix.ext fun i j => ?_)
  simp [u, rest, first_row hS]
  ring

theorem rest_diag_le (hS : S.PosDef) (i : Fin n) : rest S i i ≤ S i.succ i.succ :=
  sub_le_self _ ((mul_nonneg (hS.diag_pos (i := 0)).le (mul_self_nonneg (along S i))).trans_eq (mul_assoc ..).symm)

end LatticeGap.Projection
