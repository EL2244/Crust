import Lueck.Definitions.Construction
import Shared.Algebra.Polynomial.Lagrange

/-!
# Polynomial functions on a line
-/

noncomputable section

open Polynomial

namespace Lueck

variable {F : Type*} [Field F] {d e : ℕ} {f g : F → F} {s : Finset F}

theorem mem_degreeAtMost : f ∈ degreeAtMost F d ↔ ∃ P : F[X], P.natDegree ≤ d ∧ ∀ t, f t = P.eval t := by
  simp [degreeAtMost, mem_degreeLE, natDegree_le_iff_degree_le, funext_iff, eq_comm]

/-- The function `t ↦ ∑ₖ tᵏ cₖ`. -/
def ofCoeffs : (Fin (d + 1) → F) →ₗ[F] F → F where
  toFun c t := ∑ k, t ^ k.val * c k
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem ofCoeffs_apply (c : Fin (d + 1) → F) (t : F) : ofCoeffs c t = ∑ k, t ^ k.val * c k := rfl

theorem ofCoeffs_eq_eval (c : Fin (d + 1) → F) (t : F) :
    ofCoeffs c t = ((degreeLTEquiv F (d + 1)).symm c : F[X]).eval t := by
  simp only [eval_degreeLTEquiv_symm, ofCoeffs_apply, mul_comm]

theorem ofCoeffs_mem (c : Fin (d + 1) → F) : ofCoeffs c ∈ degreeAtMost F d :=
  mem_degreeAtMost.2 ⟨_, mem_degreeLT_succ.1 (Subtype.prop _), ofCoeffs_eq_eval c⟩

/-- More than `d` values determine the coefficients. -/
theorem eq_zero_of_ofCoeffs {c : Fin (d + 1) → F} (hs : d < s.card) (h : ∀ t ∈ s, ofCoeffs c t = 0) : c = 0 := by
  refine (degreeLTEquiv F (d + 1)).symm.map_eq_zero_iff.1 (Subtype.ext ?_)
  exact eq_zero_of_degree_lt_of_eval_finset_eq_zero s (mem_degreeLT.1 (degreeLT_mono hs (Subtype.prop _)))
    fun t ht => (ofCoeffs_eq_eval c t).symm.trans (h t ht)

namespace degreeAtMost

theorem exists_coeffs (hf : f ∈ degreeAtMost F d) : ∃ c : Fin (d + 1) → F, ofCoeffs c = f := by
  obtain ⟨P, hP, eP⟩ := mem_degreeAtMost.1 hf
  exact ⟨degreeLTEquiv F _ ⟨P, mem_degreeLT_succ.2 hP⟩,
    funext fun t => by rw [ofCoeffs_eq_eval, LinearEquiv.symm_apply_apply, eP]⟩

theorem eq_zero (hf : f ∈ degreeAtMost F d) (hs : d < s.card) (h : ∀ t ∈ s, f t = 0) (t : F) : f t = 0 := by
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  rw [eq_zero_of_ofCoeffs hs h, map_zero, Pi.zero_apply]

theorem mono (hf : f ∈ degreeAtMost F d) (h : d ≤ e) : f ∈ degreeAtMost F e :=
  let ⟨P, hP, eP⟩ := mem_degreeAtMost.1 hf
  mem_degreeAtMost.2 ⟨P, hP.trans h, eP⟩

theorem translate (hf : f ∈ degreeAtMost F d) (a : F) : (fun t => f (a + t)) ∈ degreeAtMost F d :=
  let ⟨P, hP, eP⟩ := mem_degreeAtMost.1 hf
  mem_degreeAtMost.2 ⟨taylor a P, (natDegree_taylor P a).trans_le hP, fun t => by rw [taylor_eval, ← eP, add_comm]⟩

theorem const (a : F) : (fun _ => a) ∈ degreeAtMost F 0 := mem_degreeAtMost.2 ⟨C a, by simp⟩

theorem affine (a b : F) : (fun t => a + b * t) ∈ degreeAtMost F 1 :=
  mem_degreeAtMost.2 ⟨C b * X + C a, natDegree_linear_le, by simp [add_comm]⟩

theorem mul (hf : f ∈ degreeAtMost F d) (hg : g ∈ degreeAtMost F e) :
    (fun t => f t * g t) ∈ degreeAtMost F (d + e) :=
  let ⟨P, hP, eP⟩ := mem_degreeAtMost.1 hf
  let ⟨Q, hQ, eQ⟩ := mem_degreeAtMost.1 hg
  mem_degreeAtMost.2 ⟨P * Q, natDegree_mul_le_of_le hP hQ, by simp [eP, eQ]⟩

theorem pow (hf : f ∈ degreeAtMost F d) (n : ℕ) : (fun t => f t ^ n) ∈ degreeAtMost F (n * d) :=
  let ⟨P, hP, eP⟩ := mem_degreeAtMost.1 hf
  mem_degreeAtMost.2 ⟨P ^ n, natDegree_pow_le_of_le n hP, by simp [eP]⟩

theorem monomial (a : F) (h : e ≤ d) : (fun t => a * t ^ e) ∈ degreeAtMost F d :=
  mem_degreeAtMost.2 ⟨C a * X ^ e, (natDegree_C_mul_X_pow_le a e).trans h, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → F → F} (h : ∀ i ∈ s, f i ∈ degreeAtMost F d) :
    (fun t => ∑ i ∈ s, f i t) ∈ degreeAtMost F d := by
  simpa only [← Finset.sum_apply] using Submodule.sum_mem _ h

end degreeAtMost

end Lueck
