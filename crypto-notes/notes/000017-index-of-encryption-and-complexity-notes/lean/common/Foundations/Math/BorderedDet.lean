import Mathlib
import Foundations.Math.BinomialMod2

/-! # A bordered determinant and a Taylor coefficient in characteristic two

We border `Z · diag π + v` by a constant row and a constant column and study the determinant: its degree,
its top coefficient, and the effect of column operations and of the shift `Z ↦ Z + μ`. -/

noncomputable section

namespace Pke

open Polynomial

variable {R : Type} [CommRing R]

/-- For a power of two `ν` and `f` of degree less than `2 ν`: the coefficient of `Z ^ (ν - 1)` in `f (Z + μ)`. -/
theorem coeff_taylor_two_pow [Algebra F2 R] {n k : ℕ} (hk : k + 1 = 2 ^ n) {f : R[X]}
    (hf : f.natDegree ≤ 2 ^ n + k) (μ : R) :
    (taylor μ f).coeff k = f.coeff k + μ ^ 2 ^ n * f.coeff (2 ^ n + k) := by
  have h : hasseDeriv k f = C (f.coeff k) + X ^ 2 ^ n * C (f.coeff (2 ^ n + k)) := by
    ext j
    rw [hasseDeriv_coeff, coeff_add, coeff_C, mul_comm (X ^ _), coeff_C_mul_X_pow]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [ite_eq_left rfl, ite_eq_right (by omega)]
      simp
    rw [ite_eq_right hj.ne', zero_add]
    rcases lt_or_ge (2 ^ n) j with hj' | hj'
    · rw [ite_eq_right hj'.ne', coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [show j + k = 2 ^ n + (j - 1) by omega, ← map_natCast (algebraMap F2 R), choose_two_pow_add_of_lt (by omega)]
    split_ifs with hjn
    · rw [show j - 1 = k by omega]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [taylor_coeff, h]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix obtained from `Z · diag π + v` by adding the row `a`, the column `b` and the corner entry `c`. -/
noncomputable def bordered (π : ι → R) (v : ι → ι → R) (a b : ι → R) (c : R) :
    Matrix (Option ι) (Option ι) R[X] :=
  Matrix.of fun
    | some r, some s => (if r = s then C (π r) * X else 0) + C (v r s)
    | none, some s => C (a s)
    | some r, none => C (b r)
    | none, none => C c

variable (π : ι → R) (v : ι → ι → R) (a b : ι → R) (c : R)

omit [Fintype ι] in
private theorem natDegree_bordered_none (i : Option ι) : (bordered π v a b c i none).natDegree ≤ 0 := by
  cases i <;> simp [bordered]

omit [Fintype ι] in
private theorem natDegree_bordered_some (i : Option ι) (s : ι) :
    (bordered π v a b c i (some s)).natDegree ≤ 1 := by
  cases i with
  | none => simp [bordered]
  | some r =>
    simp only [bordered, Matrix.of_apply]
    split_ifs
    · exact natDegree_linear_le
    · simp

private theorem natDegree_prod_bordered (σ : Equiv.Perm (Option ι)) :
    (∏ s, bordered π v a b c (σ (some s)) (some s)).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun s _ => natDegree_bordered_some π v a b c _ s).trans
    (by simp)

theorem natDegree_det_bordered : (bordered π v a b c).det.natDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  simp only [← map_intCast (C : R →+* R[X])]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans ?_
  rw [Fintype.prod_option]
  refine natDegree_mul_le.trans ?_
  simpa using add_le_add (natDegree_bordered_none π v a b c _) (natDegree_prod_bordered π v a b c σ)

theorem coeff_det_bordered : (bordered π v a b c).det.coeff (Fintype.card ι) = c * ∏ r, π r := by
  have key (σ : Equiv.Perm (Option ι)) : (∏ i, bordered π v a b c (σ i) i).coeff (Fintype.card ι) =
      (bordered π v a b c (σ none) none).coeff 0 * ∏ s, if σ (some s) = some s then π s else 0 := by
    rw [Fintype.prod_option, ← zero_add (Fintype.card ι), coeff_mul_add_eq_of_natDegree_le
      (natDegree_bordered_none π v a b c _) (natDegree_prod_bordered π v a b c σ), ← Finset.card_univ,
      ← mul_one Finset.univ.card, coeff_prod_of_natDegree_le _ _ _ fun s _ => natDegree_bordered_some π v a b c _ s]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases σ (some s) with _ | r
    · simp [bordered]
    · by_cases h : r = s <;> simp [bordered, coeff_C, h]
  rw [Matrix.det_apply']
  simp only [← map_intCast (C : R →+* R[X])]
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [coeff_C_mul, key]
    simp [bordered]
  · intro σ _ hσ
    obtain ⟨s, hs⟩ : ∃ s, σ (some s) ≠ some s := by
      by_contra! h
      refine hσ (Equiv.ext fun i => ?_)
      rcases i with _ | s
      · rcases h' : σ none with _ | r
        · rfl
        · exact absurd (σ.injective (h'.trans (h r).symm)) (by simp)
      · exact h s
    rw [coeff_C_mul, key, Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs), mul_zero, mul_zero]

/-- The determinant after `Γ s` times the last column is added to column `s` and the indeterminate is
shifted by `μ`. -/
theorem det_bordered_shift (Γ : ι → R) (μ : R) :
    (bordered π (fun r s => v r s + (b r * Γ s + if r = s then π r * μ else 0)) (fun s => a s + c * Γ s) b c).det =
      taylor μ (bordered π v a b c).det := by
  change _ = (taylorAlgHom μ).toRingHom _
  rw [RingHom.map_det, ← Matrix.det_transpose,
    ← Matrix.det_transpose (RingHom.mapMatrix _ _)]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun s => s.elim 0 fun s => C (Γ s)) none rfl ?_
  have hC (x : R) : taylorAlgHom μ (C x) = C x := taylor_C μ x
  rintro (_ | s) (_ | r)
  · simp [bordered, hC]
  · simp [bordered, hC]
  · simp [bordered, hC, mul_comm (C (Γ s))]
  · by_cases h : r = s
    · simp [bordered, hC, h]
      ring
    · simp [bordered, hC, h, mul_comm (C (Γ s))]

end Pke
