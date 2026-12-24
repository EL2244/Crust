import Shared.LinearAlgebra.Determinant
import Shared.LinearAlgebra.RankNormalForm
/-!
# The determinant and the traces

By Newton's identities, det(I - tM) and the traces of the powers of M determine each other. This is the part of the
product formula (3.1) that is needed. If det(I - tM) = 1 - dt, it follows that a power of M has rank one, which is the
starting point for Corollary 1.3(a).
-/
namespace ShiftConjugacy.Periods
open Matrix Finset Polynomial
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Jacobi's formula. -/
theorem derivative_det (N : Matrix ι ι ℤ[X]) : derivative N.det = ∑ i, ∑ j, derivative (N i j) * N.adjugate j i := by
  have expand (N : Matrix ι ι ℤ[X]) : N.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ i, N i (σ i) :=
    (det_transpose N).symm.trans (det_apply' _)
  refine Eq.trans ?_ (sum_congr rfl fun i _ => det_updateRow_eq_sum N i fun j => derivative (N i j))
  simp only [expand, map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_prod_finset,
    Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => congrArg _ ?_
  rw [← prod_erase_mul _ _ (mem_univ i), updateRow_self]
  exact congrArg (· * _) (prod_congr rfl fun j hj => by rw [updateRow_ne (ne_of_mem_erase hj)])

variable (M : Matrix ι ι ℤ)

/-- I - tM. Its determinant is `M.charpolyRev`. -/
def pencil : Matrix ι ι ℤ[X] := 1 - (X : ℤ[X]) • M.map C

/-- The coefficient of t^k in the adjugate of I - tM. -/
def adjugateCoeff (k : ℕ) : Matrix ι ι ℤ := of fun i j => ((pencil M).adjugate i j).coeff k

theorem coeff_charpolyRev_zero : M.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem adjugate_entry (i j : ι) :
    (pencil M).adjugate i j = (if i = j then M.charpolyRev else 0) + X * ∑ l, C (M i l) * (pencil M).adjugate l j := by
  have : (1 - (X : ℤ[X]) • M.map C) * (pencil M).adjugate = _ := mul_adjugate (pencil M)
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, Matrix.smul_mul] at this
  refine (congrFun₂ this i j).trans (congrArg₂ (· + ·) (?_ : M.charpolyRev * (1 : Matrix ι ι ℤ[X]) i j = _) rfl)
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem adjugateCoeff_zero : adjugateCoeff M 0 = 1 := by
  ext i j
  rw [adjugateCoeff, of_apply, adjugate_entry, coeff_add, coeff_X_mul_zero]
  by_cases h : i = j <;> simp [h, Matrix.one_apply, coeff_charpolyRev_zero]

theorem adjugateCoeff_succ (k : ℕ) :
    adjugateCoeff M (k + 1) = M.charpolyRev.coeff (k + 1) • 1 + M * adjugateCoeff M k := by
  ext i j
  rw [adjugateCoeff, of_apply, adjugate_entry, coeff_add, coeff_X_mul, finsetSum_coeff, Matrix.add_apply,
    Matrix.smul_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.mul_apply, adjugateCoeff]

/-- **Newton's identities.** Compare coefficients in Jacobi's formula for I - tM. -/
theorem newton (k : ℕ) : M.charpolyRev.coeff (k + 1) * (k + 1) + (M ^ (k + 1)).trace +
    ∑ j ∈ range k, M.charpolyRev.coeff (j + 1) * (M ^ (k - j)).trace = 0 := by
  have jacobi : M.charpolyRev.coeff (k + 1) * (k + 1) = -(M * adjugateCoeff M k).trace := by
    have slope (i j) : derivative (pencil M i j) = -C (M i j) := by by_cases h : i = j <;> simp [pencil, h]
    rw [← coeff_derivative, charpolyRev, ← pencil, derivative_det]
    simp only [slope, finsetSum_coeff, neg_mul, coeff_neg, coeff_C_mul, sum_neg_distrib]; rfl
  have expand : M * adjugateCoeff M k = M ^ (k + 1) + ∑ j ∈ range k, M.charpolyRev.coeff (j + 1) • M ^ (k - j) := by
    clear jacobi
    induction k with
    | zero => simp [adjugateCoeff_zero]
    | succ k ih =>
      rw [adjugateCoeff_succ, ih, sum_range_succ, mul_add, mul_add, ← pow_succ', Finset.mul_sum, Matrix.mul_smul,
        mul_one, Nat.add_sub_cancel_left, pow_one, add_comm, add_assoc]
      congr 2
      exact sum_congr rfl fun j hj => by rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_comm (mem_range.1 hj).le]
  simp only [jacobi, expand, trace_add, trace_sum, trace_smul, smul_eq_mul]
  ring

/-- **The determinant and the traces determine each other**, one degree at a time. -/
theorem charpolyRev_eq_iff_traces (N : Matrix κ κ ℤ) :
    M.charpolyRev = N.charpolyRev ↔ ∀ k, 0 < k → (M ^ k).trace = (N ^ k).trace := by
  have step (k : ℕ) (coeffs : ∀ j ≤ k, M.charpolyRev.coeff j = N.charpolyRev.coeff j)
      (traces : ∀ j ≤ k, 0 < j → (M ^ j).trace = (N ^ j).trace) :
      M.charpolyRev.coeff (k + 1) * (k + 1) + (M ^ (k + 1)).trace =
        N.charpolyRev.coeff (k + 1) * (k + 1) + (N ^ (k + 1)).trace := by
    have := newton M k
    rw [sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [coeffs _ this, traces _ (by omega) (by omega)],
      ← newton N k] at this
    exact add_right_cancel this
  refine ⟨fun h k => ?_, fun h => Polynomial.ext fun k => ?_⟩ <;> induction k using Nat.caseStrongRecOn
  · simp
  · rename_i k ih
    exact fun _ => by simpa [h] using step k (fun _ _ => by rw [h]) ih
  · rw [coeff_charpolyRev_zero, coeff_charpolyRev_zero]
  · rename_i k ih
    have := step k ih fun j _ => h j
    rw [h _ k.succ_pos, add_left_inj] at this
    exact mul_right_cancel₀ (by omega) this

/-! ## A single non-zero eigenvalue -/

theorem charpolyRev_eq_linear_iff (d : ℤ) : M.charpolyRev = 1 - C d * X ↔ ∀ k, 0 < k → (M ^ k).trace = d ^ k := by
  have det : (diagonal fun _ : Fin 1 => d).charpolyRev = 1 - C d * X := by simp [charpolyRev, mul_comm]
  simp [← det, charpolyRev_eq_iff_traces, diagonal_pow, -eq_intCast, -det_unique]

/-- The adjugate is a polynomial, so if d is the only non-zero eigenvalue, then the powers end up geometric. -/
theorem exists_pow_succ_eq {d : ℤ} (h : ∀ k, 0 < k → (M ^ k).trace = d ^ k) : ∃ k, 0 < k ∧ M ^ (k + 1) = d • M ^ k := by
  rw [← charpolyRev_eq_linear_iff] at h
  have formula (k : ℕ) : adjugateCoeff M (k + 1) = M ^ (k + 1) - d • M ^ k := by
    induction k with
    | zero => rw [adjugateCoeff_succ, adjugateCoeff_zero, h]; simp [coeff_one, neg_add_eq_sub]
    | succ k ih =>
      rw [adjugateCoeff_succ, ih, h, mul_sub, Matrix.mul_smul, ← pow_succ', ← pow_succ']
      simp [coeff_one, coeff_X, -coeff_mul_X]
  obtain ⟨k, pos, large⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun p : ι × ι =>
    Filter.eventually_gt_atTop ((pencil M).adjugate p.1 p.2).natDegree)).exists
  refine ⟨k, pos, sub_eq_zero.1 ((formula k).symm.trans (Matrix.ext fun i j => ?_))⟩
  exact coeff_eq_zero_of_natDegree_lt ((large (i, j)).trans k.lt_succ_self)

/-- A multiple of a projection of trace 1 has rank one. -/
theorem rank_one {P : Matrix ι ι ℤ} {c : ℤ} (hc : c ≠ 0) (square : P * P = c • P) (trace : P.trace = c) {i : ι}
    (hi : P i i ≠ 0) (j k : ι) : P i i * P j k = P j i * P i k := by
  let Q : Matrix ι ι ℚ := of fun j k => P j k / c
  have idempotent : Q * Q = Q := by
    ext j k
    have entry : ∑ l, (P j l * P l k : ℚ) = c * P j k := mod_cast congrFun₂ square j k
    simp [Q, Matrix.mul_apply, div_mul_div_comm, ← sum_div, entry, mul_div_mul_left, hc]
  have one : Q.trace = 1 := by
    have diagonal : ∑ j, (P j j : ℚ) = c := mod_cast trace
    simp [Q, Matrix.trace, ← sum_div, diagonal, hc]
  rw [trace_eq_rank_of_mul_self idempotent, Nat.cast_eq_one] at one
  obtain ⟨u, v, product, -⟩ := exists_rank_factorization one
  have entry (j k) : (P j k : ℚ) = u j 0 * v 0 k * c := by
    simpa [Q, Matrix.mul_apply, div_eq_iff, hc] using congrFun₂ product j k
  qify
  simp only [entry]; ring

end
end ShiftConjugacy.Periods
