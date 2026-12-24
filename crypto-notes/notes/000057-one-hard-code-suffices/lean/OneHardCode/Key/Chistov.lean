import Mathlib
import Shared.Complexity.Math.F2

/-!
# Chistov's formula for the determinant

The inverse of the power series `det (1 - z A)` is a product of diagonal entries of geometric series of matrices. So a
determinant is computed by a constant number of layers of sums, products and powers.
-/

noncomputable section
namespace OneHardCode.Key
open Complexity Matrix Polynomial Finset

variable {N : Type} [Fintype N] [DecidableEq N]
variable {R : Type} [CommRing R]

/-- The matrix with only the rows in `T` kept. -/
def keep (T : Finset N) (A : Matrix N N R) : Matrix N N R := of fun i j => if i ∈ T then A i j else 0

@[simp] theorem keep_univ (A : Matrix N N R) : keep univ A = A := by ext; simp [keep]

/-- The diagonal entry `i` of the inverse of 1 - z A, up to order `L`. -/
def ratio (z : R) (L : ℕ) (A : Matrix N N R) (i : N) : R := ∑ n ∈ range L, ((z • A) ^ n) i i

/-- By Cramer's rule this entry is the ratio of two consecutive determinants. -/
theorem det_ratio (z : R) (L : ℕ) (A : Matrix N N R) {T : Finset N} {i : N} (hi : i ∉ T) :
    z ^ L ∣ (1 - z • keep T A).det - (1 - z • keep (insert i T) A).det * ratio z L (keep (insert i T) A) i := by
  have row : (1 - z • keep T A).det = adjugate (1 - z • keep (insert i T) A) i i := by
    rw [adjugate_apply]; congr 1; ext a b
    by_cases e : a = i
    · subst e; simp [keep, hi, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [keep, e]
  generalize keep (insert i T) A = M at row
  have geo := congrArg (fun G : Matrix N N R => (adjugate (1 - z • M : Matrix N N R) * G : Matrix N N R) i i)
    (mul_neg_geom_sum (z • M) L)
  beta_reduce at geo
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at geo
  rw [row, ratio, geo, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, _root_.smul_pow, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, sub_sub_cancel]
  exact dvd_mul_right _ _

/-- **Chistov's identity.** The product of the ratios telescopes to the inverse of the determinant. -/
theorem chistov (z : R) (L : ℕ) (T : Finset N) : ∃ U : N → Finset N, ∀ A : Matrix N N R,
    z ^ L ∣ 1 - (1 - z • keep T A).det * ∏ i ∈ T, ratio z L (keep (U i) A) i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun A => by rw [show keep ∅ A = 0 by ext; simp [keep]]; simp⟩
  | insert i T hi ih =>
    obtain ⟨U, h⟩ := ih
    refine ⟨Function.update U i (insert i T), fun A => ?_⟩
    obtain ⟨a, ha⟩ := h A
    obtain ⟨b, hb⟩ := det_ratio z L A hi
    rw [prod_insert hi, Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]]
    exact ⟨a + b * ∏ i ∈ T, ratio z L (keep (U i) A) i, by linear_combination ha + (∏ i ∈ T, ratio z L (keep (U i) A) i) * hb⟩

/-- A power series is inverted by a geometric series. -/
theorem invert {L : ℕ} {p q : F2[X]} (h : X ^ L ∣ 1 - p * q) {n : ℕ} (hn : n < L) :
    p.coeff n = (∑ i ∈ range L, (1 - q) ^ i).coeff n := by
  have q0 : X ∣ 1 - q := by
    have := X_pow_dvd_iff.1 h 0 (by omega)
    rw [coeff_sub, coeff_one_zero, mul_coeff_zero] at this
    rw [X_dvd_iff, coeff_sub, coeff_one_zero]
    exact (by decide : ∀ u v : F2, 1 - u * v = 0 → 1 - v = 0) _ _ this
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := pow_dvd_pow_of_dvd q0 L
  have geo := mul_neg_geom_sum (1 - q) L
  generalize ∑ i ∈ range L, (1 - q) ^ i = G at geo
  rw [hb] at geo
  rw [← sub_eq_zero, ← coeff_sub]
  exact X_pow_dvd_iff.1 ⟨p * b - G * a, by linear_combination -G * ha - p * geo⟩ n hn

/-- The determinant of A is the value at z = 1 of det(1 - z (1 - A)), the reversed characteristic polynomial of 1 - A. -/
theorem det_coeffs (A : Matrix N N F2) {L : ℕ} (hL : Fintype.card N < L) :
    A.det = ∑ n ∈ range L, (1 - A).charpolyRev.coeff n := by
  have deg : (1 - A).charpolyRev.natDegree ≤ Fintype.card N :=
    reverse_charpoly (1 - A) ▸ (reverse_natDegree_le _).trans_eq (charpoly_natDegree_eq_dim _)
  have ev := eval_eq_sum_range' (deg.trans_lt hL) 1
  simp only [one_pow, mul_one] at ev
  rw [← ev, charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

end OneHardCode.Key
