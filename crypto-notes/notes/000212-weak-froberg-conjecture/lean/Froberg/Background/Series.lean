import Froberg.Definitions
/-!
# Power series

The coefficientwise order, truncation, the series 1 ± z^d with their powers and inverses, and the derivative.
-/
noncomputable section
namespace Froberg
open PowerSeries

variable {H K L : PowerSeries ℝ}

/-! ## The order -/

theorem CoeffLE.refl (H : PowerSeries ℝ) : H ≼ H := fun _ => le_rfl

theorem CoeffLE.trans (h : H ≼ K) (h' : K ≼ L) : H ≼ L := fun e => (h e).trans (h' e)

instance : Trans CoeffLE CoeffLE CoeffLE := ⟨CoeffLE.trans⟩

theorem CoeffLE.add {H' K' : PowerSeries ℝ} (h : H ≼ K) (h' : H' ≼ K') : H + H' ≼ K + K' := fun e => by
  simpa only [map_add] using add_le_add (h e) (h' e)

theorem CoeffLE.sum {α : Type*} {s : Finset α} {H K : α → PowerSeries ℝ} (h : ∀ i ∈ s, H i ≼ K i) :
    ∑ i ∈ s, H i ≼ ∑ i ∈ s, K i := fun e => by
  simpa only [map_sum] using Finset.sum_le_sum fun i hi => h i hi e

theorem CoeffLE.smul {c : ℝ} (h : H ≼ K) (hc : 0 ≤ c) : c • H ≼ c • K := fun e => by
  simpa only [coeff_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (h e) hc

theorem CoeffLE.of_smul {c : ℝ} (hc : 0 < c) (h : c • H ≼ c • K) : H ≼ K := fun e =>
  le_of_mul_le_mul_left (by simpa only [coeff_smul, smul_eq_mul] using h e) hc

theorem nonneg_iff : 0 ≼ H ↔ ∀ e, 0 ≤ coeff e H := by simp [CoeffLE]

/-- An inequality may be multiplied by a series with nonnegative coefficients. -/
theorem CoeffLE.mul_left (h : H ≼ K) (hL : 0 ≼ L) : L * H ≼ L * K := fun e => by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p.2) (nonneg_iff.1 hL p.1)

theorem nonneg_mul (hH : 0 ≼ H) (hK : 0 ≼ K) : 0 ≼ H * K := by simpa using hK.mul_left hH

/-- A coefficient of a product sees only the earlier coefficients of the factors. -/
theorem coeff_mul_nonneg {e : ℕ} (hL : 0 ≼ L) (h : ∀ i ≤ e, 0 ≤ coeff i H) : 0 ≤ coeff e (L * H) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p hp =>
    mul_nonneg (nonneg_iff.1 hL _) (h _ (Finset.HasAntidiagonal.antidiagonal.snd_le hp))

theorem nonneg_z_pow (d : ℕ) : 0 ≼ z ^ d := nonneg_iff.2 fun e => by
  rw [coeff_X_pow]; split_ifs <;> simp

theorem nonneg_one_add_z : 0 ≼ 1 + z := by simpa using (nonneg_z_pow 0).add (nonneg_z_pow 1)

/-! ## Truncation -/

theorem coeff_truncation_of_pos {e : ℕ} (h : ∀ i ≤ e, 0 < coeff i K) : coeff e (truncation K) = coeff e K := by
  rw [truncation, coeff_mk, ite_eq_left h]

theorem coeff_truncation_of_nonpos {i e : ℕ} (hi : i ≤ e) (h : coeff i K ≤ 0) : coeff e (truncation K) = 0 := by
  rw [truncation, coeff_mk, ite_eq_right fun h' => (h' i hi).not_ge h]

/-- A nonnegative series is at least [K]₊ if it is at least K for as long as K stays positive. -/
theorem truncation_le (hH : 0 ≼ H) (h : ∀ e, (∀ i ≤ e, 0 < coeff i K) → coeff e K ≤ coeff e H) :
    truncation K ≼ H := fun e => by
  rw [truncation, coeff_mk]
  split_ifs with pos
  exacts [h e pos, nonneg_iff.1 hH e]

/-! ## The series 1 ± z^d -/

theorem one_sub_mul_inv {d : ℕ} (hd : 1 ≤ d) : (1 - z ^ d) * (1 - z ^ d)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [Nat.one_le_iff_ne_zero.1 hd])

theorem one_add_mul_inv {d : ℕ} (hd : 1 ≤ d) : (1 + z ^ d) * (1 + z ^ d)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [Nat.one_le_iff_ne_zero.1 hd])

/-- The inverse of 1 - z^d is the geometric series 1 + z^d + z^2d + ⋯. -/
theorem nonneg_inv_one_sub {d : ℕ} (hd : 1 ≤ d) : 0 ≼ (1 - z ^ d)⁻¹ := nonneg_iff.2 fun e => by
  have hd := Nat.one_le_iff_ne_zero.1 hd
  have geometric : (1 - z ^ d)⁻¹ = expand d hd (mk 1) :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hd])).2
      (by simpa using congrArg (expand d hd) (mk_one_mul_one_sub_eq_one ℝ))
  rw [geometric, coeff_expand]
  split_ifs <;> simp

/-- The series 1 / (1 - z)^n counts the monomials in n variables. -/
theorem coeff_inv_one_sub_pow (n e : ℕ) : coeff e ((1 - z)⁻¹ ^ n) = n.multichoose e := by
  rw [(PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℝ)]
  cases n with
  | zero => cases e <;> simp [coeff_one]
  | succ n =>
    rw [mk_one_pow_eq_mk_choose_add, coeff_mk, Nat.multichoose_eq, Nat.succ_add_sub_one, Nat.choose_symm_add]

/-- The series (1 + z)^n counts the squarefree monomials. -/
theorem coeff_one_add_z_pow (n e : ℕ) : coeff e ((1 + z) ^ n) = (n.choose e : ℝ) := by
  rw [← Polynomial.coeff_one_add_X_pow, ← Polynomial.coeff_coe]
  simp

/-! ## The derivative -/

/-- The operator z d/dz multiplies each coefficient by its index. -/
theorem coeff_z_mul_derivative (e : ℕ) (H : PowerSeries ℝ) : coeff e (z * d⁄dz H) = e * coeff e H := by
  cases e with
  | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ e => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem mul_derivative_pow (H : PowerSeries ℝ) (k : ℕ) : H * d⁄dz (H ^ k) = k * d⁄dz H * H ^ k := by
  rw [derivative_pow]
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel]; ring

/-- Logarithmic derivatives add. -/
theorem derivative_prod {α : Type*} {s : Finset α} {H L : α → PowerSeries ℝ} (h : ∀ i ∈ s, d⁄dz (H i) = L i * H i) :
    d⁄dz (∏ i ∈ s, H i) = (∑ i ∈ s, L i) * ∏ i ∈ s, H i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.sum_cons, Derivation.leibniz, h.1, ih h.2, smul_eq_mul, smul_eq_mul]
    ring

theorem CoeffLE.derivative (h : H ≼ K) : d⁄dz H ≼ d⁄dz K := fun e => by
  rw [coeff_derivative, coeff_derivative]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

end Froberg
