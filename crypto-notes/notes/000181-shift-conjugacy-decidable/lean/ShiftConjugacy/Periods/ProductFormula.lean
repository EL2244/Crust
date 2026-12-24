import ShiftConjugacy.Corollaries
/-!
# The product formula (3.1)

det(I - tA) = ∏ (1 - t^k)^(o_k). The factors with k > N are 1 modulo t^(N+1), so the formula says that the coefficients
up to degree N are those of the product over k ≤ N. Both sides satisfy Newton's recursion in the traces
tr A^m = ∑ d o_d.
-/
namespace ShiftConjugacy.Periods
open Finset PowerSeries
noncomputable section

/-- ∑ k t^(k j) over j ≥ 1, the series of k t^k / (1 - t^k). -/
def multiples (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun m => if 0 < m ∧ k ∣ m then k else 0

theorem one_sub_mul_multiples {k : ℕ} (hk : 0 < k) : (1 - X ^ k) * multiples k = (k : ℤ⟦X⟧) * X ^ k := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', ← map_natCast (C (R := ℤ)), coeff_C_mul, coeff_X_pow]
  simp only [multiples, coeff_mk]
  obtain lt | rfl | gt := lt_trichotomy m k
  · rw [ite_eq_right (fun h => absurd (Nat.le_of_dvd h.1 h.2) (by omega)), ite_eq_right (by omega), ite_eq_right lt.ne]; simp
  · simp [hk]
  · have : k ∣ m - k ↔ k ∣ m := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le gt.le
      simp
    simp [gt.le, gt.ne', this, hk.trans gt, gt]

/-- t f′ = - f g. -/
def LogDerivative (f : Polynomial ℤ) (g : ℤ⟦X⟧) : Prop := X * (f.derivative : ℤ⟦X⟧) = -((f : ℤ⟦X⟧) * g)

variable {f f' : Polynomial ℤ} {g g' : ℤ⟦X⟧}

theorem LogDerivative.mul (h : LogDerivative f g) (h' : LogDerivative f' g') : LogDerivative (f * f') (g + g') := by
  unfold LogDerivative at *
  simp only [Polynomial.derivative_mul, Polynomial.coe_add, Polynomial.coe_mul]
  linear_combination (f : ℤ⟦X⟧) * h' + (f' : ℤ⟦X⟧) * h

theorem LogDerivative.pow (h : LogDerivative f g) (n : ℕ) : LogDerivative (f ^ n) (n • g) := by
  induction n with
  | zero => simp [LogDerivative]
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem logDerivative_factor {k : ℕ} (hk : 0 < k) : LogDerivative (1 - Polynomial.X ^ k) (multiples k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have := one_sub_mul_multiples hk
  simp only [LogDerivative, map_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow, Polynomial.coe_sub,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one, Polynomial.coe_zero, Polynomial.coe_C,
    Nat.add_sub_cancel, map_natCast (C (R := ℤ)), this]
  ring

theorem logDerivative_prod (o : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    LogDerivative (∏ k ∈ s, (1 - Polynomial.X ^ k) ^ o k) (∑ k ∈ s, o k • multiples k) := by
  induction s using Finset.induction_on with
  | empty => simp [LogDerivative]
  | insert k s new ih =>
    rw [prod_insert new, sum_insert new]
    exact ((logDerivative_factor (hs k (mem_insert_self ..))).pow _).mul (ih fun j hj => hs j (mem_insert_of_mem hj))

/-- Newton's recursion. -/
theorem LogDerivative.recursion (h : LogDerivative f g) (one : f.coeff 0 = 1) (zero : coeff 0 g = 0) (k : ℕ) :
    f.coeff (k + 1) * (k + 1) + coeff (k + 1) g + ∑ j ∈ range k, f.coeff (j + 1) * coeff (k - j) g = 0 := by
  have := congrArg (coeff (k + 1)) h
  rw [coeff_succ_X_mul, Polynomial.coeff_coe, Polynomial.coeff_derivative, map_neg, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ', Nat.sub_self, zero] at this
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Polynomial.coeff_coe, one] at this
  linear_combination this

end
end ShiftConjugacy.Periods

namespace ShiftConjugacy
open Finset Periods
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Polynomial in
/-- **Equation (3.1)**, one degree at a time: det(I - tA) = ∏ (1 - t^k)^(o_k). -/
theorem det_presentation_eq_prod (A : Matrix ι ι ℕ) {N m : ℕ} (hm : m ≤ N) :
    (presentation A).det.coeff m = (∏ k ∈ Icc 1 N, (1 - X ^ k : ℤ[X]) ^ orbitCount A k).coeff m := by
  have log := logDerivative_prod (orbitCount A) (Icc 1 N) fun k hk => (mem_Icc.1 hk).1
  have traces (m : ℕ) (pos : 0 < m) (hm : m ≤ N) :
      PowerSeries.coeff m (∑ k ∈ Icc 1 N, orbitCount A k • multiples k) = (toInt A ^ m).trace := by
    rw [trace_pow (nonneg_toInt A) pos, orbits_toInt, map_sum, Nat.cast_sum, Nat.divisors, sum_filter,
      ← sum_subset (s₁ := Ico 1 (m + 1)) (fun k hk => by rw [mem_Ico] at hk; rw [mem_Icc]; omega)]
    · exact sum_congr rfl fun k _ => by rw [map_nsmul]; simp [multiples, pos, mul_comm]
    · intro k hk out
      have : ¬ k ∣ m := fun dvd => out (mem_Ico.2 ⟨(mem_Icc.1 hk).1, Nat.lt_succ_of_le (Nat.le_of_dvd pos dvd)⟩)
      rw [map_nsmul]; simp [multiples, this]
  have one : (∏ k ∈ Icc 1 N, (1 - X ^ k : ℤ[X]) ^ orbitCount A k).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    exact prod_eq_one fun k hk => by simp [show k ≠ 0 by have := (mem_Icc.1 hk).1; omega]
  rw [det_presentation]
  induction m using Nat.caseStrongRecOn with
  | zero => rw [coeff_charpolyRev_zero, one]
  | ind k ih =>
    have series := log.recursion one (by simp [multiples]) k
    rw [traces _ k.succ_pos hm, sum_congr rfl fun j hj => by
      have := mem_range.1 hj
      rw [← ih (j + 1) this (by omega), traces _ (by omega) (by omega)], ← newton (toInt A) k, add_left_inj,
      add_left_inj] at series
    exact (mul_right_cancel₀ (by omega) series).symm

end ShiftConjugacy
