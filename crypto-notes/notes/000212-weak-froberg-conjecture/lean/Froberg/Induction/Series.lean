import Froberg.Dual.PolynomialRing
/-!
# The coefficients of the predicted series

The integers Kₑ and Kₑ^(i) are `seriesCoeff n S d e` and `seriesCoeff n (S.erase i) d e`, and L_{D-1} is the sum
K₀ + ⋯ + K_{D-1}. The induction needs the product rule for the derivative of K, which is why the numbers fit.
-/
namespace Froberg.Dual

variable {Λ : Type}

/-- The coefficient of z^s in ∏ₗ (1 - z^dₗ) / (1 - z)^n, where `l` runs through `S`. -/
noncomputable def seriesCoeff (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (s : ℕ) : ℤ :=
  PowerSeries.coeff s ((∏ l ∈ S, (1 - PowerSeries.X ^ d l)) * PowerSeries.mk 1 ^ n)

theorem cast_seriesCoeff (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (s : ℕ) :
    seriesCoeff n S d s = PowerSeries.coeff s ((∏ l ∈ S, (1 - z ^ d l)) * (1 - z)⁻¹ ^ n) := by
  have inverse : (1 - z)⁻¹ = PowerSeries.map (Int.castRingHom ℝ) (.mk 1) :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 <| by
      simpa using congrArg (PowerSeries.map (Int.castRingHom ℝ)) (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  refine (PowerSeries.coeff_map (Int.castRingHom ℝ) s _).symm.trans ?_
  simp only [inverse, map_mul, map_prod, map_pow, map_sub, map_one, PowerSeries.map_X]

theorem coeff_regularSeries (n : ℕ) {m : ℕ} (d : Fin m → ℕ) (s : ℕ) :
    PowerSeries.coeff s (regularSeries n d) = seriesCoeff n Finset.univ d s := (cast_seriesCoeff n _ d s).symm

/-- With no forms, the series counts the monomials. -/
theorem seriesCoeff_empty (n : ℕ) (d : Λ → ℕ) (s : ℕ) : seriesCoeff n ∅ d s = n.multichoose s := by
  rw [← Int.cast_inj (α := ℝ), cast_seriesCoeff, Finset.prod_empty, one_mul, coeff_inv_one_sub_pow, Int.cast_natCast]

theorem seriesCoeff_congr (n : ℕ) (S : Finset Λ) {d d' : Λ → ℕ} (h : ∀ l ∈ S, d l = d' l) (s : ℕ) :
    seriesCoeff n S d s = seriesCoeff n S d' s := by
  unfold seriesCoeff
  congr 2
  exact Finset.prod_congr rfl fun l hl => by rw [h l hl]

variable [DecidableEq Λ]

/-- K = (1 - z^dᵢ) K^(i). -/
theorem seriesCoeff_erase (n : ℕ) {S : Finset Λ} (d : Λ → ℕ) {i : Λ} (hi : i ∈ S) (s : ℕ) :
    seriesCoeff n S d s = seriesCoeff n (S.erase i) d s -
      if d i ≤ s then seriesCoeff n (S.erase i) d (s - d i) else 0 := by
  unfold seriesCoeff
  rw [← Finset.mul_prod_erase S _ hi, mul_assoc, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_X_pow_mul']

theorem seriesCoeff_insert (n : ℕ) {S : Finset Λ} (d : Λ → ℕ) {a : Λ} (ha : a ∉ S) (s : ℕ) :
    seriesCoeff n (insert a S) d s = seriesCoeff n S d s - if d a ≤ s then seriesCoeff n S d (s - d a) else 0 := by
  rw [seriesCoeff_erase n d (Finset.mem_insert_self a S), Finset.erase_insert ha]

/-- As long as the prediction stays positive, so does the prediction for one form fewer. -/
theorem seriesCoeff_pos_of_insert {n : ℕ} {S : Finset Λ} {d : Λ → ℕ} {a : Λ} (ha : a ∉ S) (hd : 1 ≤ d a) {D : ℕ}
    (h : ∀ e ≤ D, 0 < seriesCoeff n (insert a S) d e) (e : ℕ) (he : e ≤ D) : 0 < seriesCoeff n S d e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have pos := h e he
    rw [seriesCoeff_insert n d ha] at pos
    split_ifs at pos
    · linarith [ih (e - d a) (by omega) (by omega)]
    · linarith

theorem seriesCoeff_partial_sum (n : ℕ) {S : Finset Λ} (d : Λ → ℕ) {i : Λ} (hi : i ∈ S) (D : ℕ) :
    ∑ s ∈ Finset.range D, seriesCoeff n S d s = ∑ s ∈ Finset.range D, seriesCoeff n (S.erase i) d s -
      ∑ s ∈ Finset.range (D - d i), seriesCoeff n (S.erase i) d s := by
  induction D with
  | zero => simp only [Nat.zero_sub, Finset.sum_range_zero, sub_zero]
  | succ D ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, seriesCoeff_erase n d hi D]
    by_cases h : d i ≤ D
    · rw [ite_eq_left h, show D + 1 - d i = D - d i + 1 by omega, Finset.sum_range_succ]
      ring
    · rw [ite_eq_right h, show D + 1 - d i = D - d i by omega]
      ring

/-- L = (1 + z + ⋯ + z^(dᵢ-1)) K^(i). -/
theorem seriesCoeff_sum (n : ℕ) {S : Finset Λ} (d : Λ → ℕ) {i : Λ} (hi : i ∈ S) (e : ℕ) :
    ∑ s ∈ Finset.range (e + d i), seriesCoeff n S d s =
      ∑ j ∈ Finset.range (d i), seriesCoeff n (S.erase i) d (e + j) := by
  rw [seriesCoeff_partial_sum n d hi, Nat.add_sub_cancel, Finset.sum_range_add]
  ring

/-! ## The product rule -/

/-- The case of no forms. -/
theorem mul_multichoose (n D : ℕ) :
    (D : ℤ) * n.multichoose D = n * ∑ s ∈ Finset.range D, (n.multichoose s : ℤ) := by
  induction D with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero, zero_mul, mul_zero]
  | succ D ih =>
    have h := congrArg (Nat.cast : ℕ → ℤ) (succ_mul_multichoose n D)
    rw [Finset.sum_range_succ]
    push_cast at h ⊢
    linear_combination h + ih

/-- How one term of the rule changes when a form is added. -/
theorem product_rule_term_insert (n : ℕ) {S : Finset Λ} (d : Λ → ℕ) {a l : Λ} (ha : a ∉ S) (hl : l ∈ S) (D : ℕ) :
    (if d l ≤ D then (d l : ℤ) * seriesCoeff n ((insert a S).erase l) d (D - d l) else 0) =
      (if d l ≤ D then (d l : ℤ) * seriesCoeff n (S.erase l) d (D - d l) else 0) -
      if d a ≤ D then
        (if d l ≤ D - d a then (d l : ℤ) * seriesCoeff n (S.erase l) d (D - d a - d l) else 0) else 0 := by
  have hne : a ≠ l := fun e => ha (e ▸ hl)
  have ha' : a ∉ S.erase l := fun h => ha (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert_of_ne hne, seriesCoeff_insert n d ha', Nat.sub_right_comm D (d a)]
  split_ifs <;> first | (exfalso; omega) | ring

/-- **The product rule** D K_D = n L_{D-1} - ∑ₗ dₗ K_{D-dₗ}^(l). -/
theorem seriesCoeff_product_rule (n : ℕ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) :
    D * seriesCoeff n S d D = n * ∑ s ∈ Finset.range D, seriesCoeff n S d s -
      ∑ l ∈ S, if d l ≤ D then d l * seriesCoeff n (S.erase l) d (D - d l) else 0 := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    simp only [seriesCoeff_empty, Finset.sum_empty, sub_zero]
    exact mul_multichoose n D
  | insert a S ha ih =>
    rw [seriesCoeff_partial_sum n d (Finset.mem_insert_self a S), Finset.sum_insert ha,
      Finset.erase_insert ha,
      seriesCoeff_insert n d ha, Finset.sum_congr rfl fun l hl => product_rule_term_insert n d ha hl D,
      Finset.sum_sub_distrib]
    have h1 := ih D
    by_cases h : d a ≤ D
    · have h2 := ih (D - d a)
      rw [Nat.cast_sub h] at h2
      simp only [ite_eq_left h]
      linear_combination h1 - h2
    · simp only [ite_eq_right h, Finset.sum_const_zero]
      rw [show D - d a = 0 by omega, Finset.sum_range_zero]
      linear_combination h1

end Froberg.Dual
