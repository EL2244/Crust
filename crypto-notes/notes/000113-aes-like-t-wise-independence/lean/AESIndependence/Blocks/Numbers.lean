import Mathlib

/-!
# The numbers ζ and η² of Lemma 8.9

Their arguments are the numbers of values of the three blocks. The paper gives the numbers of bits.
-/

noncomputable section
namespace AESIndependence

variable {q l l' Q L L' : ℝ}

/-- The number ζ of Lemma 8.9, for blocks with `q`, `l` and `l'` values. -/
def zeta (q l l' : ℝ) : ℝ := 3 / q + (√l⁻¹ + √(3 * (1 - l⁻¹) / (q * (l' - 1)))) ^ 2

/-- The number η² of Lemma 8.9, for blocks with `q`, `l` and `l'` values. -/
def etaSq (q l l' : ℝ) : ℝ := zeta q l l' + (1 - zeta q l l') / (q - 3)

theorem zeta_nonneg (hq : 0 ≤ q) : 0 ≤ zeta q l l' := by unfold zeta; positivity

/-- ζ is what Lemma 8.4(b) makes of the three cosines in Step 2. -/
theorem zeta_eq {e₁ e₂ e : ℝ} (hq : 0 < q) (hl : 1 < l) (hl' : 1 < l') (pos₁ : 0 ≤ e₁) (pos₂ : 0 ≤ e₂) (pos : 0 ≤ e)
    (h₁ : e₁ ^ 2 = 3 / q) (h₂ : e₂ ^ 2 = (l' - 1) / (l * l' - 1)) (h : e ^ 2 = (l - 1) / (l * l' - 1)) :
    (e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * e) / (1 - e ^ 2) = zeta q l l' := by
  have _ : 0 < l := by linarith
  have _ : 0 < l' - 1 := by linarith
  have _ : 0 < l * l' - 1 := by nlinarith
  have sine : 1 - e ^ 2 = l * (l' - 1) / (l * l' - 1) := by rw [h]; field_simp; ring
  obtain ⟨s, spos, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 1 - e ^ 2 :=
    ⟨√(1 - e ^ 2), Real.sqrt_pos.2 (by rw [sine]; positivity), Real.sq_sqrt (by rw [sine]; positivity)⟩
  have first : l⁻¹ = (e₂ / s) ^ 2 := by rw [div_pow, hs, sine, h₂]; field_simp
  have second : 3 * (1 - l⁻¹) / (q * (l' - 1)) = (e₁ * e / s) ^ 2 := by
    rw [div_pow, mul_pow, hs, sine, h₁, h]; field_simp
  rw [zeta, second, first, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), ← h₁, ← hs, ← add_div, div_pow,
    div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), hs]
  ring

/-! ## Larger blocks give smaller numbers -/

theorem zeta_anti (hq : 16 ≤ q) (hl : 4 ≤ l) (hl' : 4 ≤ l') (hQ : q ≤ Q) (hL : l ≤ L) (hL' : l' ≤ L') :
    zeta Q L L' ≤ zeta q l l' := by
  have _ : 0 < q := by linarith
  have _ : 0 < l := by linarith
  have _ : 0 < L := by linarith
  have quarter : l⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hl
  have smaller : L⁻¹ ≤ l⁻¹ := inv_anti₀ (by linarith) hL
  have large : 3 ≤ q * (l' - 1) := by nlinarith
  have c_le : √(3 / (q * (l' - 1))) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rwa [one_pow, div_le_one (by linarith)]⟩
  have C_le : √(3 / (Q * (L' - 1))) ≤ √(3 / (q * (l' - 1))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith))
  have U_le := Real.sqrt_le_sqrt smaller
  -- Below the diagonal, the cosine of an angle falls by less than its sine rises.
  have slow : √(1 - L⁻¹) ≤ √(1 - l⁻¹) + (√l⁻¹ - √L⁻¹) := by
    have below : √l⁻¹ ≤ √(1 - l⁻¹) := Real.sqrt_le_sqrt (by linarith)
    refine Real.sqrt_le_iff.2 ⟨by linarith [Real.sqrt_nonneg (1 - l⁻¹)], ?_⟩
    linarith [Real.sq_sqrt (by positivity : 0 ≤ l⁻¹), Real.sq_sqrt (by positivity : 0 ≤ L⁻¹),
      Real.sq_sqrt (by linarith : 0 ≤ 1 - l⁻¹), mul_nonneg (sub_nonneg.2 U_le) (sub_nonneg.2 (U_le.trans below))]
  refine add_le_add (div_le_div_of_nonneg_left (by norm_num) ‹_› hQ) (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [mul_div_right_comm, mul_div_right_comm 3 (1 - l⁻¹),
    Real.sqrt_mul' _ (by linarith), Real.sqrt_mul' _ (by linarith)]
  linarith [mul_le_mul C_le slow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_right c_le (sub_nonneg.2 U_le)]

theorem zeta_le (a b : ℝ) (ha : 0 ≤ a ∧ l⁻¹ ≤ a ^ 2) (hb : 0 ≤ b ∧ 3 * (1 - l⁻¹) / (q * (l' - 1)) ≤ b ^ 2) :
    zeta q l l' ≤ 3 / q + (a + b) ^ 2 :=
  add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_iff.2 ha) (Real.sqrt_le_iff.2 hb)) 2)

theorem etaSq_le {z : ℝ} (hq : 16 ≤ q) (h : zeta q l l' ≤ z) : etaSq q l l' ≤ z + (1 - z) / (q - 3) := by
  have := div_le_self (sub_nonneg.2 h) (by linarith : 1 ≤ q - 3)
  rw [etaSq, ← sub_add_sub_cancel 1 z, add_div]
  linarith

theorem etaSq_nonneg (hq : 16 ≤ q) : 0 ≤ etaSq q l l' := by
  have := div_le_self (zeta_nonneg (q := q) (l := l) (l' := l') (by linarith)) (by linarith : 1 ≤ q - 3)
  rw [etaSq, sub_div]
  linarith [div_nonneg zero_le_one (by linarith : 0 ≤ q - 3)]

/-- **Lemma 8.9(b).** -/
theorem etaSq_anti (hq : 16 ≤ q) (hl : 4 ≤ l) (hl' : 4 ≤ l') (hQ : q ≤ Q) (hL : l ≤ L) (hL' : l' ≤ L') :
    etaSq Q L L' ≤ etaSq q l l' := by
  have le_one : zeta q l l' ≤ 1 := (zeta_anti le_rfl le_rfl le_rfl hq hl hl').trans
    ((zeta_le 0.5 0.25 (by norm_num) (by norm_num)).trans (by norm_num))
  exact (etaSq_le (hq.trans hQ) (zeta_anti hq hl hl' hQ hL hL')).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)))

/-! ## The values that are used -/

/-- **Lemma 8.9(b)**, for a block of two words beside two more words. -/
theorem etaSq_two_words (hq : 16 ≤ q) : etaSq (q ^ 2) q q ≤ 3 / (2 * q) := by
  have _ : 0 < q := by linarith
  have _ : 0 < q - 1 := by linarith
  have pos : 0 < q⁻¹ := by positivity
  have small : q⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hq
  have root := Real.sq_sqrt pos.le
  have inner : 3 * (1 - q⁻¹) / (q ^ 2 * (q - 1)) = 3 * q⁻¹ ^ 3 := by field_simp
  have bound : zeta (q ^ 2) q q ≤ 3 * q⁻¹ ^ 2 + q⁻¹ * (1 + 7 / 4 * q⁻¹) ^ 2 := by
    refine (zeta_le √q⁻¹ (√q⁻¹ * (7 / 4 * q⁻¹)) ⟨by positivity, root.ge⟩ ⟨by positivity, ?_⟩).trans ?_
    · rw [inner, mul_pow, root]; linarith [pow_pos pos 3]
    · rw [← mul_one_add, mul_pow, root, inv_pow, div_eq_mul_inv 3]
  have rest : (1 - zeta (q ^ 2) q q) / (q ^ 2 - 3) ≤ 11 / 10 * q⁻¹ ^ 2 := by
    have one : q⁻¹ ^ 2 * q ^ 2 = 1 := by field_simp
    rw [div_le_iff₀ (by nlinarith)]
    linarith [zeta_nonneg (l := q) (l' := q) (sq_nonneg q), mul_le_mul_of_nonneg_left small pos.le]
  rw [etaSq, show 3 / (2 * q) = 3 / 2 * q⁻¹ by field_simp]
  linarith [mul_le_mul_of_nonneg_left small pos.le, mul_le_mul_of_nonneg_left small (sq_nonneg q⁻¹)]

theorem etaSq_16_4_4 : etaSq 16 4 4 ≤ 0.7239 :=
  (etaSq_le le_rfl (zeta_le 0.5 0.216507 (by norm_num) (by norm_num))).trans (by norm_num)

theorem etaSq_16_16_16 : etaSq 16 16 16 ≤ 0.3685 :=
  (etaSq_le le_rfl (zeta_le 0.25 0.10826 (by norm_num) (by norm_num))).trans (by norm_num)

theorem etaSq_256_256_256 : etaSq 256 256 256 ≤ 0.0205 :=
  (etaSq_le (by norm_num) (zeta_le 0.0625 0.00677 (by norm_num) (by norm_num))).trans (by norm_num)

theorem etaSq_1024_32_32 : etaSq 1024 32 32 ≤ 0.0386 :=
  (etaSq_le (by norm_num) (zeta_le 0.176777 0.009569 (by norm_num) (by norm_num))).trans (by norm_num)

theorem etaSq_1024_1024_1024 : etaSq 1024 1024 1024 ≤ 0.005 :=
  (etaSq_le (by norm_num) (zeta_le 0.03125 0.0017 (by norm_num) (by norm_num))).trans (by norm_num)

end AESIndependence
