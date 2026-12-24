import DelsarteLimit.Sheet.Gradient
import DelsarteLimit.Sheet.Weights
import DelsarteLimit.Sheet.Quarter

/-! # The boundary value problem is solved (equation (8.3))

`J = q φ'` is real on the circle and on the cut, and `S = q + (1 - q²) φ'` is real on the slit. There they are the
monotone real functions of `Weights.lean`. -/

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

variable {k σ s m ν : ℝ} {q : ℂ}

/-- `J` is real wherever the radical is a real multiple of `q`. -/
theorem mul_φ'_eq_J (hq : q ≠ 0) (h : radical k q = 2 * q * ν) : q * φ' k q = J k ν := by
  rw [φ', J, ← integral_div, ← integral_complex_ofReal, ← integral_const_mul]
  congr 1 with d
  rw [h, ← mul_add, add_comm]
  push_cast
  field_simp

theorem J_on_circle (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) : q * φ' k q = J k √(1 - k ^ 2 * q.im ^ 2) :=
  mul_φ'_eq_J (norm_pos_iff.1 (norm ▸ one_pos)) (radical_circle hk hq norm)

/-- At the point `i s` of the cut, `φ'` is imaginary, so that `J` is real. Moreover `0 < J ≤ s² / (1 + s²)`. -/
theorem φ'_on_cut (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc σ 1) :
    ∃ y : ℝ, y ∈ Ioc 0 (s / (1 + s ^ 2)) ∧ φ' (modulus σ) (s * Complex.I) = -(y * Complex.I) := by
  have hk := modulus_mem hσ
  have pos := hσ.1.trans_le hs.1
  have ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pos.ne'
  obtain ⟨ν, hν, eq⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ radical (modulus σ) (s * Complex.I) = 2 * (s * Complex.I) * ν := by
    refine ⟨√((2 * s) ^ 2 - (modulus σ * (1 + s ^ 2)) ^ 2) / (2 * s), by positivity, ?_⟩
    rw [radical_cut hk.1.le (modulus_mul_le hσ hs)]
    generalize √((2 * s) ^ 2 - (modulus σ * (1 + s ^ 2)) ^ 2) = r
    push_cast
    field_simp
  -- `J` is at most its value `σ² / (1 + σ²)` at the tip of the slit.
  have le : J (modulus σ) ν ≤ (1 - (1 - σ ^ 2) / (1 + σ ^ 2)) / 2 :=
    J_le hk hν (div_nonneg (by nlinarith [hσ.1, hσ.2]) (by positivity)) (by unfold modulus; field_simp; ring)
  refine ⟨J (modulus σ) ν / s, ⟨div_pos (J_pos hk hν) pos, (div_le_iff₀ pos).2 (le.trans ?_)⟩, ?_⟩
  · rw [one_sub_div (by positivity), div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ hσ.1.le hs.1 2]
  · apply mul_left_cancel₀ (mul_ne_zero ne Complex.I_ne_zero)
    rw [mul_φ'_eq_J (mul_ne_zero ne Complex.I_ne_zero) eq, mul_neg, mul_mul_mul_comm, Complex.I_mul_I]
    push_cast
    field_simp

/-- On the slit, where `m` is real, the real part of `φ'` comes from `S` and the imaginary part is elementary. -/
theorem φ'_on_slit (hk : k ∈ Ioc 0 1) (hs : s ∈ Icc 0 1) (h : radical k (s * Complex.I) = ((1 + s ^ 2) * m : ℝ)) :
    φ' k (s * Complex.I) = ⟨S k m / (1 + s ^ 2), -s / (1 + s ^ 2)⟩ := by
  have pos : 0 < 1 + s ^ 2 := by positivity
  have square : ((1 + s ^ 2) * m) ^ 2 = k ^ 2 * (1 + s ^ 2) ^ 2 - 4 * s ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← h, radical_sq, mul_pow, Complex.I_sq]
    push_cast
    ring
  -- Up to a constant, the squared modulus of the denominator is the denominator in `S` and `average_companion`.
  have normSq (d : ℝ) : Complex.normSq (((1 + s ^ 2) * m : ℝ) + 2 * (s * Complex.I) * d) =
      (1 + s ^ 2) ^ 2 * (m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2) := by
    simp [Complex.normSq_apply, sq]
    linear_combination d ^ 2 * square
  apply Complex.ext
  · show _ = S k m / _
    rw [re_φ' hk (mul_I_mem_quarter hs), S, div_eq_inv_mul, ← integral_const_mul]
    refine average_congr hk fun d _ => ?_
    rw [h, one_div, Complex.inv_re, normSq, ← div_div, ← mul_div_assoc]
    congr 1
    rw [Complex.add_re, Complex.ofReal_re, show (2 * (s * Complex.I) * d).re = 0 by simp, add_zero]
    field_simp
  · have companion := average_companion (c := (1 - s ^ 2) / (1 + s ^ 2)) (m := m) hk
      (div_nonneg (by nlinarith [hs.1, hs.2]) pos.le)
      (by rw [div_pow, div_eq_iff (by positivity)]; linear_combination -square)
    show _ = -s / _
    rw [im_φ' hk (mul_I_mem_quarter hs), average_congr hk
      (g := fun d => -(2 * s) / (1 + s ^ 2) ^ 2 * (d / (m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2))) fun d _ => ?_,
      integral_const_mul, companion, one_add_div pos.ne', show 1 + s ^ 2 + (1 - s ^ 2) = 2 by ring]
    · field_simp
    · rw [h, one_div, Complex.inv_im, normSq, ← div_div, ← mul_div_assoc]
      congr 1
      rw [Complex.add_im, Complex.ofReal_im, show (2 * (s * Complex.I) * d).im = 2 * s * d by simp]
      ring

/-- This value of `φ'` gives back `S = q + (1 - q²) φ'`. -/
theorem S_of_slit_value (s x : ℝ) :
    s * Complex.I + (1 - (s * Complex.I) ^ 2) * ⟨x / (1 + s ^ 2), -s / (1 + s ^ 2)⟩ = x := by
  have ne : 1 + s ^ 2 ≠ 0 := by positivity
  rw [show 1 - (s * Complex.I) ^ 2 = (1 + s ^ 2 : ℝ) by rw [mul_pow, Complex.I_sq]; push_cast; ring,
    Complex.ofReal_mul' (1 + s ^ 2)]
  apply Complex.ext <;> simp [mul_div_cancel₀ _ ne]

/-- The value of `m` on the slit. -/
theorem radical_on_slit (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc 0 σ) :
    radical (modulus σ) (s * Complex.I) = ((1 + s ^ 2) * √(modulus σ ^ 2 - (2 * s / (1 + s ^ 2)) ^ 2) : ℝ) := by
  have pos : 0 < 1 + s ^ 2 := by positivity
  have : (modulus σ * (1 + s ^ 2)) ^ 2 - (2 * s) ^ 2 =
      (1 + s ^ 2) ^ 2 * (modulus σ ^ 2 - (2 * s / (1 + s ^ 2)) ^ 2) := by
    field_simp
  rw [radical_slit hs.1 (le_modulus_mul hσ hs.2), this, sqrt_mul (sq_nonneg _), sqrt_sq pos.le]

/-- On the slit, `S` is real and lies between `0` and `b`. -/
theorem exists_φ'_on_slit (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Icc 0 σ) :
    ∃ x ∈ Icc 0 (1 - 2 * beta (modulus σ)), φ' (modulus σ) (s * Complex.I) = ⟨x / (1 + s ^ 2), -s / (1 + s ^ 2)⟩ := by
  have hk := modulus_mem hσ
  have mono := (strictMonoOn_S hk).monotoneOn
  refine ⟨_, ⟨?_, ?_⟩, φ'_on_slit hk ⟨hs.1, hs.2.trans hσ.2⟩ (radical_on_slit hσ hs)⟩
  · exact (S_zero _).ge.trans (mono (le_refl (0 : ℝ)) (sqrt_nonneg _) (sqrt_nonneg _))
  · exact (mono (sqrt_nonneg _) hk.1.le (sqrt_le_iff.2 ⟨hk.1.le, sub_le_self _ (sq_nonneg _)⟩)).trans (S_self hk).le

end DelsarteLimit.Construction
