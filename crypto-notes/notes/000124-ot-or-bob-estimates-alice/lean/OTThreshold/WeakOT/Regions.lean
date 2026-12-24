import Mathlib

/-! # The size of the two regions of Theorem 14.1 (Section 14.3)

Part (i) covers the earlier sufficient conditions that the paper lists. By volume, each part covers a third of the
parameters that are beyond plain communication. -/

noncomputable section
namespace OTThreshold.Regions
open MeasureTheory Set

variable {p q ε : ℝ}

/-! ## Earlier conditions -/

/-- The first inequality of equation 14.2, squared. It is a case of Cauchy–Schwarz. -/
theorem sq_bound_le (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q < 1) :
    (√(q * (1 - p)) + √(p * (1 - q))) ^ 2 ≤ (p + q) * (2 - (p + q)) := by
  have cauchy : (√q * √(1 - p) + √p * √(1 - q)) ^ 2 ≤ (√p ^ 2 + √q ^ 2) * (√(1 - p) ^ 2 + √(1 - q) ^ 2) := by
    linarith [sq_nonneg (√q * √(1 - q) - √p * √(1 - p))]
  rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at cauchy
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq]
  linarith

/-- Theorem 14.1 (i) applies whenever `p + q + 2ε < 2 - √2`. -/
theorem amplifiable_of_sum_lt (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q < 1) (lt : p + q + 2 * ε < 2 - √2) :
    √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε := by
  suffices √(q * (1 - p)) + √(p * (1 - q)) ≤ p + q + √2 - 1 by linarith
  refine le_of_sq_le_sq ((sq_bound_le hp hq sum).trans ?_) (by linarith [Real.one_lt_sqrt_two])
  linarith [sq_nonneg (2 * (p + q - 1) + √2), Real.sq_sqrt zero_le_two]

/-- It covers each of the six sufficient conditions of Damgård, Kilian and Salvail and of Wullschleger. -/
theorem amplifiable_of_earlier (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 ≤ ε) (half : ε ≤ 1 / 2)
    (earlier : p + q + 2 * ε ≤ 0.24 ∨ 49 * (p + q) < (1 - 2 * ε) ^ 2 ∨ 22 * q + 44 * ε < 1 - p ∨ 22 * p + 44 * ε < 1 - q ∨
      (ε = 0 ∧ p + q < 1) ∨ (p * q = 0 ∧ p + q < (1 - 2 * ε) ^ 2)) :
    p + q < 1 ∧ √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε := by
  have square : (1 - 2 * ε) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have sum : p + q < 1 := by rcases earlier with h | h | h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  have of_square (lt : (p + q) * (2 - (p + q)) < (1 - 2 * ε) ^ 2) :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) ((sq_bound_le hp hq sum).trans_lt lt)
  have lopsided {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 22 * q + 44 * ε < 1 - p) :
      √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε := by
    have small : √(q * (1 - p)) ≤ q + (1 - p) / 4 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg (q - (1 - p) / 4)]⟩
    have large : √(p * (1 - q)) ≤ 1 - (1 - p) / 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg (1 - p), mul_nonneg hp hq]⟩
    linarith
  refine ⟨sum, ?_⟩
  rcases earlier with h | h | h | h | ⟨rfl, -⟩ | ⟨zero, h⟩
  · exact amplifiable_of_sum_lt hp hq sum (by linarith [Real.sqrt_two_lt_three_halves])
  · exact of_square (by linarith [sq_nonneg (p + q)])
  · exact lopsided hp hq h
  · exact (add_comm ..).trans_lt (lopsided hq hp h)
  · exact of_square (by linarith [pow_pos (sub_pos.2 sum) 2])
  · refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rcases mul_eq_zero.1 zero with rfl | rfl <;> simpa [hp, hq] using h

/-! ## Integrals over the pairs of advantages -/

def triangle : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 < 1}

theorem measurableSet_triangle : MeasurableSet triangle := measurableSet_setOfPred.2 (by fun_prop)

theorem integrableOn_triangle {f : ℝ × ℝ → ℝ} (hf : Continuous f := by fun_prop) : IntegrableOn f triangle :=
  (hf.integrableOn_Icc (a := (0, 0)) (b := (1, 1))).mono_set fun ⟨p, q⟩ ⟨hp, hq, sum⟩ =>
    ⟨⟨hp, hq⟩, Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩⟩

theorem integral_swap (f : ℝ × ℝ → ℝ) : ∫ x in triangle, f (x.2, x.1) = ∫ x in triangle, f x := by
  have symmetric : Prod.swap ⁻¹' triangle = triangle := by ext; simp [triangle, add_comm, and_left_comm]
  have swapped := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding f triangle
  rwa [symmetric] at swapped

theorem integral_triangle {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ x in triangle, f x = ∫ p in Ico 0 1, ∫ q in Ico 0 (1 - p), f (p, q) := by
  rw [← integral_indicator measurableSet_triangle, ← integral_indicator measurableSet_Ico]
  refine (integral_prod _ ((integrableOn_triangle hf).integrable_indicator measurableSet_triangle)).trans ?_
  congr with p
  by_cases hp : p ∈ Ico 0 1
  · rw [indicator_of_mem hp, ← integral_indicator measurableSet_Ico]
    simp [indicator_apply, triangle, hp.1, lt_sub_iff_add_lt']
  · have outside (q : ℝ) : (p, q) ∉ triangle := fun ⟨nonneg, hq, sum⟩ => hp ⟨nonneg, by linarith⟩
    simp only [indicator_of_notMem hp, indicator_of_notMem (outside _), integral_zero]

theorem integral_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in triangle, x.2 ^ a * (1 - x.1) ^ b = 1 / (a + 1 + b + 1) / (a + 1) := by
  have power {a t : ℝ} (ha : 0 ≤ a) : ∫ q in 0..t, q ^ a = t ^ (a + 1) / (a + 1) := by
    rw [integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity), sub_zero]
  have inner : ∀ p ∈ Ico (0 : ℝ) 1, ∫ q in Ico 0 (1 - p), q ^ a * (1 - p) ^ b = (1 - p) ^ (a + 1 + b) / (a + 1) := by
    intro p hp
    have pos := sub_pos.2 hp.2
    rw [integral_mul_const, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le pos.le, power ha,
      div_mul_eq_mul_div, ← Real.rpow_add pos]
  rw [integral_triangle (by fun_prop (disch := assumption)), setIntegral_congr_fun measurableSet_Ico inner, integral_div,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left fun t : ℝ => t ^ (a + 1 + b), sub_self, sub_zero, power (by positivity),
    Real.one_rpow]

theorem integral_one : ∫ _ in triangle, (1 : ℝ) = 1 / 2 := by
  have := integral_powers le_rfl le_rfl
  norm_num at this ⊢
  exact this

theorem integral_snd : ∫ x in triangle, x.2 = 1 / 6 := by
  have := integral_powers zero_le_one le_rfl
  norm_num at this
  exact this

theorem integral_fst : ∫ x in triangle, x.1 = 1 / 6 := (integral_swap (·.2)).trans integral_snd

theorem integral_sqrt : ∫ x in triangle, √(x.2 * (1 - x.1)) = 2 / 9 := by
  refine (setIntegral_congr_fun measurableSet_triangle fun x hx => ?_).trans
    ((integral_powers one_half_pos.le one_half_pos.le).trans (by norm_num))
  simp only [← Real.sqrt_eq_rpow, Real.sqrt_mul hx.2.1]

/-! ## Volumes -/

/-- The volume of the set of all `(p, q, ε)` that are beyond plain communication and have the property `P`. -/
def size (P : ℝ → ℝ → ℝ → Prop) : ℝ :=
  volume.real {((p, q), ε) : (ℝ × ℝ) × ℝ | 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ ε ∧ p + q + 2 * ε < 1 ∧ P p q ε}

/-- A region in which `1 - 2ε` lies between two functions of `(p, q)`. -/
theorem size_eq {P : ℝ → ℝ → ℝ → Prop} (low high : ℝ × ℝ → ℝ)
    (between : ∀ p q, 0 ≤ p → 0 ≤ q → p + q < 1 → low (p, q) ≤ high (p, q) ∧
      ∀ ε, 0 ≤ ε ∧ p + q + 2 * ε < 1 ∧ P p q ε ↔ low (p, q) < 1 - 2 * ε ∧ 1 - 2 * ε ≤ high (p, q))
    (hl : Continuous low := by fun_prop) (hh : Continuous high := by fun_prop) :
    size P = ((∫ x in triangle, high x) - ∫ x in triangle, low x) / 2 := by
  let region := {y : (ℝ × ℝ) × ℝ | y.1 ∈ triangle ∧ y.2 ∈ Ico ((1 - high y.1) / 2) ((1 - low y.1) / 2)}
  have measurable : MeasurableSet region := measurableSet_region_between_co (f := fun x => (1 - high x) / 2)
    (g := fun x => (1 - low x) / 2) (by fun_prop) (by fun_prop) measurableSet_triangle
  have slices (x : ℝ × ℝ) :
      volume (Prod.mk x ⁻¹' region) = triangle.indicator (fun x => ENNReal.ofReal ((high x - low x) / 2)) x := by
    by_cases inside : x ∈ triangle
    · rw [show Prod.mk x ⁻¹' region = Ico ((1 - high x) / 2) ((1 - low x) / 2) from Set.ext fun _ => and_iff_right inside,
        Real.volume_Ico, indicator_of_mem inside, ← sub_div, sub_sub_sub_cancel_left]
    · simp [region, inside]
  calc size P = volume.real region := congrArg volume.real <| Set.ext fun ⟨⟨p, q⟩, ε⟩ => by
        have same := fun hp hq sum => (between p q hp hq sum).2 ε
        simp only [region, triangle, mem_ofPred_eq, mem_Ico]
        clear * - same
        grind
    _ = ∫ x in triangle, (high x - low x) / 2 := by
        rw [Measure.real, Measure.volume_eq_prod, Measure.prod_apply measurable, lintegral_congr slices,
          lintegral_indicator measurableSet_triangle, integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
        exact ae_restrict_of_forall_mem measurableSet_triangle fun x ⟨hp, hq, sum⟩ =>
          div_nonneg (sub_nonneg.2 (between _ _ hp hq sum).1) zero_le_two
    _ = _ := by rw [integral_div, integral_sub (integrableOn_triangle hh) (integrableOn_triangle hl)]

/-- The bound of part (ii) lies above that of plain communication, and the bound of part (i) between it and `1`. -/
theorem bounds_in_order (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q < 1) :
    q ≤ √(q * (1 - p)) ∧ p ≤ √(p * (1 - q)) ∧ √(q * (1 - p)) + √(p * (1 - q)) ≤ 1 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
    le_of_sq_le_sq (by linarith [sq_bound_le hp hq sum, sq_nonneg (p + q - 1)]) zero_le_one⟩

/-- **Each part of Theorem 14.1 covers a third of the parameters with `p + q + 2ε < 1`.** -/
theorem one_third_each : size (fun _ _ _ => True) = 1 / 12 ∧
    size (fun p q ε => √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε) = 1 / 36 ∧
    size (fun p q ε => 1 - 2 * ε ≤ √(q * (1 - p)) + p) = 1 / 36 := by
  have add (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :=
    integral_add (integrableOn_triangle hf) (integrableOn_triangle hg)
  rw [size_eq (fun x => x.1 + x.2) (fun _ => 1) ?_,
    size_eq (fun x => √(x.2 * (1 - x.1)) + √(x.1 * (1 - x.2))) (fun _ => 1) ?_,
    size_eq (fun x => x.1 + x.2) (fun x => √(x.2 * (1 - x.1)) + x.1) ?_]
  · simp (disch := fun_prop) only [add, integral_one, integral_fst, integral_snd, integral_sqrt,
      (integral_swap _).trans integral_sqrt]
    norm_num
  all_goals
    intro p q hp hq sum
    have := bounds_in_order hp hq sum
    clear add
    grind

end OTThreshold.Regions
