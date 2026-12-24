import DelsarteLimit.Sheet.TwoIntegrals

/-! # The functions `J` and `S` where they are real (Section 8.1)

Recall the paper's variables `p = 2 q / (1 - q²)` and `m = √(p² + k²)`. We regard `J` as a function of `ν = m / p`,
which is real on the real axis, the circle and the cut. We regard `S` as a function of `m`, which is real on the real
axis and the slit. Then `J` decreases and `S` increases. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

/-- The paper's `J`, as a function of `ν = 1 / μ`. -/
def J (k ν : ℝ) : ℝ := (∫ d, (d + ν)⁻¹ ∂law k) / 2

/-- The paper's `S`, as a function of `m`. This is (8.1) integrated by parts. -/
def S (k m : ℝ) : ℝ := ∫ d, m / (m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2) ∂law k

variable {k c m ν : ℝ}

/-! ## The denominator of `S` -/

private theorem denominator_eq (hk : k ∈ Ioc 0 1) (m θ : ℝ) :
    m ^ 2 + (k ^ 2 - m ^ 2) * Δ k θ ^ 2 = k ^ 2 * (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2) := by
  rw [Δ_sq (Ioc_subset_Icc_self hk)]
  ring

private theorem denominator_pos (hk : k ∈ Ioc 0 1) (hm : 0 < m) {d : ℝ} (hd : d ∈ Icc 0 1) :
    0 < m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2 := by
  rcases hd.1.eq_or_lt with rfl | pos
  · linarith [pow_pos hm 2]
  · linarith [pow_pos (mul_pos hk.1 pos) 2, mul_le_of_le_one_right (sq_nonneg m) (pow_le_one₀ hd.1 hd.2 : d ^ 2 ≤ 1)]

theorem S_eq_mean (hk : k ∈ Ioc 0 1) (m : ℝ) :
    S k m = ∫ θ, cos θ ^ 2 / Δ k θ * (m / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2)) ∂angle := by
  rw [S, integral_law k (by fun_prop), ← integral_const_mul]
  refine mean_congr fun θ _ => ?_
  have := hk.1
  rw [denominator_eq hk]
  simp only [div_eq_mul_inv, mul_inv]
  generalize (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2)⁻¹ = u, (Δ k θ)⁻¹ = v
  field_simp

/-- Replace the numerator `m` in the integrand of `S` by `d`, and the average becomes elementary. Since `2 J` is `p S`
minus `p²` times this average, with `c = √(1 + p²)`, this is the relation (8.4). -/
theorem average_companion (hk : k ∈ Ioc 0 1) (hc : 0 ≤ c) (h : c ^ 2 = 1 - k ^ 2 + m ^ 2) :
    ∫ d, d / (m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2) ∂law k = 1 / (1 + c) := by
  rw [← mean_cos_sq_div hc, integral_law k (by fun_prop), ← integral_const_mul]
  refine mean_congr fun θ hθ => ?_
  have := hk.1
  have := Δ_pos (Ioc_subset_Icc_self hk) hθ
  have := cos_pos_of_acute hθ
  have e : 1 + (m ^ 2 - k ^ 2) * sin θ ^ 2 = cos θ ^ 2 + c ^ 2 * sin θ ^ 2 := by rw [h, cos_sq']; ring
  rw [denominator_eq hk, e]
  field_simp

/-! ## The function `J` -/

theorem J_pos (hk : k ∈ Ioc 0 1) (hν : 0 ≤ ν) : 0 < J k ν := half_pos (average_inv_add_mem hk hν).1

theorem J_le_half (hk : k ∈ Ioc 0 1) (hν : 0 ≤ ν) : J k ν ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (average_inv_add_mem hk hν).2 zero_le_two

theorem strictAntiOn_J (hk : k ∈ Ioc 0 1) : StrictAntiOn (J k) (Ici 0) := fun ν (hν : 0 ≤ ν) ν' hν' lt =>
  have := neZero_law hk
  div_lt_div_of_pos_right (integral_lt_integral_of_ae_lt (integrable_inv_add hk hν') (integrable_inv_add hk hν)
    ((ae_law hk).mono fun d hd => inv_strictAnti₀ (by linarith [hd.1]) (by linarith))) two_pos

/-- The value at the corner of the inner edge. -/
theorem J_one (hk : k ∈ Ioc 0 1) : J k 1 = alpha k := by
  rw [alpha_eq_mean (Ioc_subset_Icc_self hk), J, integral_law k (by fun_prop)]

/-- The value at the top of the inner edge. -/
theorem J_complementary (k : ℝ) : J k √(1 - k ^ 2) = topWeight k := rfl

/-- The value at the tip of the slit, which is the largest one. Here `c` is the complementary modulus. -/
theorem J_zero (hk : k ∈ Ioc 0 1) (hc : 0 ≤ c) (h : c ^ 2 = 1 - k ^ 2) : J k 0 = (1 - c) / 2 := by
  have := hk.1
  rw [J, average_congr hk (g := fun d => k ^ 2 * (d / (0 ^ 2 + (k ^ 2 - 0 ^ 2) * d ^ 2))) fun d hd => ?_,
    integral_const_mul, average_companion hk hc (by rw [h]; ring)]
  · field_simp
    linarith
  · have := hd.1
    norm_num
    field_simp

theorem J_le (hk : k ∈ Ioc 0 1) (hν : 0 ≤ ν) (hc : 0 ≤ c) (h : c ^ 2 = 1 - k ^ 2) : J k ν ≤ (1 - c) / 2 :=
  J_zero hk hc h ▸ (strictAntiOn_J hk).antitoneOn (le_refl (0 : ℝ)) hν hν

/-! ## The function `S` -/

/-- The value at the top of the outer edge. -/
theorem S_zero (k : ℝ) : S k 0 = 0 := by simp [S]

/-- The value at the corner of the outer edge, which is the paper's `b`. -/
theorem S_self (hk : k ∈ Ioc 0 1) : S k k = 1 - 2 * beta k := by
  have := hk.1
  simp only [S, sub_self, zero_mul, add_zero, average_const hk]
  field_simp

/-- An elementary lower bound, from `Δ ≤ 1`. -/
theorem le_S (hk : k ∈ Ioc 0 1) (hm : 0 ≤ m) (hc : 0 ≤ c) (h : c ^ 2 = 1 - k ^ 2 + m ^ 2) : m / (1 + c) ≤ S k m := by
  rcases hm.eq_or_lt with rfl | pos
  · simp [S_zero]
  have cont : Continuous fun θ => m / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2) :=
    continuous_const.div₀ (by fun_prop) fun θ => (one_add_mul_sin_sq_pos hk pos θ).ne'
  have hk' := Ioc_subset_Icc_self hk
  rw [S_eq_mean hk]
  calc m / (1 + c) = ∫ θ, cos θ ^ 2 * (m / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2)) ∂angle := by
        rw [← mul_one_div, ← mean_cos_sq_div hc, ← integral_const_mul]
        refine mean_congr fun θ _ => ?_
        rw [show cos θ ^ 2 + c ^ 2 * sin θ ^ 2 = 1 + (m ^ 2 - k ^ 2) * sin θ ^ 2 by rw [h, cos_sq']; ring]
        ring
    _ ≤ _ := integral_mono_ae (integrable_angle (.fun_mul (by fun_prop) cont)) (integrable_density_mul hk' cont) <|
        ae_acute.mono fun θ hθ => mul_le_mul_of_nonneg_right (le_div_self (sq_nonneg _) (Δ_pos hk' hθ) (Δ_le_one k θ))
          (div_nonneg hm (one_add_mul_sin_sq_pos hk pos θ).le)

theorem S_pos (hk : k ∈ Ioc 0 1) (hm : 0 < m) : 0 < S k m :=
  lt_of_lt_of_le (by positivity) (le_S hk hm.le (sqrt_nonneg _) (sq_sqrt (by nlinarith [hk.1, hk.2])))

/-- The derivative of `S` is the mean of a positive function. -/
theorem hasDerivAt_S (hk : k ∈ Ioc 0 1) (hm : 0 < m) :
    HasDerivAt (S k) (∫ θ, sin θ ^ 2 * Δ k θ / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2) ∂angle) m := by
  have := isFiniteMeasure_law hk
  refine (hasDerivAt_integral_of_continuous (F := fun y d : ℝ => y / (y ^ 2 + (k ^ 2 - y ^ 2) * d ^ 2))
    (F' := fun y d => ((k ^ 2 + y ^ 2) * d ^ 2 - y ^ 2) / (y ^ 2 + (k ^ 2 - y ^ 2) * d ^ 2) ^ 2)
    isCompact_Icc (Ioi_mem_nhds hm)
    (fun y hy => integrable_law hk (continuousOn_const.div₀ (by fun_prop) fun _ hd => (denominator_pos hk hy hd).ne'))
    ((ae_law hk).mono fun d hd => ⟨Ioc_subset_Icc_self hd, fun y hy => ?_⟩) fun y hy d hd => ?_).congr_deriv ?_
  · have := denominator_pos hk hy (Ioc_subset_Icc_self hd)
    differentiate
    congr 1
    ring
  · have := denominator_pos hk hy hd
    fun_prop (disch := positivity)
  · rw [← mean_by_parts hk hm, integral_law k (by fun_prop), ← integral_const_mul]
    refine mean_congr fun θ _ => ?_
    have := hk.1
    rw [denominator_eq hk, Δ_sq (Ioc_subset_Icc_self hk)]
    generalize 1 + (m ^ 2 - k ^ 2) * sin θ ^ 2 = W
    field_simp
    ring

/-- A lower bound on the derivative, which will make the maximum of the outer saddle weight nondegenerate. -/
theorem exists_le_deriv_S (hk : k ∈ Ioc 0 1) : ∃ c > 0, ∀ m > 0, ∃ d, HasDerivAt (S k) d m ∧ c / (1 + m ^ 2) ≤ d := by
  have int : Integrable (fun θ => sin θ ^ 2 * Δ k θ) angle := integrable_angle (by fun_prop)
  refine ⟨_, integral_pos_of_ae_pos int (ae_acute.mono fun θ hθ =>
    mul_pos (pow_pos (sin_pos_of_acute hθ) 2) (Δ_pos (Ioc_subset_Icc_self hk) hθ)),
    fun m hm => ⟨_, hasDerivAt_S hk hm, ?_⟩⟩
  have pos := one_add_mul_sin_sq_pos hk hm
  rw [← integral_div]
  refine integral_mono (int.div_const _) (integrable_angle (.div₀ (by fun_prop) (by fun_prop) fun θ => (pos θ).ne'))
    fun θ => ?_
  refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (Δ_nonneg k θ)) (pos θ) ?_
  nlinarith [mul_le_of_le_one_right (sq_nonneg m) (sin_sq_le_one θ), sq_nonneg (k * sin θ)]

theorem strictMonoOn_S (hk : k ∈ Ioc 0 1) : StrictMonoOn (S k) (Ici 0) := by
  intro m (hm : 0 ≤ m) m' _ lt
  rcases hm.eq_or_lt with rfl | pos
  · rw [S_zero]
    exact S_pos hk lt
  obtain ⟨c, hc, deriv⟩ := exists_le_deriv_S hk
  choose! d hd le using deriv
  exact lt_of_hasDerivAt_pos lt (fun x hx => hd x (pos.trans_le hx.1)) fun x hx =>
    lt_of_lt_of_le (by positivity) (le x (pos.trans hx.1))

end DelsarteLimit.Construction
