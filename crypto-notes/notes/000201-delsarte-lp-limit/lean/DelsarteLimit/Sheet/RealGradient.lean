import DelsarteLimit.Sheet.Gradient
import DelsarteLimit.Sheet.Falling

/-! # The gradient on the real axis

On the real axis `φ'` is the positive function `realSlope`, which is `b = 1 - 2 β` at `0` and `α` at `1`. The
Cauchy–Schwarz inequality gives `φ'² < -φ''`, and this says that the point `t = φ' / (1 - q φ')` of the ring moves
strictly inwards as `q` goes from `0` to `1`. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

/-- The radical at a real point. -/
def M (k x : ℝ) : ℝ := √(4 * x ^ 2 + k ^ 2 * (1 - x ^ 2) ^ 2)

/-- The derivative of the radical at a real point. -/
def M' (k x : ℝ) : ℝ := (4 * x - 2 * k ^ 2 * x * (1 - x ^ 2)) / M k x

/-- `-φ''` at a real point. -/
def curvature (k x : ℝ) : ℝ := ∫ d, (M' k x + 2 * d) / (M k x + 2 * x * d) ^ 2 ∂law k

variable {k x d : ℝ}

/-! ## The radical -/

theorem M_sq (k x : ℝ) : M k x ^ 2 = 4 * x ^ 2 + k ^ 2 * (1 - x ^ 2) ^ 2 := sq_sqrt (by positivity)

theorem le_M (hk : k ∈ Ioc 0 1) (x : ℝ) : k ≤ M k x :=
  le_sqrt_of_sq_le (by
    linarith [mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1), sq_nonneg x,
      sq_nonneg (k * x ^ 2)])

theorem M_pos (hk : k ∈ Ioc 0 1) (x : ℝ) : 0 < M k x := hk.1.trans_le (le_M hk x)

theorem M_le (hk : k ∈ Ioc 0 1) (hx : x ∈ Icc 0 1) : M k x ≤ 2 := by
  have : M k x ≤ 1 + x ^ 2 := sqrt_le_iff.2 ⟨by positivity, by
    linarith [mul_le_of_le_one_left (sq_nonneg (1 - x ^ 2)) (pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1)]⟩
  linarith [(pow_le_one₀ hx.1 hx.2 : x ^ 2 ≤ 1)]

theorem M'_nonneg (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : 0 ≤ M' k x := by
  refine div_nonneg ?_ (M_pos hk x).le
  linarith [mul_le_of_le_one_left hx (pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1), mul_nonneg hx (sq_nonneg (k * x))]

theorem radical_eq_M (k x : ℝ) : radical k x = M k x := radical_ofReal k x

private theorem ofReal_M' (k x : ℝ) : (4 * (x : ℂ) - 2 * k ^ 2 * x * (1 - x ^ 2)) / radical k x = M' k x := by
  rw [M', radical_eq_M]
  push_cast
  rfl

theorem hasDerivAt_M (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : HasDerivAt (M k) (M' k x) x := by
  have := (hasDerivAt_radical hk (ofReal_mem_domain hk hx)).real_of_complex
  rw [ofReal_M'] at this
  simpa only [radical_eq_M, Complex.ofReal_re] using this

theorem M_add_pos (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) (hd : 0 ≤ d) : 0 < M k x + 2 * x * d := by
  have := M_pos hk x
  positivity

/-! ## `φ'` and its derivative -/

theorem realSlope_eq (k x : ℝ) : realSlope k x = ∫ d, 1 / (M k x + 2 * x * d) ∂law k := rfl

theorem φ'_ofReal (k x : ℝ) : φ' k x = realSlope k x := by
  rw [realSlope_eq, ← integral_complex_ofReal, φ', radical_eq_M]
  push_cast
  rfl

theorem hasDerivAt_φ'_ofReal (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : HasDerivAt (φ' k) (-curvature k x) x := by
  refine (hasDerivAt_φ' hk (ofReal_mem_domain hk hx)).congr_deriv ?_
  rw [φ'', ofReal_M', radical_eq_M, curvature, ← integral_complex_ofReal, ← integral_neg]
  push_cast [neg_div]
  rfl

theorem hasDerivAt_realSlope (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : HasDerivAt (realSlope k) (-curvature k x) x := by
  simpa only [φ'_ofReal, Complex.neg_re, Complex.ofReal_re] using (hasDerivAt_φ'_ofReal hk hx).real_of_complex

theorem integrable_real (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : Integrable (fun d => 1 / (M k x + 2 * x * d)) (law k) :=
  integrable_law hk (continuousOn_const.div₀ (by fun_prop) fun _ hd => (M_add_pos hk hx hd.1).ne')

theorem integrable_real_sq (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun d => f d / (M k x + 2 * x * d) ^ 2) (law k) :=
  integrable_law hk (hf.continuousOn.div₀ (by fun_prop) fun _ hd => (pow_pos (M_add_pos hk hx hd.1) 2).ne')

theorem realSlope_pos (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : 0 < realSlope k x :=
  average_pos hk (integrable_real hk hx) fun _ hd => one_div_pos.2 (M_add_pos hk hx hd.1.le)

theorem realSlope_at_zero (hk : k ∈ Ioc 0 1) : realSlope k 0 = 1 - 2 * beta k := by
  have := hk.1
  have : M k 0 = k := by simp [M, sqrt_sq hk.1.le]
  simp only [realSlope_eq, this, mul_zero, zero_mul, add_zero, average_const hk]
  field_simp

theorem realSlope_at_one (hk : k ∈ Ioc 0 1) : realSlope k 1 = alpha k := by
  have : M k 1 = 2 := Complex.ofReal_injective ((radical_eq_M k 1).symm.trans (radical_one k))
  rw [realSlope_eq, ← J_one hk, J, div_eq_inv_mul, ← integral_const_mul]
  exact average_congr hk fun d _ => by rw [this, ← mul_inv, one_div]; congr 1; ring

theorem curvature_zero (hk : k ∈ Ioc 0 1) : curvature k 0 = 1 := by
  have := hk.1
  have : M k 0 = k := by simp [M, sqrt_sq hk.1.le]
  rw [curvature, average_congr hk (g := fun d => 2 / k ^ 2 * d) fun d _ => by simp [M', this]; ring,
    integral_const_mul, average_id hk]
  field_simp

/-- The map `q ↦ t` has negative derivative. In fact `2 φ'² ≤ -φ''`. -/
theorem sq_lt_curvature (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) : realSlope k x ^ 2 < curvature k x := by
  have : 2 * ‖realSlope k x‖ ^ 2 ≤ curvature k x :=
    norm_average_sq_le (u := fun d => 1 / (M k x + 2 * x * d)) hk (integrable_real_sq hk hx (by fun_prop)) zero_le_two
      fun d _ => by
        rw [norm_eq_abs, sq_abs, div_pow, one_pow, mul_one_div]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (M'_nonneg hk hx)) (sq_nonneg _)
  rw [norm_eq_abs, sq_abs] at this
  linarith [pow_pos (realSlope_pos hk hx) 2]

end DelsarteLimit.Construction
