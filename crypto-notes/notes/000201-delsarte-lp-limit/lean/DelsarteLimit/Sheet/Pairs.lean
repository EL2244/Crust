import DelsarteLimit.Sheet.Primitive
import DelsarteLimit.Sheet.Position
import DelsarteLimit.Sheet.Regular

/-! # The two pairs of functions

Up to a bounded factor, the paper's test function `Φ` is the `N`th power of `(1 - J) e^φ`. Multiplying `(1, t)` and
`(1 + t, 1 - t)` by this function gives the pairs `(P₀, P₁)` of the inner and the outer edge. We scale them so that
`|P₀| + |P₁| = 1` on the edge. Since `(1 - J) t = φ'`, no division is involved. -/

noncomputable section

open Set

namespace DelsarteLimit.Construction

/-- `1 - J` times `1`, or times `1 + t`. -/
def F₀ (k : ℝ) : Edge → ℂ → ℂ
  | .inner, q => 1 - q * φ' k q
  | .outer, q => 1 + (1 - q) * φ' k q

/-- `1 - J` times `t`, or times `1 - t`. -/
def F₁ (k : ℝ) : Edge → ℂ → ℂ
  | .inner, q => φ' k q
  | .outer, q => 1 - (1 + q) * φ' k q

/-- The constant that scales a pair. -/
def scale (k : ℝ) : Edge → ℝ
  | .inner => (2 : ℝ) ^ (-rate k)
  | .outer => 1 / 2

/-- The first function of the pair. -/
def P₀ (k : ℝ) (e : Edge) (q : ℂ) : ℂ := scale k e * Complex.exp (φ k q) * F₀ k e q

/-- The second function of the pair. -/
def P₁ (k : ℝ) (e : Edge) (q : ℂ) : ℂ := scale k e * Complex.exp (φ k q) * F₁ k e q

/-- The rate of each side. -/
def sideRate (k : ℝ) : Edge → ℝ
  | .inner => 1 - rate k
  | .outer => rate k

/-- The limiting distance of each side. -/
def sideDist (k : ℝ) : Edge → ℝ
  | .inner => alpha k
  | .outer => beta k

/-- The logarithmic derivative of `t`, or of `z`, on the real axis. -/
def slope (k : ℝ) : Edge → ℝ → ℝ
  | .inner, x => -(curvature k x - realSlope k x ^ 2) / ((1 - x * realSlope k x) * realSlope k x)
  | .outer, x =>
    2 * (curvature k x - realSlope k x ^ 2) / ((1 + (1 - x) * realSlope k x) * (1 - (1 + x) * realSlope k x))

variable {k σ x : ℝ} {q : ℂ}

theorem scale_pos (k : ℝ) : ∀ e, 0 < scale k e
  | .inner => Real.rpow_pos_of_pos two_pos _
  | .outer => one_half_pos

/-! ## Regularity -/

theorem regular_φ' (hk : k ∈ Ioc 0 1) : Regular (k / 4) (φ' k) :=
  ⟨continuousOn_φ' hk, (differentiableOn_φ' hk).mono (extendedHalfDisc_subset_domain hk),
    fun x _ => by rw [φ'_ofReal, Complex.ofReal_im]⟩

theorem regular_φ (hk : k ∈ Ioc 0 1) : Regular (k / 4) (φ k) :=
  ⟨continuousOn_φ hk,
    fun _ h => (hasDerivAt_φ hk (extendedHalfDisc_subset_domain hk h)).differentiableAt.differentiableWithinAt,
    fun x _ => φ_ofReal_im hk x⟩

theorem regular_P₀ (hk : k ∈ Ioc 0 1) (e : Edge) : Regular (k / 4) (P₀ k e) := by
  refine ((regular_φ hk).exp.const_mul _).mul ?_
  cases e
  · exact (regular_const 1).sub (regular_id.mul (regular_φ' hk))
  · exact (regular_const 1).add (((regular_const 1).sub regular_id).mul (regular_φ' hk))

theorem regular_P₁ (hk : k ∈ Ioc 0 1) (e : Edge) : Regular (k / 4) (P₁ k e) := by
  refine ((regular_φ hk).exp.const_mul _).mul ?_
  cases e
  · exact regular_φ' hk
  · exact (regular_const 1).sub (((regular_const 1).add regular_id).mul (regular_φ' hk))

/-! ## The MacWilliams substitution -/

private theorem inner_scale (k : ℝ) :
    ((2 : ℝ) ^ (-(1 - rate k)) : ℝ) * (((2 : ℝ) ^ (-rate k) : ℝ) : ℂ) = (1 / 2 : ℝ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos, show -(1 - rate k) + -rate k = -1 by ring, Real.rpow_neg_one,
    one_div]

theorem P₀_other (k : ℝ) (e : Edge) (q : ℂ) :
    P₀ k e.other q = ((2 : ℝ) ^ (-sideRate k e) : ℝ) * (P₀ k e q + P₁ k e q) := by
  cases e <;> simp only [Edge.other, P₀, P₁, F₀, F₁, scale, sideRate]
  · rw [← inner_scale k]; ring
  · push_cast; ring

theorem P₁_other (k : ℝ) (e : Edge) (q : ℂ) :
    P₁ k e.other q = ((2 : ℝ) ^ (-sideRate k e) : ℝ) * (P₀ k e q - P₁ k e q) := by
  cases e <;> simp only [Edge.other, P₀, P₁, F₀, F₁, scale, sideRate]
  · rw [← inner_scale k]; ring
  · push_cast; ring

/-! ## Sizes -/

theorem P₁_ne_zero (hk : k ∈ Ioc 0 1) (e : Edge) (hq : q ∈ quarter) : P₁ k e q ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (scale_pos k e).ne') (Complex.exp_ne_zero _)) ?_
  cases e
  exacts [φ'_ne_zero hk hq, one_sub_one_add_mul_φ'_ne_zero hk hq]

theorem norm_P₁_le (hσ : σ ∈ Ioc 0 1) (e : Edge) (hq : q ∈ quarter) : ‖P₁ (modulus σ) e q‖ ≤ ‖P₀ (modulus σ) e q‖ := by
  rw [P₀, P₁, norm_mul _ (F₀ ..), norm_mul _ (F₁ ..)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  cases e
  exacts [norm_t_le hσ hq, norm_z_le (modulus_mem hσ) hq]

/-! ## On the real axis -/

theorem P₁_pos (hk : k ∈ Ioc 0 1) (e : Edge) (hx : x ∈ Icc 0 1) : 0 < (P₁ k e x).re := by
  have real : φ k x = (φ k x).re := Complex.ext rfl (φ_ofReal_im hk x)
  rw [P₁, real, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  refine mul_pos (mul_pos (scale_pos k e) (Real.exp_pos _)) ?_
  cases e
  · simpa [F₁, φ'_ofReal] using realSlope_pos hk hx.1
  · simpa [F₁, φ'_ofReal] using one_add_mul_realSlope_lt hk hx

/-- All four functions `F₀`, `F₁` are positive on the real axis. -/
private theorem factors_pos (hk : k ∈ Ioc 0 1) (hx : x ∈ Icc 0 1) :
    0 < 1 - x * realSlope k x ∧ 0 < realSlope k x ∧
      0 < 1 + (1 - x) * realSlope k x ∧ 0 < 1 - (1 + x) * realSlope k x := by
  have := realSlope_pos hk hx.1
  have := one_add_mul_realSlope_lt hk hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The ratio `P₁ / P₀` decreases towards its own edge. -/
theorem dir_mul_slope_neg (hk : k ∈ Ioc 0 1) (e : Edge) (hx : x ∈ Icc 0 1) : e.dir * slope k e x < 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := factors_pos hk hx
  have pos := sub_pos.2 (sq_lt_curvature hk hx.1)
  cases e
  · exact mul_neg_of_pos_of_neg one_pos (div_neg_of_neg_of_pos (neg_neg_of_pos pos) (mul_pos h₁ h₂))
  · exact mul_neg_of_neg_of_pos neg_one_lt_zero (div_pos (mul_pos two_pos pos) (mul_pos h₃ h₄))

/-- The logarithmic derivative of `c e^φ F` is `φ' + F' / F`. This form of it clears the denominators. -/
private theorem hasDerivAt_pair (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) {F : ℂ → ℂ} {F' c : ℂ} {w n D : ℝ}
    (pos : 0 < D) (hF : HasDerivAt F F' x) (h : (F' + realSlope k x * F x) * D = w * n * F x) :
    HasDerivAt (fun q => c * Complex.exp (φ k q) * F q)
      ((w * (n / D) : ℝ) * (c * Complex.exp (φ k x) * F x)) x := by
  refine (((hasDerivAt_φ hk (ofReal_mem_domain hk hx)).cexp.const_mul c).mul hF).congr_deriv ?_
  rw [← eq_div_iff (Complex.ofReal_ne_zero.2 pos.ne')] at h
  rw [φ'_ofReal]
  push_cast
  linear_combination c * Complex.exp (φ k x) * h

/-- The logarithmic derivatives of `P₀` and `P₁` are in the ratio `-w : 1 - w`, where `w` is the saddle weight. So the
monomial of relative weight `w` has a critical point at `x`. -/
theorem hasDerivAt_P₀ (hk : k ∈ Ioc 0 1) (e : Edge) (hx : x ∈ Icc 0 1) :
    HasDerivAt (P₀ k e) ((-saddleWeight k e x * slope k e x : ℝ) * P₀ k e x) x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := factors_pos hk hx
  have deriv := hasDerivAt_φ'_ofReal hk hx.1
  cases e <;> rw [slope]
  · refine hasDerivAt_pair hk hx.1 (F := F₀ k .inner) (mul_pos h₁ h₂)
      (((hasDerivAt_id' _).mul deriv).const_sub 1) ?_
    simp only [F₀, φ'_ofReal, saddleWeight]
    push_cast
    ring
  · refine hasDerivAt_pair hk hx.1 (F := F₀ k .outer) (mul_pos h₃ h₄)
      ((((hasDerivAt_id' _).const_sub 1).mul deriv).const_add 1) ?_
    simp only [F₀, φ'_ofReal, saddleWeight]
    push_cast
    ring

theorem hasDerivAt_P₁ (hk : k ∈ Ioc 0 1) (e : Edge) (hx : x ∈ Icc 0 1) :
    HasDerivAt (P₁ k e) (((1 - saddleWeight k e x) * slope k e x : ℝ) * P₁ k e x) x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := factors_pos hk hx
  have deriv := hasDerivAt_φ'_ofReal hk hx.1
  cases e <;> rw [slope]
  · refine hasDerivAt_pair hk hx.1 (F := F₁ k .inner) (mul_pos h₁ h₂) deriv ?_
    simp only [F₁, φ'_ofReal, saddleWeight]
    push_cast
    ring
  · refine hasDerivAt_pair hk hx.1 (F := F₁ k .outer) (mul_pos h₃ h₄)
      ((((hasDerivAt_id' _).const_add 1).mul deriv).const_sub 1) ?_
    simp only [F₁, φ'_ofReal, saddleWeight]
    push_cast
    ring

end DelsarteLimit.Construction
