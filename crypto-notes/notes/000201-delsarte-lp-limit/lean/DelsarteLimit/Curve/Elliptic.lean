import DelsarteLimit.Definitions
import DelsarteLimit.Curve.Mean
import Shared.LinearAlgebra.MeanValue

/-! # The distances `α` and `β` as means

The elliptic integrals `K` and `E` are `π / 2` times the means of `1 / Δ` and `Δ`. We rewrite `α` and `β` as means of
bounded functions, which are valid at modulus `1` too. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

/-- Legendre's `Δ(θ) = √(1 - k² sin² θ)`. -/
def Δ (k θ : ℝ) : ℝ := √(1 - k ^ 2 * sin θ ^ 2)

variable {k θ ν : ℝ}

@[fun_prop] theorem continuous_Δ {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => Δ (f x) (g x) := by
  unfold Δ; fun_prop

theorem Δ_nonneg (k θ : ℝ) : 0 ≤ Δ k θ := sqrt_nonneg _

theorem Δ_le_one (k θ : ℝ) : Δ k θ ≤ 1 := (sqrt_le_sqrt (sub_le_self _ (by positivity))).trans sqrt_one.le

theorem Δ_sq (hk : k ∈ Icc 0 1) (θ : ℝ) : Δ k θ ^ 2 = 1 - k ^ 2 * sin θ ^ 2 :=
  sq_sqrt (sub_nonneg.2 (mul_le_one₀ (pow_le_one₀ hk.1 hk.2) (sq_nonneg _) (sin_sq_le_one θ)))

theorem cos_le_Δ (hk : k ∈ Icc 0 1) (θ : ℝ) : cos θ ≤ Δ k θ := by
  refine (le_abs_self _).trans (abs_le_sqrt ?_)
  linarith [sin_sq_add_cos_sq θ, mul_le_of_le_one_left (sq_nonneg (sin θ)) (pow_le_one₀ hk.1 hk.2 : k ^ 2 ≤ 1)]

/-- `Δ` is at least the complementary modulus. -/
theorem sqrt_le_Δ (k θ : ℝ) : √(1 - k ^ 2) ≤ Δ k θ :=
  sqrt_le_sqrt (sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one θ)) 1)

theorem Δ_pos (hk : k ∈ Icc 0 1) (hθ : θ ∈ acute) : 0 < Δ k θ := (cos_pos_of_acute hθ).trans_le (cos_le_Δ hk θ)

theorem complementary_pos (hk : k ∈ Ico 0 1) : 0 < √(1 - k ^ 2) := sqrt_pos.2 (by nlinarith [hk.1, hk.2])

theorem Δ_pos_of_lt (hk : k ∈ Ico 0 1) (θ : ℝ) : 0 < Δ k θ := (complementary_pos hk).trans_le (sqrt_le_Δ k θ)

theorem Δ_one (hθ : θ ∈ acute) : Δ 1 θ = cos θ := by
  rw [Δ, one_pow, one_mul, ← cos_sq', sqrt_sq (cos_pos_of_acute hθ).le]

theorem hasDerivAt_Δ (h : 0 < Δ k θ) : HasDerivAt (fun θ => Δ k θ) (-(k ^ 2 * sin θ * cos θ) / Δ k θ) θ := by
  have := (sqrt_pos.1 h).ne'
  unfold Δ
  differentiate
  norm_num
  ring

theorem hasDerivAt_Δ_modulus (h : 0 < Δ k θ) : HasDerivAt (fun k => Δ k θ) (-(k * sin θ ^ 2) / Δ k θ) k := by
  have := (sqrt_pos.1 h).ne'
  unfold Δ
  differentiate
  norm_num
  ring

/-! Most of the means are taken against the density `cos² θ / Δ`, which lies between `0` and `cos θ`. -/

theorem density_pos (hk : k ∈ Icc 0 1) (hθ : θ ∈ acute) : 0 < cos θ ^ 2 / Δ k θ :=
  div_pos (pow_pos (cos_pos_of_acute hθ) 2) (Δ_pos hk hθ)

theorem density_le (hk : k ∈ Icc 0 1) (hθ : θ ∈ acute) : cos θ ^ 2 / Δ k θ ≤ cos θ := by
  rw [div_le_iff₀ (Δ_pos hk hθ), sq]
  exact mul_le_mul_of_nonneg_left (cos_le_Δ hk θ) (cos_pos_of_acute hθ).le

theorem norm_density_le (hk : k ∈ Icc 0 1) (hθ : θ ∈ acute) : ‖cos θ ^ 2 / Δ k θ‖ ≤ 1 :=
  (abs_of_pos (density_pos hk hθ)).trans_le ((density_le hk hθ).trans (cos_le_one θ))

theorem norm_density_div_le (hk : k ∈ Icc 0 1) (hν : 0 ≤ ν) (hθ : θ ∈ acute) :
    ‖cos θ ^ 2 / Δ k θ * (Δ k θ + ν)⁻¹‖ ≤ 1 := by
  have := Δ_pos hk hθ
  rw [norm_of_nonneg (by positivity)]
  exact mul_inv_le_one_of_le₀ (by linarith [density_le hk hθ, cos_le_Δ hk θ]) (by positivity)

theorem integrable_density (hk : k ∈ Icc 0 1) : Integrable (fun θ => cos θ ^ 2 / Δ k θ) angle :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_acute.mono fun _ => norm_density_le hk)

theorem integrable_density_mul (hk : k ∈ Icc 0 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ => cos θ ^ 2 / Δ k θ * f θ) angle :=
  (integrable_angle hf).bdd_mul (integrable_density hk).1 (ae_acute.mono fun _ => norm_density_le hk)

theorem integrable_density_div (hk : k ∈ Icc 0 1) (hν : 0 ≤ ν) :
    Integrable (fun θ => cos θ ^ 2 / Δ k θ * (Δ k θ + ν)⁻¹) angle :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_acute.mono fun _ => norm_density_div_le hk hν)

theorem integrable_Δ (k : ℝ) : Integrable (fun θ => Δ k θ) angle := integrable_angle (by fun_prop)

theorem integrable_div_Δ (hk : k ∈ Ico 0 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun θ => f θ / Δ k θ) angle :=
  integrable_angle (hf.div₀ (by fun_prop) fun θ => (Δ_pos_of_lt hk θ).ne')

theorem ellipticK_eq (k : ℝ) : ellipticK k = π / 2 * ∫ θ, 1 / Δ k θ ∂angle := by
  rw [mean_eq, ← inv_div π, mul_inv_cancel_left₀ pi_div_two_pos.ne']
  rfl

theorem ellipticE_eq (k : ℝ) : ellipticE k = π / 2 * ∫ θ, Δ k θ ∂angle := by
  rw [mean_eq, ← inv_div π, mul_inv_cancel_left₀ pi_div_two_pos.ne']
  rfl

theorem alpha_eq (k : ℝ) : alpha k = (1 - ∫ θ, Δ k θ ∂angle) / 2 := by
  rw [alpha, ellipticE_eq]
  field_simp

/-- The formula `b = k 𝔼[cos² θ / Δ]` for `b = 1 - 2 β`, from the proof of Lemma 13.2. -/
theorem beta_eq (hk : k ∈ Icc 0 1) : beta k = (1 - k * ∫ θ, cos θ ^ 2 / Δ k θ ∂angle) / 2 := by
  rcases hk.1.eq_or_lt with rfl | k0
  · simp [beta]
  have key : (1 - k ^ 2) * ∫ θ, 1 / Δ k θ ∂angle = ∫ θ, Δ k θ ∂angle - k ^ 2 * ∫ θ, cos θ ^ 2 / Δ k θ ∂angle := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_Δ k) ((integrable_density hk).const_mul _)]
    refine mean_congr fun θ hθ => ?_
    have := Δ_pos hk hθ
    field_simp
    rw [Δ_sq hk, cos_sq']
    ring
  rw [beta, ellipticK_eq, ellipticE_eq, mul_left_comm, key]
  field_simp
  ring

/-- `J = α` at the corner of the inner edge. The proof integrates by parts. -/
theorem alpha_eq_mean (hk : k ∈ Icc 0 1) : alpha k = k ^ 2 * (∫ θ, cos θ ^ 2 / Δ k θ * (Δ k θ + 1)⁻¹ ∂angle) / 2 := by
  have pos (θ : ℝ) : 0 < Δ k θ + 1 := by linarith [Δ_nonneg k θ]
  rw [← integral_const_mul, mean_eq_mean_of_hasDerivAt (g := fun θ => 1 - Δ k θ)
    (F := fun θ => k ^ 2 * sin θ * cos θ / (Δ k θ + 1)) ((integrable_density_div hk zero_le_one).const_mul _)
    (integrable_angle (by fun_prop)) (.div₀ (by fun_prop) (by fun_prop) fun θ => (pos θ).ne') (by simp) fun θ hθ => ?_]
  · simp [alpha_eq, integral_sub (integrable_const 1) (integrable_Δ k)]
  · have h0 := Δ_pos hk hθ
    have := hasDerivAt_Δ h0
    differentiate
    field_simp
    linear_combination (k ^ 2 * cos θ ^ 2 - Δ k θ * (Δ k θ + 1)) * Δ_sq hk θ

end DelsarteLimit
