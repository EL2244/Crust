import Bisection.Rule.Smoothing
import Shared.Probability.Gaussian.Discrete

/-! # Sums of Gaussian densities over the grid (Lemma 7.4)

By Poisson's formula, the Riemann sums of a Gaussian density are very accurate for any step up to about one standard
deviation. The same then holds for every mixture of such densities, however rough its weights. This file also has the
rules by which Lemma 7.5 recognizes its integrands as mixtures. -/

noncomputable section

open Finset MeasureTheory Real
open scoped ENNReal

namespace Bisection

/-- The paper's class `𝒢(r)`: the mixtures, with non-negative weights, of Gaussian densities of variance `1 / r`. Such
a density is written as a multiple of `exp (b x - r x² / 2)`, so that products need no completing of the square. -/
inductive IsMixture (r : ℝ) : (ℝ → ℝ≥0∞) → Prop
  | gaussian (c : ℝ≥0∞) (b : ℝ) : IsMixture r fun x => c * .ofReal (exp (b * x - r * x ^ 2 / 2))
  | integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {F : ℝ → Ω → ℝ≥0∞} :
    (∀ ω, IsMixture r (F · ω)) → (Measurable fun p : ℝ × Ω => F p.1 p.2) → IsMixture r fun x => ∫⁻ ω, F x ω ∂μ

variable {r r' s : ℝ} {f g : ℝ → ℝ≥0∞} {L : ℝ → ℝ}

namespace IsMixture

theorem congr (hf : IsMixture r f) (same : ∀ x, f x = g x) : IsMixture r g := funext same ▸ hf

theorem measurable (hf : IsMixture r f) : Measurable f := by
  cases hf with
  | gaussian c b => fun_prop
  | integral μ _ hF => exact hF.lintegral_prod_right'

theorem const (c : ℝ≥0∞) : IsMixture 0 fun _ => c := (gaussian c 0).congr (by simp)

theorem mul (hf : IsMixture r f) (hg : IsMixture r' g) : IsMixture (r + r') fun x => f x * g x := by
  induction hf with
  | integral μ _ hF ih =>
    have := hg.measurable
    exact (integral μ ih (by fun_prop)).congr fun x => lintegral_mul_const _ (by fun_prop)
  | gaussian c b =>
    induction hg with
    | integral μ _ hG ih => exact (integral μ ih (by fun_prop)).congr fun x => lintegral_const_mul _ (by fun_prop)
    | gaussian c' b' =>
      refine (gaussian (c * c') (b + b')).congr fun x => ?_
      rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 3
      ring

/-- Substituting an affine function `L` of slope `a`. -/
theorem comp (hf : IsMixture r f) (a : ℝ) (affine : ∀ x, L x = a * x + L 0 := by intro; ring) :
    IsMixture (a ^ 2 * r) fun x => f (L x) := by
  suffices IsMixture (a ^ 2 * r) fun x => f (a * x + L 0) from this.congr fun x => by rw [affine x]
  induction hf with
  | integral μ _ hF ih => exact integral μ ih (by fun_prop)
  | gaussian c b =>
    refine (gaussian (c * .ofReal (exp (b * L 0 - r * L 0 ^ 2 / 2))) (a * (b - r * L 0))).congr fun x => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3
    ring

end IsMixture

theorem isMixture_φₑ (s : ℝ) : IsMixture (1 / s ^ 2) (φₑ s) := by
  refine (IsMixture.gaussian (.ofReal (1 / √(2 * π) / s)) 0).congr fun x => ?_
  rw [← ENNReal.ofReal_mul' (exp_pos _).le, φₑ, φ, normalPDF_def,
    show 0 * x - 1 / s ^ 2 * x ^ 2 / 2 = -(x / s) ^ 2 / 2 by ring]
  congr 1
  ring

/-- Gaussian noise smooths: the mean over a Gaussian is a mixture, as a function of its center. -/
theorem isMixture_gaussianMean {F : ℝ → ℝ → ℝ≥0∞} (a : ℝ) (hs : 0 < s) (h : ∀ w, IsMixture r (F · w))
    (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2 := by fun_prop) (affine : ∀ x, L x = a * x + L 0 := by intro; ring) :
    IsMixture (a ^ 2 / s ^ 2 + r) fun x => gaussianMean (L x) s (F x) := by
  have each (w : ℝ) : IsMixture ((-a) ^ 2 * (1 / s ^ 2) + r) fun x => φₑ s (w - (a * x + L 0)) * F x w :=
    ((isMixture_φₑ s).comp (-a)).mul (h w)
  rw [neg_sq, mul_one_div] at each
  refine (IsMixture.integral volume each (by fun_prop)).congr fun x => ?_
  rw [gaussianMean_eq_lintegral hs (by fun_prop), affine x]

/-- **Lemma 7.4,** the upper half, with the numbers of Lemma 7.5: for a Gaussian density of variance at least 1/974, the
Riemann sum with step `δ` is at most `1 / κ`. -/
theorem sum_φ_le (hs : 0 < s) (wide : 1 / 974 ≤ s ^ 2) (m : ℝ) (S : Finset ℤ) :
    κ * δ * ∑ n ∈ S, φ s (δ * n - m) ≤ 1 := by
  have hδ : 0 < δ := by norm_num [δ]
  have width := div_pos hs hδ
  have poisson := (abs_le.1 (abs_tsum_gaussianWeight_div_sub_one_le width (m / δ))).2
  have small : exp (-(2 * π ^ 2 * (s / δ) ^ 2)) ≤ (10 ^ 9)⁻¹ := by
    have quarter : 1.284 ≤ exp (1 / 4) :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 5)
    have := pi_gt_d4.le
    rw [exp_neg, div_pow]
    gcongr
    calc (10 : ℝ) ^ 9 ≤ 1.284 ^ 83 := by norm_num
      _ ≤ exp (1 / 4) ^ 83 := by gcongr
      _ ≤ exp (2 * 3.1415 ^ 2 * (1 / 974 / δ ^ 2)) := by rw [← exp_nat_mul, exp_le_exp]; norm_num [δ]
      _ ≤ _ := by gcongr
  generalize exp (-(2 * π ^ 2 * (s / δ) ^ 2)) = θ at poisson small
  have error : 2 * θ / (1 - θ) ≤ 2 / (10 ^ 9 - 1) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have part : δ * ∑ n ∈ S, φ s (δ * n - m) ≤ (∑' n : ℤ, gaussianWeight (s / δ) (n - m / δ)) / (s / δ * √(2 * π)) := by
    rw [le_div_iff₀ (mul_pos width sqrt_two_pi_pos), mul_sum, sum_mul]
    refine le_trans (sum_le_sum fun n _ => le_of_eq ?_)
      ((summable_gaussianWeight_sub width _).sum_le_tsum S fun _ _ => (gaussianWeight_pos _ _).le)
    have := sqrt_two_pi_pos
    rw [gaussianWeight_eq, φ, normalPDF_def, show (s / δ)⁻¹ * (n - m / δ) = (δ * n - m) / s by field_simp]
    field_simp
  rw [mul_assoc, κ]
  linarith

/-- The integral of a mixture is at least `κ δ` times its sum over the grid. -/
theorem IsMixture.sum_le (hf : IsMixture r f) (hr : r ∈ Set.Ioc 0 974) (S : Finset ℤ) :
    .ofReal (κ * δ) * ∑ n ∈ S, f (δ * n) ≤ ∫⁻ x, f x := by
  induction hf with
  | integral μ _ hF ih =>
    rw [lintegral_lintegral_swap hF.aemeasurable, ← lintegral_finsetSum S fun _ _ => by fun_prop,
      ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_mono ih
  | gaussian c b =>
    obtain ⟨s, hs, rfl⟩ : ∃ s > 0, 1 / s ^ 2 = r :=
      ⟨√r⁻¹, sqrt_pos.2 (inv_pos.2 hr.1), by rw [sq_sqrt (inv_pos.2 hr.1).le, one_div, inv_inv]⟩
    have density (x : ℝ) : ENNReal.ofReal (exp (b * x - 1 / s ^ 2 * x ^ 2 / 2)) =
        .ofReal (exp ((b * s) ^ 2 / 2) * √(2 * π) * s) * φₑ s (x - b * s ^ 2) := by
      have square : b * x - 1 / s ^ 2 * x ^ 2 / 2 = (b * s) ^ 2 / 2 + -((x - b * s ^ 2) / s) ^ 2 / 2 := by
        field_simp
        ring
      have := sqrt_two_pi_pos
      rw [φₑ, ← ENNReal.ofReal_mul' (φ_nonneg hs.le _), φ, normalPDF_def, square, exp_add]
      congr 1
      field_simp
    simp only [density, ← mul_assoc c]
    rw [lintegral_mul_φₑ hs, ← mul_sum, mul_left_comm]
    refine mul_le_of_le_one_right' ?_
    simp only [φₑ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => φ_nonneg hs.le _, ← ENNReal.ofReal_mul (by norm_num [κ, δ])]
    exact ENNReal.ofReal_le_one.2 (sum_φ_le hs ((one_div_le (by positivity) (by norm_num)).1 hr.2) _ S)

/-- The same for a function of two variables, one variable at a time. -/
theorem IsMixture.sum_le₂ {F : ℝ → ℝ → ℝ≥0∞} (first : ∀ y, IsMixture r (F · y)) (second : ∀ x, IsMixture r' (F x))
    (hr : r ∈ Set.Ioc 0 974) (hr' : r' ∈ Set.Ioc 0 974) (S : Finset (ℤ × ℤ)) :
    .ofReal ((κ * δ) ^ 2) * ∑ q ∈ S, F (δ * q.1) (δ * q.2) ≤ ∫⁻ x, ∫⁻ y, F x y := by
  rw [ENNReal.ofReal_pow (by norm_num [κ, δ])]
  set c := ENNReal.ofReal (κ * δ)
  calc _ ≤ c ^ 2 * ∑ q ∈ S.image Prod.fst ×ˢ S.image Prod.snd, F (δ * q.1) (δ * q.2) :=
        mul_le_mul' le_rfl (sum_le_sum_of_subset subset_product)
    _ = c * ∑ y ∈ S.image Prod.snd, c * ∑ x ∈ S.image Prod.fst, F (δ * x) (δ * y) := by
        rw [sum_product_right, ← mul_sum, sq, mul_assoc]
    _ ≤ c * ∑ y ∈ S.image Prod.snd, ∫⁻ x, F x (δ * y) :=
        mul_le_mul' le_rfl (sum_le_sum fun y _ => (first _).sum_le hr _)
    _ = ∫⁻ x, c * ∑ y ∈ S.image Prod.snd, F x (δ * y) := by
        rw [lintegral_const_mul c (measurable_fun_sum _ fun _ _ => (first _).measurable),
          lintegral_finsetSum _ fun _ _ => (first _).measurable]
    _ ≤ _ := lintegral_mono fun x => (second x).sum_le hr' _

end Bisection
