import Shared.Probability.Basic
import ShamirLeakage.Definitions.Leakage

/-!
# Inequalities for the sine

An arc that takes up a fraction `μ` of the unit circle has correlation `sin (π μ) / π` with the identity. This is less
than `μ`, and its sum over `2 ^ m` arcs is largest when they are equal.
-/

namespace ShamirLeakage.Resilience

open Finset Real

variable {m : ℕ}

theorem pi_mul_mem_Icc {μ : ℝ} (nonneg : 0 ≤ μ) (le_one : μ ≤ 1) : π * μ ∈ Set.Icc 0 π :=
  ⟨mul_nonneg pi_nonneg nonneg, mul_le_of_le_one_right pi_nonneg le_one⟩

/-- Equal arcs are the best way to cut the circle into `2 ^ m` pieces, because the sine is concave. -/
theorem sum_sin_le_arcFactor (μ : Law (Fin m → Bool)) : ∑ b, sin (π * μ.mass b) / π ≤ arcFactor m := by
  have jensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := univ) (w := fun _ => (2 ^ m)⁻¹) (by simp) (by simp)
    fun b _ => pi_mul_mem_Icc (μ.mass_nonneg b) (μ.mass_le_one b)
  simp only [smul_eq_mul, ← mul_sum, μ.sum_mass, mul_one] at jensen
  rw [inv_mul_le_iff₀ (by positivity), inv_mul_eq_div] at jensen
  rw [← sum_div, arcFactor, div_mul_eq_mul_div]
  gcongr

/-- This serves where the paper uses `sin y / y ≤ exp (-y ^ 2 / 6)`. -/
theorem sin_pi_mul_le {ν μ : ℝ} (nonneg : 0 ≤ ν) (half : ν ≤ 1 / 2) (le : ν ≤ μ) (one : μ ≤ 1) :
    sin (π * μ) / π ≤ μ * (1 - 9 / 8 * ν ^ 2) := by
  have lower := pi_gt_d2
  have angle : 3.14 * ν / 2 ≤ π * μ / 2 := by gcongr
  have right : π * μ / 2 ≤ π / 2 := by nlinarith
  have taylor := (abs_le.1 (cos_bound (x := 3.14 * ν / 2) (abs_le.2 ⟨by linarith, by linarith⟩))).2
  rw [abs_of_nonneg (by linarith)] at taylor
  have quartic : ν ^ 2 * ν ^ 2 ≤ ν ^ 2 * (1 / 2) ^ 2 := by gcongr
  have cosine : cos (π * μ / 2) ≤ 1 - 9 / 8 * ν ^ 2 :=
    (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) angle).trans (by linarith [sq_nonneg ν])
  have := mul_le_mul (sin_le (x := π * μ / 2) (by linarith)) cosine
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) right) (by linarith)
  rw [div_le_iff₀ pi_pos, show π * μ = 2 * (π * μ / 2) by ring, sin_two_mul]
  linarith

theorem half_le_arcFactor (hm : 1 ≤ m) : 1 / 2 ≤ arcFactor m :=
  calc (1 / 2 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
    _ = 2 ^ m / π * (2 / π * (π / 2 ^ m)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_sin (by positivity) (by gcongr; exact le_self_pow₀ one_le_two (by omega))) (by positivity)

theorem arcFactor_le (hm : 1 ≤ m) : arcFactor m ≤ 1 - 9 / 8 * (4 ^ m)⁻¹ := by
  have half : (1 / 2 ^ m : ℝ) ≤ 1 / 2 := by gcongr; exact le_self_pow₀ one_le_two (by omega)
  calc arcFactor m = 2 ^ m * (sin (π * (1 / 2 ^ m)) / π) := by rw [arcFactor, mul_one_div]; ring
    _ ≤ 2 ^ m * (1 / 2 ^ m * (1 - 9 / 8 * (1 / 2 ^ m) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sin_pi_mul_le (by positivity) half le_rfl (by linarith)) (by positivity)
    _ = _ := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp

theorem le_one_sub_arcFactor (hm : 1 ≤ m) : (4 ^ m)⁻¹ ≤ 1 - arcFactor m := by
  linarith [arcFactor_le hm, (by positivity : (0 : ℝ) < (4 ^ m)⁻¹)]

/-! ## The cap of the cosine -/

open intervalIntegral

/-- The part of the cosine that lies above `cos a`, integrated over a full turn. -/
theorem integral_cap {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) (θ : ℝ) :
    ∫ x in θ..θ + 2 * π, max (cos x - cos a) 0 = 2 * (sin a - cos a * a) := by
  have periodic : Function.Periodic (fun x => max (cos x - cos a) 0) (2 * π) := fun x => by simp
  have continuous : Continuous fun x => max (cos x - cos a) 0 := by fun_prop
  have inside : ∫ x in -a..a, max (cos x - cos a) 0 = ∫ x in -a..a, cos x - cos a := integral_congr fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx
    simpa using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) ha' (abs_le.2 hx)
  have outside : ∫ x in a..-a + 2 * π, max (cos x - cos a) 0 = ∫ _ in a..-a + 2 * π, 0 := integral_congr fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx
    obtain first | second := le_total x π
    · simpa using cos_le_cos_of_nonneg_of_le_pi ha first hx.1
    · simpa using cos_le_cos_of_nonneg_of_le_pi (y := 2 * π - x) ha (by linarith) (by linarith [hx.2])
  rw [periodic.intervalIntegral_add_eq θ (-a), ← integral_add_adjacent_intervals (continuous.intervalIntegrable _ a)
    (continuous.intervalIntegrable _ _), inside, outside, integral_sub intervalIntegrable_cos intervalIntegrable_const]
  simp only [integral_cos, sin_neg, integral_const, smul_eq_mul]
  ring

/-- A Riemann sum for a function of slope at most one is little more than its integral. -/
theorem riemann_sum_le {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    δ * ∑ j ∈ range N, g (θ + j * δ) ≤ (∫ x in θ..θ + N * δ, g x) + N * δ ^ 2 := by
  have integrable := hg.continuous.intervalIntegrable (μ := MeasureTheory.volume)
  have step (x : ℝ) : ∫ _ in x..x + δ, g x - δ ≤ ∫ y in x..x + δ, g y :=
    integral_mono_on (by linarith) intervalIntegrable_const (integrable _ _) fun y hy => by
      have near := hg.le_add_mul x y
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1), NNReal.coe_one] at near
      linarith [hy.2]
  simp only [integral_const, smul_eq_mul] at step
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, add_one_mul, ← add_assoc,
      ← integral_add_adjacent_intervals (integrable θ (θ + N * δ)) (integrable _ _)]
    linarith [step (θ + N * δ)]

end ShamirLeakage.Resilience
