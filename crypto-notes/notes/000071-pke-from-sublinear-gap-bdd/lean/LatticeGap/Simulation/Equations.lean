import LatticeGap.Simulation.Widths
import LatticeGap.Simulation.Blur
import LatticeGap.Simulation.Distributions
/-!
# The noisy equations (Lemma 11.1)

An equation is `(v, v ⬝ᵥ y + r)` modulo `q`, where `y` is the closest point. Its error `r` has been blurred `h` times
if the parity in question is 0, and once more if it is 1. The pair `(v, r)` is spread, so two blocks of equations have a
uniform ratio.
-/
noncomputable section
namespace LatticeGap
open Complexity Filter Matrix Real

variable {n : ℕ} (q : Modulus n) (Q : Query n) (y : Fin n → ℤ) (h : ℕ)

/-- The coefficients and the error of an equation. Unlike the equation itself, this law is described in terms of `y`. -/
def coefficientsAndError : Law ((Fin n → ZMod q.val) × ZMod q.val) :=
  (unif F2).bind fun χ => (unif (ZMod (2 ^ h))).bind fun i =>
    let c (a : Fin n) : ℚ := χ.val * (Q.mask a).val / 2
    (noisySample q.val q.val (dualGaussian Q.gram (2 ^ h * width n q.val / √2) c) (fun a => c a)
      (((2 : ℝ) ^ h)⁻¹ • offset Q.target y)
      (q.val * (χ * (Q.mask ⬝ᵥ ofInt y)).val / 2 ^ (h + 1) + q.val * i.val / 2 ^ h)
      (width n q.val * √Q.τ.val)).map fun z =>
        (((2 : ZMod q.val) ^ h)⁻¹ • z.1 + fun a => (χ.val * (Q.mask a).val / 2 ^ (h + 1) : ZMod q.val), z.2)

theorem Modulus.ne_two (large : 2 ≤ n) : q.val ≠ 2 := by
  have := (Nat.pow_le_pow_right two_pos large).trans q.lower
  omega

theorem equation_eq (large : 2 ≤ n) :
    equation q Q h = (coefficientsAndError q Q y h).map fun z => (z.1, z.1 ⬝ᵥ ofInt y + z.2) := by
  have hw : 0 ≤ width n q.val * √Q.τ.val := mul_nonneg (q.width_pos (by omega)).le (sqrt_nonneg _)
  have two := two_ne_zero_of_ne_two (q.ne_two large)
  refine Law.ext' fun φ => ?_
  simp only [equation, coefficientsAndError, noisySample, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun χ => ?_
  rw [Law.ex_comm (unif _), Law.ex_comm (unif _)]
  refine Law.ex_congr _ fun u => ?_
  let v (a : Fin n) : ℤ := 2 * u a + χ.val * (Q.mask a).val
  let x : ℝ := (ofInt u + fun a => ((χ.val * (Q.mask a).val / 2 : ℚ) : ℝ)) ⬝ᵥ (((2 : ℝ) ^ h)⁻¹ • offset Q.target y)
  have coefficients :
      (((2 : ZMod q.val) ^ h)⁻¹ • ofInt u + fun a => (χ.val * (Q.mask a).val / 2 ^ (h + 1) : ZMod q.val)) =
      fun a => (v a / 2 ^ (h + 1) : ZMod q.val) := funext fun a => by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    field_simp
    ring
  have centre : (((∑ a, v a * (Q.target a).val) / 2 ^ (h + 1) : ℚ) : ℝ) = x + (v ⬝ᵥ y : ℤ) / 2 ^ (h + 1) := by
    simp only [x, v, dotProduct, offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply]
    push_cast
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by field_simp; ring
  have parity : ((v ⬝ᵥ y : ℤ) : F2) = χ * (Q.mask ⬝ᵥ ofInt y) := by
    simp [v, dotProduct, show (2 : F2) = 0 from rfl, Finset.mul_sum, mul_assoc]
  have residue : (fun a => (v a / 2 ^ (h + 1) : ZMod q.val)) ⬝ᵥ ofInt y =
      ((v ⬝ᵥ y : ℤ) : ZMod q.val) / 2 ^ (h + 1) := by
    simp only [dotProduct, ofInt_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  have absorbed := congrArg (·.ex fun ω => φ (fun a => v a / 2 ^ (h + 1), ω))
    (blur_add_dyadic hw (q.ne_two large) h x (v ⬝ᵥ y))
  simp only [blur, Law.ex_bind, Law.ex_map, ← centre, parity] at absorbed
  rw [coefficients, residue]
  refine Eq.trans (Law.ex_congr _ fun i => ?_) (absorbed.trans (Law.ex_congr _ fun i => ?_))
  · simp only [v]
    push_cast
    rfl
  · rw [add_rotate x]
    exact Law.ex_congr _ fun r => by rw [add_comm r]

theorem equations_eq (large : 2 ≤ n) : equations q Q h =
    (block (coefficientsAndError q Q y h) (side n)).map fun B => (B.1, B.1 *ᵥ ofInt y + B.2) := by
  rw [equations, equation_eq q Q y h large, Law.iid, Law.pi_map]
  rfl

theorem isSpread_coefficientsAndError : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (Q : Query n) (y : Fin n → ℤ),
    IsNormalized Q.gram Q.target y → 1 / 2 ≤ Q.τ.val → ∀ h,
      IsSpread (coefficientsAndError q Q y h) (profile Q.gram.rescaled 1)
        (blurredNoise n q.val (h + (Q.mask ⬝ᵥ ofInt y).val) (Q.τ.val + quad Q.gram.real (offset Q.target y) / 2)) := by
  filter_upwards [isSpread_dualSample, eventually_ge_atTop 2] with n sample large q Q y normal half h
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.2 q.prime.pos
  have inverse := mul_inv_cancel₀ (pow_ne_zero h (two_ne_zero_of_ne_two (q.ne_two large)))
  have hG := Q.gram.posDef_rescaled (by omega)
  have noise (h ν) : blurredNoise n q.val h ν = blur q.val h 0 (width n q.val * √ν) := by
    simp only [blurredNoise, blur, zero_add]
  rw [noise, ← bind_blur_half]
  refine .bind _ fun χ => .bind _ fun i => ?_
  refine ((sample q Q y normal half (m := 2 ^ h) (b := (2 ^ h)⁻¹) (w := width n q.val) (one_le_pow₀ one_le_two)
    (by positivity) (by simp [abs_inv]) q.val _ _).affine inverse _).mono fun v =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
  have scaled := classMass_le_classMass_smul (hG.smul (show (0 : ℝ) < (2 ^ h) ^ 2 / (0.99 ^ 2 * q.val) by positivity))
    (hG.smul (show (0 : ℝ) < 1 ^ 2 / (0.99 ^ 2 * q.val) by positivity)) (m := 2 ^ h) (by positivity)
    (fun z => le_of_eq (by rw [quad_smul_left, quad_smul_left]; push_cast; ring)) (((2 : ZMod q.val) ^ h)⁻¹ • v)
  rwa [smul_smul, Nat.cast_pow, Nat.cast_ofNat, inverse, one_smul] at scaled

/-- **Lemma 11.1.** The ratio of two blocks of equations is uniform, and independent of their errors. -/
theorem hasUniformRatio_coefficientsAndError : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (Q : Query n) (y : Fin n → ℤ),
    IsNormalized Q.gram Q.target y → 1 / 2 ≤ Q.τ.val → ∀ h,
      HasUniformRatio (coefficientsAndError q Q y h) (side n)
        (blurredNoise n q.val (h + (Q.mask ⬝ᵥ ofInt y).val) (Q.τ.val + quad Q.gram.real (offset Q.target y) / 2))
        (2 ^ (-n / 55 : ℝ) / 2) := by
  filter_upwards [hasUniformRatio_of_isSpread, isSpread_coefficientsAndError, eventually_gt_atTop 0]
    with n ratio spread pos q Q y normal half h
  exact ratio q.val q.lower _ (Q.gram.posDef_rescaled pos) (normal.theta_rescaled_le pos) _ _ _
    (spread q Q y normal half h)

/-- The ratio eliminates the closest point. -/
theorem eliminate {k : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin k) (Fin k) R} {V₁ V₂ : Matrix (Fin k) (Fin n) R}
    (related : V₁ + A * V₂ = 0) (y : Fin n → R) (e s : Fin k → R) :
    V₁ *ᵥ y + e + A *ᵥ (V₂ *ᵥ y + s) = e + A *ᵥ s := by
  rw [mulVec_add, mulVec_mulVec, add_add_add_comm, ← add_mulVec, related, zero_mulVec, zero_add]

end LatticeGap
