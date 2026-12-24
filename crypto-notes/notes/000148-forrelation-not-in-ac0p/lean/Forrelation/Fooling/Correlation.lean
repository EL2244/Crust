import Forrelation.Background.Interpolation

/-!
# A function of two Gaussians keeps a share of their correlation

If `Z` and `Z'` are standard Gaussians with covariance `γ ≥ 0`, then `E f(Z) f(Z') ≥ f₁² γ`, where `f₁ = E Z f(Z)` is the
first Hermite coefficient of `f`. The paper gets this from Mehler's formula. Here it comes from the Cauchy–Schwarz
inequality, applied to the part that the two Gaussians have in common.
-/

noncomputable section
namespace Forrelation
open Finset Function Matrix MeasureTheory Real

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {f g : ℝ → ℝ}

/-- The mean of `f(Z) g(Z')`, for two jointly Gaussian variables, depends only on their covariances. -/
theorem integral_mul_congr_covariance (hf : Measurable f) (hg : Measurable g) {a b : κ → ℝ} {a' b' : κ' → ℝ}
    (ha : a ⬝ᵥ a = a' ⬝ᵥ a') (hb : b ⬝ᵥ b = b' ⬝ᵥ b') (hab : a ⬝ᵥ b = a' ⬝ᵥ b') :
    ∫ ξ, f (a ⬝ᵥ ξ) * g (b ⬝ᵥ ξ) ∂stdGaussian κ = ∫ ξ, f (a' ⬝ᵥ ξ) * g (b' ⬝ᵥ ξ) ∂stdGaussian κ' :=
  integral_congr_covariance (u := fun y => f (y 0) * g (y 1)) (A := of ![a, b]) (B := of ![a', b']) (by fun_prop) <|
    Matrix.ext <| Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨ha, hab⟩,
      Fin.forall_fin_two.2 ⟨(dotProduct_comm b a).trans (hab.trans (dotProduct_comm a' b')), hb⟩⟩

/-- The inequality `E f(Z) f(Z') ≥ f₁² γ`, for `Z = ⟨a, ξ⟩` and `Z' = ⟨b, ξ⟩`. -/
theorem le_integral_mul_of_covariance (measurable : Measurable f) {C : ℝ} (bounded : ∀ x, |f x| ≤ C) {a b : κ → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : 0 ≤ a ⬝ᵥ b) :
    (∫ x, x * f x ∂stdNormal) ^ 2 * (a ⬝ᵥ b) ≤ ∫ ξ, f (a ⬝ᵥ ξ) * f (b ⬝ᵥ ξ) ∂stdGaussian κ := by
  have growth := ExpGrowth.of_bounded bounded
  -- Write `Z = s x₀ + c x₁` and `Z' = s x₀ + c x₂`.
  obtain ⟨s, c, hs, hc⟩ : ∃ s c : ℝ, s * s = a ⬝ᵥ b ∧ s * s + c * c = 1 := by
    have : 0 ≤ (a - b) ⬝ᵥ (a - b) := sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, ha, hb, dotProduct_comm b a] at this
    exact ⟨√(a ⬝ᵥ b), √(1 - a ⬝ᵥ b), mul_self_sqrt hab, by rw [mul_self_sqrt hab, mul_self_sqrt (by linarith)]; ring⟩
  have expand (v x : Fin 3 → ℝ) : v ⬝ᵥ x = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := Fin.sum_univ_three _
  have common : ∫ ξ, f (a ⬝ᵥ ξ) * f (b ⬝ᵥ ξ) ∂stdGaussian κ =
      ∫ x, f (s * x 0 + c * x 1) * f (s * x 0 + c * x 2) ∂stdGaussian (Fin 3) := by
    refine (integral_mul_congr_covariance measurable measurable (a' := ![s, c, 0]) (b' := ![s, 0, c]) ?_ ?_ ?_).trans ?_ <;>
      simp [expand, ha, hb, ← hs, hc]
  -- Given `x₀`, each of the two factors has the mean `m x₀`.
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun w => ∫ y, f (s * w + c * y) ∂stdNormal := ⟨_, rfl⟩
  have m_measurable : Measurable m := hm ▸ Measurable.integral_prod_right (by fun_prop)
  have m_growth : ExpGrowth m := hm ▸ .of_bounded fun _ => abs_integral_le_const fun _ => bounded _
  have given (j : Fin 3) (hj : 0 ≠ j) (φ : (Fin 3 → ℝ) → ℝ) (_ : Measurable φ) (_ : ExpGrowth φ)
      (hφ : ∀ x y, φ (update x j y) = φ x) :
      ∫ x, φ x * f (s * x 0 + c * x j) ∂stdGaussian (Fin 3) = ∫ x, φ x * m (x 0) ∂stdGaussian (Fin 3) := by
    refine (integral_pi_update j (by fun_prop) (by integrable_by_growth)).trans (integral_congr fun x => ?_)
    simp only [hφ, update_self, update_of_ne hj, integral_const_mul, hm]
  -- This mean has covariance `s f₁` with `x₀`.
  have linear : ∫ x, x 0 * m (x 0) ∂stdGaussian (Fin 3) = s * ∫ x, x * f x ∂stdNormal :=
    calc _ = ∫ x, x 0 * f (s * x 0 + c * x 1) ∂stdGaussian (Fin 3) :=
          (given 1 (by decide) (· 0) (by fun_prop) (by fun_prop) (by simp)).symm
      _ = ∫ x, (s * x 0 + c * x 1) * f (x 0) ∂stdGaussian (Fin 3) := by
          simpa [expand, hc] using integral_mul_congr_covariance measurable_id measurable
            (a := ![1, 0, 0]) (b := ![s, c, 0]) (a' := ![s, c, 0]) (b' := ![1, 0, 0])
      _ = ∫ x, s * (x 0 * f (x 0)) ∂stdGaussian (Fin 3) := by
          refine (integral_pi_update 1 (by fun_prop) (by integrable_by_growth)).trans (integral_congr fun x => ?_)
          simp only [update_self, update_of_ne (show (0 : Fin 3) ≠ 1 by decide), integral_mul_const]
          rw [integral_add (integrable_const _) (by integrable_by_growth), integral_const_mul c, integral_id_stdNormal]
          simp [mul_assoc]
      _ = s * ∫ x, x * f x ∂stdNormal := by
          rw [integral_const_mul, integral_eval_stdGaussian 0 (f := fun x => x * f x) (by fun_prop)]
  have variance : ∫ x, x 0 ^ 2 ∂stdGaussian (Fin 3) = 1 := by simp [sq, integral_apply_mul_stdGaussian]
  calc (∫ x, x * f x ∂stdNormal) ^ 2 * (a ⬝ᵥ b)
      = (∫ x, x 0 * m (x 0) ∂stdGaussian (Fin 3)) ^ 2 := by rw [linear, ← hs]; ring
    _ ≤ (∫ x, x 0 ^ 2 ∂stdGaussian (Fin 3)) * ∫ x, m (x 0) ^ 2 ∂stdGaussian (Fin 3) :=
        sq_integral_mul_le (by integrable_by_growth) (by integrable_by_growth)
    _ = _ := by
        rw [common, given 2 (by decide) _ (by fun_prop) (by fun_prop) (by simp), variance, one_mul]
        simpa only [sq, mul_comm] using (given 1 (by decide) (fun x => m (x 0)) (by fun_prop) (by fun_prop) (by simp)).symm

end Forrelation
