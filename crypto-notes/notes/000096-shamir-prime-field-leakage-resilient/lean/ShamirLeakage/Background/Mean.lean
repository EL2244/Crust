import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean

/-! # Averages of complex functions -/

namespace ShamirLeakage

open Finset ComplexConjugate

/-- The average of a complex quantity, for `x` drawn from `μ`. -/
scoped notation "𝔼 " x:max " ∼ " μ ", " φ:67 => Law.cex μ fun x => φ

export Law (re_cex im_cex cex_map cex_const cex_ofReal cex_add cex_sub cex_const_mul cex_mul_const cex_sum cex_comm
  conj_cex norm_cex_le)

variable {α : Type*} (μ : Law α)

/-- For a uniform `x`, it is Mathlib's average. -/
theorem expect_eq_mean [Fintype α] [Nonempty α] (φ : α → ℂ) : univ.expect φ = 𝔼 x ∼ unif α, φ x := by
  rw [Fintype.expect_eq_sum_div_card, cex_unif]

theorem mean_congr {μ : Law α} {φ ψ : α → ℂ} (h : ∀ a ∈ μ.support, φ a = ψ a) : μ.cex φ = μ.cex ψ := by
  simp only [Law.cex_eq_sum_support]
  exact sum_congr rfl fun a ha => by rw [h a ha]

theorem norm_mean_le_const {μ : Law α} {φ : α → ℂ} {c : ℝ} (h : ∀ a, ‖φ a‖ ≤ c) : ‖μ.cex φ‖ ≤ c :=
  (norm_cex_le μ φ).trans (μ.ex_le_const h)

theorem sq_norm_mean (φ : α → ℂ) : ((‖μ.cex φ‖ ^ 2 : ℝ) : ℂ) = 𝔼 b ∼ μ, 𝔼 a ∼ μ, φ a * conj (φ b) := by
  simp only [cex_mul_const, cex_const_mul, ← conj_cex, Complex.mul_conj', Complex.ofReal_pow]

/-- The Cauchy–Schwarz inequality, in the form that removes a bounded factor. -/
theorem sq_norm_mean_mul_le {b : α → ℂ} (hb : ∀ a, ‖b a‖ ≤ 1) (φ : α → ℂ) :
    ‖𝔼 a ∼ μ, b a * φ a‖ ^ 2 ≤ μ.ex fun a => ‖φ a‖ ^ 2 := by
  refine (μ.norm_cex_sq_le _).trans (μ.ex_mono fun a => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb a)

end ShamirLeakage
