import SatTimeSpace.Constants
import SatTimeSpace.Optimality.Rules
/-!
# Where the loop stops (Section 11.3)

At the critical value of c the loop stops at γ = 1/d without hiding and at γ = 1/d² with it, where
d = c - 1. There the speedup is ν = c - γ, and a segment of r steps costs r^θ for θ = d ν / γ. We write
μ for d / γ, so that θ = μ ν.
-/
namespace SatTimeSpace.RuleSystem

/-- All that the induction needs of these exponents: (11.2) and (11.3). -/
structure Critical (sys : System) (c γ ν μ : ℝ) : Prop where
  sum : ν + γ = c
  ratio : μ * γ = c - 1
  ν_pos : 0 < ν
  μ_nonneg : 0 ≤ μ
  γ_ge : 1 ≤ γ
  c_le : c ≤ 2
  /-- The speedup is not good enough for a contradiction. -/
  slow : 1 ≤ c * ν
  segments : 1 ≤ c - 1 + μ * ν
  /-- (11.3): after a slowdown, a - (1 - θ) ρ grows with τ at the rate 1/ν. -/
  rate : ∀ L τ, L ≠ 0 → ν * (c * τ - (1 - μ * ν) * rhoBar sys c L τ - (1 + γ) * L) = τ - γ * L

theorem Critical.small {sys : System} {c γ ν μ : ℝ} (K : Critical sys c γ ν μ) :
    ν ≤ c - 1 ∧ μ ≤ c - 1 ∧ ν ≤ 1 ∧ 0 ≤ μ * ν ∧ μ * ν ≤ 1 := by
  have ν_le : ν ≤ c - 1 := by linarith [K.sum, K.γ_ge]
  have μ_le : μ ≤ c - 1 := K.ratio ▸ le_mul_of_one_le_right K.μ_nonneg K.γ_ge
  have := K.c_le
  exact ⟨ν_le, μ_le, by linarith, mul_nonneg K.μ_nonneg K.ν_pos.le,
    mul_le_one₀ (by linarith) K.ν_pos.le (by linarith)⟩

theorem critical_withoutHiding :
    Critical .withoutHiding c₀ (1 / (c₀ - 1)) (c₀ - 1 / (c₀ - 1)) ((c₀ - 1) ^ 2) := by
  have root : c₀ ^ 3 - c₀ ^ 2 - 2 * c₀ + 1 = 0 := threshold_c₀.root
  obtain ⟨low, high⟩ := value_c₀
  generalize c₀ = c at *
  have d_pos : 0 < c - 1 := by linarith
  have hγ := mul_one_div_cancel d_pos.ne'
  have γ_ge := (one_le_div d_pos).2 (by linarith : c - 1 ≤ 1)
  generalize 1 / (c - 1) = γ at *
  have hν : c * (c - γ) = 1 := mul_left_cancel₀ d_pos.ne' (by linear_combination root - c * hγ)
  have ν_ge : 1 / 2 ≤ c - γ := le_of_mul_le_mul_left (by linarith) (by linarith : 0 < c)
  refine ⟨by ring, by linear_combination (c - 1) * hγ, by linarith, sq_nonneg _, γ_ge, by linarith,
    hν.ge, ?_, fun L τ hL => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ν_ge (sq_nonneg (c - 1)), sq_nonneg (c - 2)]
  · rw [rhoBar_withoutHiding hL]
    linear_combination (τ - γ * L) * hν + (c - γ) * L * hγ

theorem critical_withHiding :
    Critical .withHiding cStar (1 / (cStar - 1) ^ 2) (cStar - 1 / (cStar - 1) ^ 2) ((cStar - 1) ^ 3) := by
  have root : cStar ^ 2 * (cStar - 1) ^ 3 - cStar * (cStar - 1) - 1 = 0 := threshold_cStar.root
  obtain ⟨low, high⟩ := value_cStar
  generalize cStar = c at *
  have d_pos : 0 < c - 1 := by linarith
  have d_le : c - 1 ≤ 1 := by linarith
  have hγ := mul_one_div_cancel (pow_pos d_pos 2).ne'
  have γ_ge := (one_le_div (pow_pos d_pos 2)).2 (pow_le_one₀ d_pos.le d_le)
  generalize 1 / (c - 1) ^ 2 = γ at *
  -- The paper's ζ = c d³ equals 1/ν and d + θ, and θ + γ = ζ γ.
  have hν : c * (c - 1) ^ 3 * (c - γ) = 1 := by linear_combination root - c * (c - 1) * hγ
  have hθ : c - 1 + (c - 1) ^ 3 * (c - γ) = c * (c - 1) ^ 3 := by linear_combination (1 - c) * hγ
  have stops : c * (c - 1) ^ 3 - (c - 1) + γ = c * (c - 1) ^ 3 * γ :=
    mul_left_cancel₀ (pow_pos d_pos 2).ne'
      (by linear_combination (c - 2) * root + (1 - c * (c - 1) ^ 3) * hγ)
  have ζ_ge : 1 ≤ c * (c - 1) ^ 3 := calc
    (1 : ℝ) ≤ 1.9 * 0.9 ^ 3 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) 3) (by norm_num)
      (by linarith)
  have ζ_le : c * (c - 1) ^ 3 ≤ c := mul_le_of_le_one_right (by linarith) (pow_le_one₀ d_pos.le d_le)
  have ν_pos : 0 < c - γ := pos_of_mul_pos_right (one_pos.trans_eq hν.symm) (by linarith)
  refine ⟨by ring, by linear_combination (c - 1) * hγ, ν_pos, by positivity, γ_ge, by linarith,
    hν.ge.trans (mul_le_mul_of_nonneg_right ζ_le ν_pos.le), ζ_ge.trans hθ.ge, fun L τ hL => ?_⟩
  rw [rhoBar_withHiding hL]
  linear_combination (c - γ) * (τ - L) * hθ - (c - γ) * L * stops + (τ - γ * L) * hν

end SatTimeSpace.RuleSystem
