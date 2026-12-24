import Shared.Probability.Basic

/-! # Dense parts of a law -/

noncomputable section
namespace TwoWeak.Cascade
variable {G : Type} {ρ : ℝ} {μ μ' : Law G} {φ : G → ℝ}

/-- **Definition 10.2.** `μ'` is `μ` conditioned on some event of probability `ρ`, which may depend on further coins. In the
paper it is `μ|a`, for a measure `a` of density `ρ`. -/
def IsDensePart (ρ : ℝ) (μ' μ : Law G) : Prop := ∀ g, ρ * μ'.mass g ≤ μ.mass g

/-- The dense part that is obtained by keeping each `g` with probability `a g`. -/
theorem exists_isDensePart {a : G → ℝ} (range : ∀ g, a g ∈ Set.Icc 0 1) (pos : 0 < ρ) (density : μ.ex a = ρ) :
    ∃ μ' : Law G, IsDensePart ρ μ' μ ∧ ∀ φ, μ'.ex φ = (μ.ex fun g => a g * φ g) / ρ := by
  refine ⟨μ.tilt (a · / ρ) (fun g => div_nonneg (range g).1 pos.le) (by rw [Law.ex_div_const, density, div_self pos.ne']),
    fun g => ?_, fun φ => ?_⟩
  · rw [Law.mass_tilt, mul_left_comm, mul_div_cancel₀ _ pos.ne']
    exact mul_le_of_le_one_right (μ.mass_nonneg g) (range g).2
  · simp only [Law.ex_tilt, div_mul_eq_mul_div, Law.ex_div_const]

namespace IsDensePart

theorem support_subset (dense : IsDensePart ρ μ' μ) (pos : 0 < ρ) : μ'.support ⊆ μ.support := fun g mem =>
  Law.mem_support_iff_pos.2 ((mul_pos pos (Law.mass_pos mem)).trans_le (dense g))

theorem mul_ex_le (dense : IsDensePart ρ μ' μ) (pos : 0 < ρ) (nonneg : ∀ g ∈ μ.support, 0 ≤ φ g) : ρ * μ'.ex φ ≤ μ.ex φ := by
  rw [μ'.ex_eq_sum_of_subset (dense.support_subset pos), μ.ex_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_le_sum fun g mem => mul_assoc ρ _ _ ▸ mul_le_mul_of_nonneg_right (dense g) (nonneg g mem)

/-- With probability `ρ` a sample comes from the dense part, and otherwise a cruder bound is used. -/
theorem ex_le (dense : IsDensePart ρ μ' μ) (pos : 0 < ρ) {good bad : ℝ} (inside : μ'.ex φ ≤ good)
    (always : ∀ g ∈ μ.support, φ g ≤ bad) : μ.ex φ ≤ ρ * good + (1 - ρ) * bad := by
  have slack := dense.mul_ex_le pos fun g mem => sub_nonneg.2 (always g mem)
  simp only [Law.ex_sub, Law.ex_const] at slack
  linarith [mul_le_mul_of_nonneg_left inside pos.le]

end IsDensePart

end TwoWeak.Cascade
