import EarlyWarning.Statements.Sanity
import EarlyWarning.Background.Divergence
import Shared.LinearAlgebra.Numerical

/-! # The two properties of Section 2.1 make an attack monotone -/

noncomputable section
namespace EarlyWarning

theorem two_properties_suffice : TwoPropertiesSuffice := by
  intro Ω Setup Input Output _ _ P A S g c μ closed solves even slack strong
  have pos : 0 < P.setup.ex μ := (Real.rpow_pos_of_pos two_pos _).trans_le strong
  refine ⟨by norm_num, by linarith, S, closed, solves, (neg_sub c g).symm ▸ strong, ?_⟩
  calc divergence P.setup μ ≤ P.setup.variance μ / P.setup.ex μ ^ 2 / Real.log 2 :=
        divergence_le_variance _ (fun _ => Law.pr_nonneg _ _) pos
    _ ≤ 0.025 ^ 2 / Real.log 2 := by grw [even, mul_pow, mul_div_cancel_right₀ _ (pow_pos pos 2).ne']
    _ ≤ 0.001 := by numerical

end EarlyWarning
