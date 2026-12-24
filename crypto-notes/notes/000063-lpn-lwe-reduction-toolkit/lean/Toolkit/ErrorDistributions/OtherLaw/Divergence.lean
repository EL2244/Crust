import Toolkit.Statements.ErrorDistributions
import Shared.Probability.Divergence.ChiSquared
/-! What a bound on the Rényi divergence of order two says about means, and its value for a conditioned distribution. -/
namespace Toolkit
open Law
variable {α : Type} {χ χ' : Law α} {K : ℝ}

/-- That divergence is one more than the χ² divergence. -/
theorem renyi₂_iff : Renyi₂ χ' χ K ↔ χ'.support ⊆ χ.support ∧ 1 + chiSq χ' χ ≤ K :=
  and_congr_right fun inside => by rw [one_add_chiSq_eq_ex_ratio inside]

/-- The Cauchy-Schwarz inequality: the square of a mean under `χ'` is at most `K` times the mean square under `χ`. -/
theorem Renyi₂.sq_ex_le (h : Renyi₂ χ' χ K) (f : α → ℝ) : χ'.ex f ^ 2 ≤ K * χ.ex fun x => f x ^ 2 :=
  (sq_ex_le_one_add_chiSq_mul h.1 f).trans
    (mul_le_mul_of_nonneg_right (renyi₂_iff.1 h).2 (χ.const_le_ex fun _ => sq_nonneg _))

theorem Renyi₂.one_le (h : Renyi₂ χ' χ K) : 1 ≤ K := by simpa using h.sq_ex_le fun _ => 1

theorem Renyi₂.of_mass_le (h : ∀ x, χ'.mass x ≤ K * χ.mass x) : Renyi₂ χ' χ K :=
  renyi₂_iff.2 ⟨support_subset_of_mass_le_mul h, one_add_chiSq_le_of_mass_le h⟩

theorem Renyi₂.self (χ : Law α) : Renyi₂ χ χ 1 := .of_mass_le fun _ => (one_mul _).ge

/-- Conditioning on an event of probability at least `1 / K` gives a divergence of at most `K`. -/
theorem Renyi₂.cond {E : α → Prop} (K0 : 0 < K) (likely : 1 / K ≤ χ.pr E) : Renyi₂ (χ.cond E) χ K :=
  .of_mass_le fun x =>
    calc (χ.cond E).mass x
      _ ≤ χ.mass x / χ.pr E := pr_cond_le ((one_div_pos.2 K0).trans_le likely) _
      _ ≤ χ.mass x / (1 / K) := div_le_div_of_nonneg_left (χ.mass_nonneg x) (one_div_pos.2 K0) likely
      _ = K * χ.mass x := by simp [mul_comm]

end Toolkit
