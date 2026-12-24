import Shared.Algebra.Codes.Volume
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic

/-! # The `(1 + 1 / d)`-norm of a distribution -/

namespace EarlyWarning.Merging
open Real WithLp
open scoped ENNReal

variable {α : Type} [Fintype α] {d : ℕ}

scoped instance : Fact (1 ≤ (1 + 1 / d : ℝ≥0∞)) := ⟨le_self_add⟩

/-- The formula by which the paper defines the norm. -/
theorem norm_mass_eq (μ : Law α) (hd : 1 ≤ d) :
    ‖toLp (1 + 1 / d) μ.mass‖ = (∑ x, μ.mass x ^ (1 + 1 / d : ℝ)) ^ (1 / (1 + 1 / d : ℝ)) := by
  have exponent : (1 + 1 / d : ℝ≥0∞).toReal = 1 + 1 / d := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top (by simp; omega)]
    simp
  rw [PiLp.norm_eq_sum (by rw [exponent]; positivity), exponent]
  simp only [norm_of_nonneg (μ.mass_nonneg _)]

/-- By Hölder's inequality, a set of at most `c ^ (d + 1)` outcomes has probability at most `c` times the norm. -/
theorem pr_mem_le (μ : Law α) {S : Finset α} {c : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d) (small : S.card ≤ c ^ (d + 1)) :
    μ.pr (· ∈ S) ≤ c * ‖toLp (1 + 1 / d) μ.mass‖ := by
  have d_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have conjugate : (d + 1 : ℝ).HolderConjugate (1 + 1 / d) := holderConjugate_iff.2 ⟨by linarith, by field_simp; ring⟩
  have holder := inner_le_Lp_mul_Lq_of_nonneg S conjugate (fun _ _ => zero_le_one) fun x _ => μ.mass_nonneg x
  simp only [one_mul, one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at holder
  have root : (S.card : ℝ) ^ (1 / (d + 1 : ℝ)) ≤ c := by
    rwa [one_div, rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) hc (by positivity), ← Nat.cast_succ, rpow_natCast]
  grw [Law.pr_mem, norm_mass_eq μ hd, holder, root, S.subset_univ]

/-- The norm of a distribution whose masses fall geometrically with the weight. -/
theorem norm_mass_le {ι F : Type} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Zero F] {μ : Law (ι → F)}
    {R y : ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y) (hd : 1 ≤ d) (mass : ∀ x, μ.mass x ≤ R * y ^ hammingNorm x) :
    ‖toLp (1 + 1 / d) μ.mass‖ ≤ R * exp (Fintype.card ι * ((Fintype.card F - 1 : ℕ) * y ^ (1 + 1 / d : ℝ)) / (1 + 1 / d)) := by
  have hp : (0 : ℝ) < 1 + 1 / d := by positivity
  rw [norm_mass_eq μ hd]
  generalize (1 + 1 / d : ℝ) = p at hp ⊢
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) hp, mul_rpow hR (exp_pos _).le, ← exp_mul,
    div_mul_cancel₀ _ hp.ne']
  calc ∑ x, μ.mass x ^ p ≤ ∑ x : ι → F, (R * y ^ hammingNorm x) ^ p := by gcongr with x; exact mass x
    _ = R ^ p * ∑ x : ι → F, (y ^ p) ^ hammingDist x 0 := by
      simp only [Finset.mul_sum, mul_rpow hR (pow_nonneg hy _), hammingDist_zero_right, rpow_pow_comm hy]
    _ ≤ _ := by grw [Code.sum_pow_hammingDist, one_add_pow_le_exp_mul (neg_one_lt_zero.le.trans (by positivity))]

end EarlyWarning.Merging
