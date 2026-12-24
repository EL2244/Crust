import ReversibleCircuits.Counts.Closeness
import Shared.Probability.Birthday
/-!
# Enough gates (Section 4)

The bias of a fixed starting tuple has length at most 1, and each step with gap `γ` shrinks it by a factor `1 - γ`. Once it is
below `2⁻⁽ⁿᵗ⁺ˢ⁾`, it is small beside the uniform probability of each outcome.
-/
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t : ℕ} {μ : RandomPerm n} {x y : Tuple n t}

theorem biasNorm_circuit_le (μ : RandomPerm n) (t r : ℕ) : biasNorm (circuit μ r) t ≤ biasNorm μ t ^ r := by
  have nonneg := biasNorm_nonneg μ t
  refine (biasNorm_le_iff (by positivity)).2 fun f hf => ?_
  rw [transition_circuit]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mulVec_mulVec, pow_succ, mul_assoc]
    exact (ih _ (hf.step μ)).trans (by gcongr; exact hf.l2Norm_step_le μ)

/-- A uniform permutation takes `t` distinct strings to each of the `N (N - 1) ⋯ (N - t + 1)` tuples of distinct strings equally
often. -/
theorem transition_unif_apply (hx : Injective x) (hy : Injective y) : transition (unif _) t y x = 1 / (2 ^ n).descFactorial t := by
  refine (Law.pr_congr _ fun _ => funext_iff).trans ((pr_perm_forall_eq hx hy).trans ?_)
  rw [card_str, Fintype.card_fin]

/-- The probability of each outcome is within `biasNorm μ t` of the uniform one. -/
theorem abs_transition_sub_le (μ : RandomPerm n) (hx : Injective x) (y : Tuple n t) :
    |transition μ t y x - transition (unif _) t y x| ≤ biasNorm μ t := by
  let start : Tuple n t → ℝ := Pi.single x 1
  let uniform := average ⊤ t *ᵥ start
  have column (ν : RandomPerm n) (y) : (transition ν t *ᵥ start) y = transition ν t y x := by simp [start, mulVec]
  have bias : IsBias (start - uniform) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [uniform, average, Pi.sub_apply, column, transition_of_not_injective _ hx hz, sub_zero]
      exact Pi.single_eq_of_ne (by rintro rfl; exact hz hx) _
    · simp only [uniform, Pi.sub_apply, sum_sub_distrib, average_mulVec, ← Law.ex_sum, sum_smul_tuple _ start, Law.ex_const, sub_self]
  have stationary : (transition μ t *ᵥ uniform) y = transition (unif _) t y x := by
    rw [transition_mulVec, μ.ex_congr fun π => average_apply_smul (Subgroup.mem_top π⁻¹) start y, Law.ex_const, average,
      uniformIn_top, column]
  have short : l2Norm (start - uniform) ≤ 1 :=
    (loss_eq ⊤ start).ge.trans
      (((isStarProjection_average ⊤ t).one_sub.l2Norm_mulVec_le start).trans (by simp [start, l2Norm_single]))
  calc |transition μ t y x - transition (unif _) t y x| = |(transition μ t *ᵥ (start - uniform)) y| := by
        rw [mulVec_sub, Pi.sub_apply, column, stationary]
    _ ≤ biasNorm μ t * l2Norm (start - uniform) := (abs_apply_le_l2Norm _ y).trans (bias.l2Norm_step_le μ)
    _ ≤ biasNorm μ t := mul_le_of_le_one_right (biasNorm_nonneg μ t) short

/-- With a gap of `γ`, any `r ≥ (ln 2) (n t + s) / γ` steps are pointwise `2⁻ˢ`-close to `t`-wise independent. -/
theorem pointwiseClose_of_gap {γ s : ℝ} {r : ℕ} (gap : γ ≤ spectralGap μ t) (long : Real.log 2 * (n * t + s) ≤ r * γ) :
    PointwiseClose (circuit μ r) t (2 ^ (-s)) := fun x y hx hy => by
  have ht : t ≤ 2 ^ n := by simpa only [card_str, Fintype.card_fin] using Fintype.card_le_of_injective x hx
  have one_step : biasNorm μ t ≤ Real.exp (-γ) := by
    rw [spectralGap] at gap
    linarith [Real.add_one_le_exp (-γ)]
  calc |transition (circuit μ r) t y x - transition (unif _) t y x| ≤ biasNorm μ t ^ r :=
        (abs_transition_sub_le _ hx y).trans (biasNorm_circuit_le μ t r)
    _ ≤ Real.exp (-γ) ^ r := pow_le_pow_left₀ (biasNorm_nonneg μ t) one_step r
    _ ≤ 2 ^ (-s - (n * t : ℕ)) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
    _ = 2 ^ (-s) * (1 / (2 ^ n) ^ t) := by rw [Real.rpow_sub two_pos, Real.rpow_natCast, pow_mul, mul_one_div]
    _ ≤ 2 ^ (-s) * transition (unif _) t y x := by
        rw [transition_unif_apply hx hy]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (mod_cast Nat.descFactorial_pos.2 ht) (mod_cast Nat.descFactorial_le_pow _ t)) (by positivity)

end ReversibleCircuits
