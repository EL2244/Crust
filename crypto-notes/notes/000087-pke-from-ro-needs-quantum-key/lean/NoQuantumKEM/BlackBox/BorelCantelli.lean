import Shared.Cryptography.Levels

/-!
# Between averages and single oracles

Our bounds hold on average over the permutations, and Definition 11.1 speaks of each permutation. The standard limit
theorems lead from one to the other, as at the end of Section 11.
-/

namespace NoQuantumKEM
open Filter MeasureTheory Topology
open Cryptography (Negligible negligible_def)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {a b : ℝ}

/-- If almost surely `b ≤ f κ` for all large `κ`, then the mean of `f κ` exceeds any `a < b` for all large `κ`. -/
theorem eventually_lt_integral (measurable : ∀ κ, Measurable (f κ)) (bounded : ∀ κ ω, |f κ ω| ≤ 1) (hab : a < b)
    (each : ∀ᵐ ω ∂μ, ∀ᶠ κ in atTop, b ≤ f κ ω) : ∀ᶠ κ in atTop, a < ∫ ω, f κ ω ∂μ := by
  have integrable (κ) : Integrable (f κ) μ := .of_bound (measurable κ).aestronglyMeasurable 1 (.of_forall (bounded κ))
  have capped (κ) : Integrable (fun ω => min (f κ ω) b) μ := (integrable κ).inf (integrable_const b)
  have converges : Tendsto (fun κ => ∫ ω, min (f κ ω) b ∂μ) atTop (𝓝 (∫ _, b ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => max 1 |b|) (fun κ => (capped κ).1) (integrable_const _)
      (fun κ => .of_forall fun ω => abs_min_le_max_abs_abs.trans (max_le_max_right _ (bounded κ ω)))
      (each.mono fun _ large => tendsto_nhds_of_eventually_eq (large.mono fun _ => min_eq_right))
  filter_upwards [converges.eventually_const_lt (by simpa using hab : a < _)] with κ large
  exact large.trans_le (integral_mono (capped κ) (integrable κ) fun _ => min_le_left _ _)

/-- If the mean is infinitely often large, then with positive probability so is the value. -/
theorem frequently_lt_of_le_integral (measurable : ∀ κ, Measurable (f κ)) (bounded : ∀ κ ω, |f κ ω| ≤ 1) (hab : a < b)
    (often : ∃ᶠ κ in atTop, b ≤ ∫ ω, f κ ω ∂μ) : ∃ᵐ ω ∂μ, ∃ᶠ κ in atTop, a < f κ ω := by
  contrapose! often
  simpa only [integral_neg, neg_lt_neg_iff] using eventually_lt_integral (μ := μ) (f := fun κ ω => -f κ ω)
    (fun κ => (measurable κ).neg) (by simpa only [abs_neg]) (neg_lt_neg hab) (by simpa only [neg_le_neg_iff])

/-- What is negligible on average is negligible almost surely, by Markov's inequality and the Borel–Cantelli lemma. -/
theorem ae_negligible_of_integral (integrable : ∀ κ, Integrable (f κ) μ) (nonneg : ∀ κ ω, 0 ≤ f κ ω)
    (small : Negligible fun κ => ∫ ω, f κ ω ∂μ) : ∀ᵐ ω ∂μ, Negligible (f · ω) := by
  simp only [negligible_def, ae_all_iff]
  intro c
  have summable : Summable fun κ : ℕ => μ.real {ω | 1 ≤ κ ^ c * f κ ω} := by
    refine (Real.summable_one_div_nat_pow.2 one_lt_two).of_norm_bounded_eventually_nat ?_
    filter_upwards [Negligible.abs_le_inv_pow (small.param_pow_mul c) 2] with κ tiny
    have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => mul_nonneg (by positivity) (nonneg κ ω))
      ((integrable κ).const_mul (κ ^ c)) 1
    rw [one_mul, integral_const_mul] at markov
    exact (abs_of_nonneg measureReal_nonneg).trans_le (markov.trans (le_of_abs_le tiny))
  have finite := summable.tsum_ofReal_ne_top
  simp only [ofReal_measureReal (measure_ne_top μ _)] at finite
  filter_upwards [ae_eventually_notMem finite] with ω rare
  filter_upwards [rare, eventually_gt_atTop 0] with κ rare pos
  rw [abs_of_nonneg (nonneg κ ω), le_div_iff₀' (by positivity)]
  exact le_of_not_ge rare

end NoQuantumKEM
