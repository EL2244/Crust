import Shared.Probability.Basic

/-! # Replacing a random variable by one that nearly always equals it -/

namespace OTThreshold

theorem ex_le_ex_add_pr_ne {Ω Z : Type} (μ : Law Ω) (X Y : Ω → Z) (φ : Ω → Z → ℝ) {M : ℝ} (le : ∀ ω z, |φ ω z| ≤ M) :
    (μ.ex fun ω => φ ω (X ω)) ≤ (μ.ex fun ω => φ ω (Y ω)) + 2 * M * μ.pr fun ω => X ω ≠ Y ω := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine μ.ex_mono fun ω => ?_
  by_cases same : X ω = Y ω
  · simp [same]
  · rw [ite_eq_left same]
    linarith [(abs_le.1 (le ω (X ω))).2, (abs_le.1 (le ω (Y ω))).1]

end OTThreshold
