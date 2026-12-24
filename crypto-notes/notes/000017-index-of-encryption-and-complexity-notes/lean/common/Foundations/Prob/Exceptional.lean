import Mathlib
import Foundations.Prob.Law

/-! Averages in the presence of an exceptional set. -/

noncomputable section

namespace Pke

/-- If a quantity is at most one everywhere and at most `c` off an event, where `0 ≤ c`, then its mean is at
most `c` plus the probability of the event. -/
theorem Law.ex_le_add_pr {α : Type} (μ : Law α) {φ : α → ℝ} {bad : α → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (one : ∀ a, φ a ≤ 1) (h : ∀ a, ¬bad a → φ a ≤ c) : μ.ex φ ≤ c + μ.pr bad := by
  classical
  rw [Law.pr_eq, ← μ.ex_const c, ← Law.ex_add]
  refine μ.ex_mono fun a => ?_
  split_ifs with hb
  · exact (one a).trans (le_add_of_nonneg_left nonneg)
  · exact (h a hb).trans (add_zero c).ge

end Pke
