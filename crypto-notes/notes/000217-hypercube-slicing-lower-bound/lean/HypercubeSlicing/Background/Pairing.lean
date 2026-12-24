import Shared.Probability.Basic

/-! # Comparing two events by pairing their outcomes -/

namespace HypercubeSlicing

open Finset

/-- If each outcome in `E` has a partner in `F` that it does not share, and that is less likely by at most a factor `C`,
then `Pr[E] ≤ C Pr[F]`. Both lemmas of Section 3 and the argument of Section 5 have this form. -/
theorem pr_le_of_partners {α : Type*} (μ : Law α) {E F : α → Prop} {C : ℝ} (hC : 0 ≤ C) (Partner : α → α → Prop)
    (partner : ∀ a, E a → ∃ b, Partner a b ∧ F b ∧ μ.mass a ≤ C * μ.mass b)
    (unshared : ∀ a a' b, E a → E a' → Partner a b → Partner a' b → a = a') : μ.pr E ≤ C * μ.pr F := by
  classical
  choose! ψ paired inF likely using partner
  have inE (a) (h : a ∈ μ.support.filter E) : E a := (mem_filter.1 h).2
  calc μ.pr E = ∑ a ∈ μ.support.filter E, μ.mass a := μ.pr_eq_sum_support E
    _ ≤ ∑ a ∈ μ.support.filter E, C * μ.mass (ψ a) := sum_le_sum fun a h => likely a (inE a h)
    _ = C * μ.pr (· ∈ (μ.support.filter E).image ψ) := by
      rw [μ.pr_mem, sum_image, mul_sum]
      intro a ha a' ha' same
      exact unshared a a' (ψ a) (inE a ha) (inE a' ha') (paired a (inE a ha)) (same ▸ paired a' (inE a' ha'))
    _ ≤ C * μ.pr F := by
      refine mul_le_mul_of_nonneg_left (μ.pr_mono fun b hb => ?_) hC
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      exact inF a (inE a ha)

end HypercubeSlicing
